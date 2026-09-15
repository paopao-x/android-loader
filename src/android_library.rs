use crate::sysv64;
use anyhow::{anyhow, bail, Result};
use log::{debug, info};
use memmap2::{MmapMut, MmapOptions};
use region::{page, Protection};
use std::collections::HashMap;
use std::error::Error;
use std::ffi::CStr;
use std::fmt::{Display, Formatter};
use std::os::raw::{c_char, c_void};
use std::ptr::null_mut;
use std::{fs, slice};
use xmas_elf::program::{ProgramHeader, Type};
use xmas_elf::sections::{SectionData, ShType};
use xmas_elf::symbol_table::Entry;
use xmas_elf::ElfFile;
use zero::read_str;

use crate::hook_manager::get_hooks;
use crate::relocation_types::{RelocType, RelocationType};

/// A load bias must preserve ELF alignment (notably AArch64 ADRP's 4 KiB pages).
/// Find a bias whose host pages never mix writable data and executable code.
fn page_layout(
    segments: &[(usize, usize, Protection)],
    alignment: usize,
    page_size: usize,
) -> Result<(usize, Vec<Protection>)> {
    if segments.is_empty() || !alignment.is_power_of_two() || !page_size.is_power_of_two() {
        bail!("invalid ELF load layout");
    }
    let end = segments.iter().try_fold(0usize, |end, (start, size, _)| {
        start
            .checked_add(*size)
            .map(|value| end.max(value))
            .ok_or_else(|| anyhow!("ELF segment overflow"))
    })?;
    for bias in (0..page_size).step_by(alignment) {
        let size = end
            .checked_add(bias)
            .and_then(|n| n.checked_add(page_size - 1))
            .ok_or_else(|| anyhow!("ELF mapping overflow"))?
            / page_size;
        let mut pages = vec![Protection::NONE; size];
        for &(start, length, protection) in segments {
            if length == 0 {
                continue;
            }
            for page in (start + bias) / page_size..=(start + bias + length - 1) / page_size {
                pages[page] |= protection;
            }
        }
        if pages
            .iter()
            .all(|p| !(p.contains(Protection::WRITE) && p.contains(Protection::EXECUTE)))
        {
            return Ok((bias, pages));
        }
    }
    bail!("ELF segments cannot be mapped on this host without writable executable pages")
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
type DynEntry = xmas_elf::symbol_table::DynEntry64;
#[cfg(any(target_arch = "x86", target_arch = "arm"))]
type DynEntry = xmas_elf::symbol_table::DynEntry32;

// GnuHashTable adapted from goblin code

#[repr(C)]
pub(crate) struct GnuHashTable<'a> {
    /// Index of the first symbol in the `.dynsym` table which is accessible with
    /// the hash table
    symindex: u32,
    /// Shift count used in the bloom filter
    shift2: u32,
    /// 2 bit bloom filter on `chains`
    // Either 32 or 64-bit depending on the class of object
    bloom_filter: &'a [usize],
    /// GNU hash table bucket array; indexes start at 0. This array holds symbol
    /// table indexes and contains the index of hashes in `chains`
    buckets: &'a [u32],
    /// Hash values; indexes start at 0. This array holds symbol table indexes.
    chains: &'a [u32], // => chains[dynsyms.len() - symindex]
    dynsyms: &'a [DynEntry],
}

impl<'a> GnuHashTable<'a> {
    unsafe fn new(hashtab: &'a [u8], dynsyms: &'a [DynEntry]) -> GnuHashTable<'a> {
        let [nbuckets, symindex, maskwords, shift2] =
            (hashtab.as_ptr() as *const u32 as *const [u32; 4]).read();

        let hashtab = &hashtab[16..];

        let bloom_filter_ptr = hashtab.as_ptr() as *const usize;
        let buckets_ptr = bloom_filter_ptr.add(maskwords as usize) as *const u32;
        let chains_ptr = buckets_ptr.add(nbuckets as usize);
        let bloom_filter = slice::from_raw_parts(bloom_filter_ptr, maskwords as usize);
        let buckets = slice::from_raw_parts(buckets_ptr, nbuckets as usize);
        let chains = slice::from_raw_parts(chains_ptr, dynsyms.len() - symindex as usize);
        Self {
            symindex,
            shift2,
            bloom_filter,
            buckets,
            chains,
            dynsyms,
        }
    }

    fn hash(symbol_name: &str) -> u32 {
        let mut h: u32 = 5381;

        for c in symbol_name.chars() {
            h = (h << 5).wrapping_add(h.wrapping_add(c as u32));
        }

        h
    }

    pub unsafe fn lookup(
        &self,
        android_library: &AndroidLibrary,
        symbol: &str,
        dynstrtab: &[u8],
    ) -> Option<*const ()> {
        let hash = Self::hash(symbol);

        const MASK_LOWEST_BIT: u32 = 0xffff_fffe;
        let bucket = self.buckets[hash as usize % self.buckets.len()];

        // Empty hash chain, symbol not present
        if bucket < self.symindex {
            return None;
        }
        // Walk the chain until the symbol is found or the chain is exhausted.
        let chain_idx = bucket - self.symindex;
        let hash = hash & MASK_LOWEST_BIT;
        let chains = &self.chains.get((chain_idx as usize)..)?;
        let dynsyms = &self.dynsyms.get((bucket as usize)..)?;
        for (hash2, symb) in chains.iter().zip(dynsyms.iter()) {
            if (hash == (hash2 & MASK_LOWEST_BIT))
                && (symbol == read_str(&dynstrtab[(symb.name() as usize)..]))
            {
                return Some(
                    android_library
                        .memory_map
                        .as_ptr()
                        .offset((symb.value() as usize + android_library.alignment_offset) as isize)
                        as *const (),
                );
            }
            // Chain ends with an element with the lowest bit set to 1.
            if hash2 & 1 == 1 {
                break;
            }
        }
        None
    }
}

pub struct AndroidLibrary<'a> {
    pub(crate) file: Box<Vec<u8>>,
    pub(crate) memory_map: MmapMut,
    pub(crate) dyn_symbols: &'a [DynEntry],
    pub(crate) dyn_strs: &'a [u8],
    pub(crate) alignment_offset: usize,
    pub(crate) gnu_hash_table: Option<GnuHashTable<'a>>,
}

impl AndroidLibrary<'_> {
    pub fn get_symbol(&self, symbol_name: &str) -> Option<*const ()> {
        let elf_file = ElfFile::new(&self.file).unwrap();
        match &self.gnu_hash_table {
            Some(hash_table) => unsafe { hash_table.lookup(&self, symbol_name, self.dyn_strs) },
            None => unsafe {
                self.dyn_symbols
                    .iter()
                    .find(|sym| sym.get_name(&elf_file) == Ok(symbol_name))
                    .map(|s| {
                        self.memory_map
                            .as_ptr()
                            .offset((s.value() as usize + self.alignment_offset) as isize)
                            as *const ()
                    })
            },
        }
    }
    #[sysv64]
    fn pthread_stub() -> i32 {
        0
    }

    #[sysv64]
    fn undefined_symbol_stub() {
        panic!("tried to call an undefined symbol");
    }

    #[sysv64]
    unsafe fn dlopen(name: *const c_char) -> *mut c_void {
        use crate::hook_manager::get_hooks;
        let mut path_str = CStr::from_ptr(name).to_str().unwrap();

        let _path: String;
        #[cfg(target_family = "windows")]
        {
            _path = path_str
                .chars()
                .map(|x| match x {
                    '\\' => '/',
                    c => c,
                })
                .collect::<String>();

            path_str = _path.as_str();
        }

        info!("Loading {}", path_str);
        match Self::load(path_str) {
            Ok(lib) => Box::into_raw(Box::new(lib)) as *mut c_void,
            Err(_) => null_mut(),
        }
    }

    #[sysv64]
    unsafe fn dlsym(library: *mut AndroidLibrary, symbol: *const c_char) -> *mut c_void {
        let symbol = CStr::from_ptr(symbol).to_str().unwrap();
        debug!("Symbol requested: {}", symbol);
        match library.as_ref().and_then(|lib| lib.get_symbol(symbol)) {
            Some(func) => func as *mut c_void,
            None => null_mut(),
        }
    }

    #[sysv64]
    unsafe fn dlclose(library: *mut AndroidLibrary) {
        let _ = Box::from_raw(library);
    }

    fn symbol_finder(symbol_name: &str, hooks: &HashMap<String, usize>) -> *const () {
        // Check if this function is hooked for this library

        if let Some(func) = hooks.get(symbol_name) {
            *func as *const ()
            // pthread functions are problematic, let's ignore them
        } else {
            Self::get_libc_symbol(symbol_name)
        }
    }

    fn get_libc_symbol(symbol_name: &str) -> *const () {
        if symbol_name.starts_with("pthread_") {
            Self::pthread_stub as *const ()
        } else {
            match symbol_name {
                "dlopen" => Self::dlopen as *const (),
                "dlsym" => Self::dlsym as *const (),
                "dlclose" => Self::dlclose as *const (),
                _ => Self::undefined_symbol_stub as *const (),
            }
        }
    }

    fn absolute_reloc<T: Entry>(
        memory_map: &mut MmapMut,
        dynsym: &[T],
        dynstrings: &[u8],
        hooks: &HashMap<String, usize>,
        index: usize,
        offset: usize,
        addend: usize,
    ) {
        let name = read_str(&dynstrings[(dynsym[index].name() as usize)..]);
        let symbol = Self::symbol_finder(name, hooks);

        // addend is always 0, but we still add it to be safe
        // converted to an array in the systme endianess
        let relocated = addend.wrapping_add(symbol as usize).to_ne_bytes();
        memory_map[offset..offset + relocated.len()].copy_from_slice(&relocated);
    }

    fn relative_reloc(memory_map: &mut MmapMut, offset: usize, addend: usize) {
        let relocated = addend
            .wrapping_add(memory_map.as_mut_ptr() as usize)
            .to_ne_bytes();

        memory_map[offset..offset + relocated.len()].copy_from_slice(&relocated);
    }

    pub fn load<'a>(path: &str) -> Result<AndroidLibrary<'a>> {
        let file = Box::new(fs::read(path)?);
        let file_leak_ptr = Box::into_raw(file);
        let file_leak = unsafe { file_leak_ptr.as_ref().unwrap() };
        let elf_file = ElfFile::new(&file_leak)
            .map_err(|err| AndroidLoaderErr::ElfParsingError(err.to_string()))?;

        let mut segments = Vec::new();
        let mut alignment = 4096usize;
        for header in elf_file.program_iter() {
            if header.get_type() == Ok(Type::Load) {
                let flags = header.flags();
                let mut protection = Protection::READ;
                if flags.is_write() {
                    protection |= Protection::WRITE;
                }
                if flags.is_execute() {
                    protection |= Protection::EXECUTE;
                }
                alignment = alignment.max(header.align() as usize);
                segments.push((
                    header.virtual_addr() as usize,
                    header.mem_size() as usize,
                    protection,
                ));
            }
        }
        let (offset, protections) = page_layout(&segments, alignment, page::size())?;
        let mut memory_map = MmapOptions::new()
            .len(protections.len() * page::size())
            .map_anon()?;

        for program_header in elf_file.program_iter() {
            if program_header.get_type() == Ok(Type::Load) {
                let data = match program_header {
                    ProgramHeader::Ph32(inner) => inner.raw_data(&elf_file),
                    ProgramHeader::Ph64(inner) => inner.raw_data(&elf_file),
                };

                let virtual_addr = program_header.virtual_addr() as usize + offset;
                let file_size = program_header.file_size() as usize;
                if file_size > program_header.mem_size() as usize {
                    bail!("ELF file segment exceeds memory segment");
                }
                memory_map[virtual_addr..virtual_addr + file_size].copy_from_slice(data);
            }
        }

        let hooks = get_hooks();
        let mut dyn_symbols: &[DynEntry] = &[];
        let mut dyn_strings: &[u8] = &[];
        let mut gnu_hash_table = None;

        for section in elf_file.section_iter() {
            match section.get_type() {
                Ok(ShType::OsSpecific(0x6FFFFFF6)) => unsafe {
                    gnu_hash_table =
                        Some(GnuHashTable::new(section.raw_data(&elf_file), dyn_symbols));
                },
                Ok(ShType::StrTab) => {
                    if section.get_name(&elf_file) == Ok(".dynstr") {
                        dyn_strings = section.raw_data(&elf_file);
                    }
                }
                Ok(ShType::DynSym) => {
                    dyn_symbols = match section
                        .get_data(&elf_file)
                        .map_err(|err| AndroidLoaderErr::ElfParsingError(err.to_string()))?
                    {
                        // FIXME expensive
                        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                        SectionData::DynSymbolTable64(entries) => entries,
                        #[cfg(any(target_arch = "x86", target_arch = "arm"))]
                        SectionData::DynSymbolTable32(entries) => entries,
                        _ => {
                            return Err(AndroidLoaderErr::ElfParsingError(
                                "Unsupported Dynamic symbol table data".to_string(),
                            )
                            .into())
                        }
                    };
                }
                Ok(ShType::Rel) | Ok(ShType::Rela) => match section.get_data(&elf_file) {
                    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
                    Ok(SectionData::Rela64(relocations)) => {
                        for relocation in relocations {
                            match RelocationType::from(relocation.get_type()) {
                                RelocationType::Absolute
                                | RelocationType::GlobalData
                                | RelocationType::JumpSlot => {
                                    Self::absolute_reloc(
                                        &mut memory_map,
                                        dyn_symbols,
                                        dyn_strings,
                                        &hooks,
                                        relocation.get_symbol_table_index() as usize,
                                        relocation.get_offset() as usize + offset,
                                        relocation.get_addend() as usize,
                                    );
                                }
                                RelocationType::Relative => {
                                    Self::relative_reloc(
                                        &mut memory_map,
                                        relocation.get_offset() as usize + offset,
                                        (relocation.get_addend() as usize).wrapping_add(offset),
                                    );
                                }
                                RelocationType::Unknown(reloc_number) => {
                                    return Err(AndroidLoaderErr::UnsupportedRelocation(
                                        reloc_number,
                                    )
                                    .into());
                                }
                            }
                        }
                    }
                    #[cfg(any(target_arch = "x86", target_arch = "arm"))]
                    Ok(SectionData::Rel32(relocations)) => {
                        for relocation in relocations {
                            let location = relocation.get_offset() as usize + offset;
                            let addend = usize::from_ne_bytes(
                                memory_map[location..location + std::mem::size_of::<usize>()]
                                    .try_into()
                                    .unwrap(),
                            );
                            match RelocationType::from(relocation.get_type()) {
                                RelocationType::Absolute => {
                                    Self::absolute_reloc(
                                        &mut memory_map,
                                        dyn_symbols,
                                        dyn_strings,
                                        &hooks,
                                        relocation.get_symbol_table_index() as usize,
                                        location,
                                        0,
                                    );
                                }
                                RelocationType::GlobalData | RelocationType::JumpSlot => {
                                    Self::absolute_reloc(
                                        &mut memory_map,
                                        dyn_symbols,
                                        dyn_strings,
                                        &hooks,
                                        relocation.get_symbol_table_index() as usize,
                                        location,
                                        addend,
                                    );
                                }
                                RelocationType::Relative => {
                                    Self::relative_reloc(
                                        &mut memory_map,
                                        location,
                                        addend.wrapping_add(offset),
                                    );
                                }
                                RelocationType::Unknown(reloc_number) => {
                                    return Err(AndroidLoaderErr::UnsupportedRelocation(
                                        reloc_number,
                                    )
                                    .into());
                                }
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        // Copy and relocate while non-executable; publish the merged permissions
        // once, so an overlapping read-only/data segment cannot erase RX access.
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        unsafe {
            extern "C" {
                fn sys_icache_invalidate(start: *const c_void, length: usize);
            }
            sys_icache_invalidate(memory_map.as_ptr() as *const c_void, memory_map.len());
        }
        for (index, protection) in protections.into_iter().enumerate() {
            unsafe {
                region::protect(
                    memory_map.as_ptr().add(index * page::size()),
                    page::size(),
                    protection,
                )?;
            }
        }

        let android_library = AndroidLibrary {
            file: unsafe { Box::from_raw(file_leak_ptr) },
            memory_map,
            gnu_hash_table,
            dyn_symbols,
            alignment_offset: offset,
            dyn_strs: dyn_strings,
        };

        Ok(android_library)
    }
}

#[derive(Debug)]
enum AndroidLoaderErr {
    ElfParsingError(String),
    UnsupportedRelocation(RelocType),
}

impl Display for AndroidLoaderErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "AndroidLoaderErr::{self:?}")
    }
}

impl Error for AndroidLoaderErr {}

#[cfg(test)]
mod tests {
    use super::page_layout;
    use crate::android_library::GnuHashTable;
    use region::Protection as P;

    #[test]
    fn android_4k_segments_remain_w_x_on_larger_host_pages() {
        let core = [
            (0, 0x49d80, P::READ),
            (0x4a000, 0x168f50, P::READ_EXECUTE),
            (0x1b3000, 0x315c, P::READ_WRITE),
        ];
        for size in [4096, 16384, 65536] {
            let (bias, pages) = page_layout(&core, 4096, size).unwrap();
            assert_eq!(bias % 4096, 0);
            let final_instruction = (bias + 0x1b2000) / size;
            assert!(pages[final_instruction].contains(P::EXECUTE));
            assert!(!pages[final_instruction].contains(P::WRITE));
            assert!(pages[(bias + 0x1b3000) / size].contains(P::WRITE));
        }
    }

    #[test]
    fn incompatible_writable_code_is_rejected() {
        assert!(page_layout(&[(0, 4, P::READ_WRITE_EXECUTE)], 4096, 16384).is_err());
        assert!(page_layout(&[(usize::MAX, 2, P::READ)], 4096, 16384).is_err());
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn biased_code_executes_and_relative_relocation_uses_load_bias() {
        use super::AndroidLibrary;
        use memmap2::MmapOptions;
        let page = region::page::size();
        let bias = 4096;
        let mut memory = MmapOptions::new().len(page * 2).map_anon().unwrap();
        // mov w0, #42; ret
        memory[bias..bias + 8].copy_from_slice(&[0x40, 0x05, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6]);
        AndroidLibrary::relative_reloc(&mut memory, page, bias);
        let pointer = usize::from_ne_bytes(memory[page..page + 8].try_into().unwrap());
        assert_eq!(pointer, memory.as_ptr() as usize + bias);
        unsafe {
            extern "C" {
                fn sys_icache_invalidate(start: *const std::ffi::c_void, length: usize);
            }
            sys_icache_invalidate(memory.as_ptr() as *const _, page);
            region::protect(memory.as_ptr(), page, P::READ_EXECUTE).unwrap();
            let function: unsafe extern "C" fn() -> u32 = std::mem::transmute(pointer);
            assert_eq!(function(), 42);
            memory[page] = 1;
        }
    }

    #[test]
    fn gnu_hash_tests() {
        assert_eq!(GnuHashTable::hash(""), 0x00001505);
        assert_eq!(GnuHashTable::hash("printf"), 0x156b2bb8);
        assert_eq!(GnuHashTable::hash("exit"), 0x7c967e3f);
    }
}
