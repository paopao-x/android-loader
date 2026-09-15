# PaoPao Loader Fix

Upstream: https://github.com/Dadoum/android-loader
Baseline: dfa86501afca7caa23d5ce15322ac7260d857485 (bigger_pages).

Android 4 KiB ELF segments can overlap at the macOS ARM64 16 KiB host-page level.
Per-segment mprotect overwrote executable permissions with a later RW segment.
The old alignment calculation rounded an already rounded address and always
produced zero. This fork chooses an ELF-aligned load bias, merges host-page
permissions, applies relocations before executable publication, and rejects any
layout requiring simultaneous writable/executable access.

Regression checks cover 4/16/64 KiB layouts, incompatible layouts, biased
relative relocations, and actual ARM64 instruction execution on macOS.
Restore the upstream dependency when it includes an equivalent verified fix.
No upstream license files were present in the baseline; none were removed or
replaced by this fork. Existing source notices are preserved.
