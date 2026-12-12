#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake build MixedDotProductProgram:static DirectedDotProductProgram:static HardwareBounds:static
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lake env lean -c "$out/Main.c" hardware/MixedMain.lean
flags=(-O2 -frounding-math -fno-fast-math -ffp-contract=off -fno-math-errno)
"${CC:-cc}" "${flags[@]}" -c hardware/mixed_core.c -o "$out/core.o"
objdump -d "$out/core.o" > "$out/disassembly.txt"
python3 hardware/check_mixed_instructions.py "$out/disassembly.txt" "$(uname -m)"
"${CC:-cc}" "${flags[@]}" -I "$(lean --print-prefix)/include" -c hardware/mixed_adapter.c -o "$out/adapter.o"
leanc "$out/Main.c" "$out/adapter.o" "$out/core.o" \
  .lake/build/lib/libMixedDotProductProgram.a .lake/build/lib/libDirectedDotProductProgram.a \
  .lake/build/lib/libHardwareBounds.a -lm -o "$out/mixed-dot"
python3 hardware/check_mixed.py "$out/mixed-dot"
"${CC:-cc}" --version | head -1
lean --version
uname -sm
