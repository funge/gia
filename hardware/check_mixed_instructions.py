"""Inspect the same object linked into the compiled mixed-dot qualification client."""
import pathlib
import re
import sys
if not __debug__:
    raise SystemExit('Qualification requires assertions enabled')
asm = pathlib.Path(sys.argv[1]).read_text()
arch = sys.argv[2]
if arch in ('arm64','aarch64'):
    assert re.search(r'file format.*(?:arm64|aarch64)', asm)
    assert re.search(r'\bfadd\s+s\d+,\s*s\d+,\s*s\d+', asm)
    assert not re.search(r'\bf(?:madd|msub|nmadd|nmsub)\b',asm)
elif arch == 'x86_64':
    assert re.search(r'file format.*(?:x86[-_:]64|i386:x86-64)',asm)
    assert re.search(r'\baddss\b',asm)
    assert not re.search(r'\bv?f(?:madd|msub|nmadd|nmsub)',asm)
else:
    raise SystemExit(f'Unqualified architecture: {arch}')
print(f'Verified scalar binary32 add instructions on {arch}; no fused instructions')
