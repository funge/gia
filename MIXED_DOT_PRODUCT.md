# Binary16 inputs, binary32 accumulation

This local milestone separates exact products from rounded accumulation. It accepts
finite **scalar binary16 values**, multiplies each pair exactly into binary32, and
adds singleton product intervals in input order with directed binary32 bounds.
It does not accept interval-valued binary16 inputs, fit a model, or change existing
binary64 entry points. It does not cover bfloat16.

## What Lean proves

[BinaryFormatReuse.binary16_product](BinaryFormatReuse.lean) proves mathematical
representability of each finite binary16 product in binary32. The formats reuse
Chapter 2's explicitly repaired radix model, not the inconsistent literal printed
coefficient formula; see [the format correspondence](BINARY_FORMAT_REUSE.md).

[MixedDotProduct.run_encloses](MixedDotProduct.lean) states that, for separate input
and output decoders, successful observed exact products (`ProductExact`), an
addition operation satisfying the existing `HardwareIntervalOps.OpSound`, decoded
zero, and one decoded value per input, a successful run contains the exact real
sum of products. `loop_encloses` allows an enclosing initial accumulator.
`paired_run_encloses` derives this directly from the existing scalar
`HardwareAddition.CallSound` premises. The native client uses the same
`MixedDotProductProgram.addBounds` assembly, whose Id specialization is proved by
`addBounds_sound` using `HardwareAddition.assemble_encloses`.
No success is inferred from finite inputs. An unavailable product or addition
returns `none` (unknown), not absence or zero. The theorem neither bounds accumulated
roundoff tightly nor equates differently ordered sums.

The same [fixed-order program](DirectedDotProductProgram.lean) now accepts an input
type different from its accumulator type. Its previous homogeneous use is retained.
[MixedDotProductProgram](MixedDotProductProgram.lean) turns exact observed products
into singleton bounds. [Kernel fixtures](tests/MixedDotProduct.lean) check the public
program, enclosure, empty input, the exact cancellation residual, and traces that
stop at the first product or addition failure.

## Executable path and trust boundary

[hardware/MixedMain.lean](hardware/MixedMain.lean) compiles the shared program and
calls [a separate adapter](hardware/mixed_adapter.c). Raw UInt32 words carry either
binary16 inputs or binary32 outputs; they have different semantic decoders despite
the same storage type. The command parser rejects words outside UInt32 before
narrowing; the product codec rejects words outside binary16 and all specials.

[The mixed core](hardware/mixed_core.c) encodes a product with integer arithmetic.
A nonzero finite binary16 product needs at most 22 significant bits and has an
exponent between −48 and 31, hence is a **normal** binary32 value. No native half
multiply, float multiply, or fused multiply-add is used. The actual C encoding is
not proved by the representability theorem. Accumulation uses volatile `float`
addition under downward and upward modes, with strict compilation and environment
restoration. It rejects unsupported controls, nonfinite operands and nonfinite
results; restoration failure aborts instead of returning in an altered environment.

The binary32 codec, C/compiler/processor behavior and Lean FFI correspondence are
**unproved conformance obligations**, tested below. A binary64 adapter does not
establish them. No project axiom, new unconditional hardware guarantee, or rounding
assumption is added. `ProductExact` and `OpSound` are explicit conditional premises.
This is not a proof of the compiled executable. The runtime uses raw words rather
than Lean `Float`, avoiding an additional Float-to-word transport here.

## Reproduce qualification

With the repository's pinned Lean 4.19.0 and mathlib available:

```sh
./check.sh
./hardware/check.sh
./hardware/check_mixed.sh
```

The mixed script builds the actual compiled Lean entry point using unchanged strict
rounding flags and checks it with [an independent Fraction oracle](hardware/check_mixed.py).
The oracle decodes raw binary16/binary32 words and binary-searches binary32 rounding
bounds using exact rationals, without host float arithmetic. It checks all binary16
words paired with a deterministic varied word (not all pairs), boundary products,
random dot vectors, signed zero, subnormal/normal transitions, empty vectors,
specials including signaling-NaN words, oversized inputs, and short-circuit traces.
All cases run in four caller rounding modes with preexisting exception flags.
The linked object is checked for scalar binary32 add and absence of fused instructions.
Direct binary32-add cases cover overflow rejection, rejected specials and rounding
endpoints. Small binary16 dot vectors cannot realistically overflow binary32;
primitive overflow and logical accumulator-failure fixtures are separate controls.

The exact cancellation input is
`a = [65504, 2^-24, -65504]`, `b = [65504, 2^-24, 65504]`.
Its exact sum is `2^-48`; requested-order output is `[0,256]` and the reordered
large-cancellation-first output is the singleton `2^-48`. Zero signs are compared
as decoded zero for addition; exact product sign bits are checked separately.

Physical Apple Silicon qualification must run these same commands on the exact
checkpoint. Linux results do not establish ARM behavior. No benchmark, GPU path,
production deployment, default substitution or mixed-precision training is included.
