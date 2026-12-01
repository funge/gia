# Native binary64 interval dot product

The compiled Lean entry point `DotNative.dot` in [hardware/Main.lean](hardware/Main.lean)
now evaluates a finite interval dot product using the existing directed binary64
multiply and add adapters. It starts at [+0,+0], processes coordinates in order,
and completes each interval multiplication before adding it to the accumulator.
It never substitutes an FMA or reassociates the sum.

## Proof and execution boundary

[DirectedDotProductProgram.lean](DirectedDotProductProgram.lean) contains the shared
monadic traversal. The existing pure `DirectedDotProduct.loop` is now its `Id`
specialization. `DirectedDotProduct.program_encloses` proves successful results
enclose the exact real dot product under the unchanged `OpSound` premises, decoded
zero, and per-coordinate input witnesses. `primitiveRun_encloses` discharges those
premises using existing paired-call and finite min/max contracts. There is no
assumption of tightness, automatic success, or absence of accumulated rounding.

The actual IO client calls the already existing `multiply` and `add` wrappers and
checks finite ordered input intervals before each multiplication. The C arithmetic
core, four-corner multiplication policy, two-call addition policy and strict build
flags are unchanged. An unavailable **interval operation** immediately returns
`none`: no subsequent addition or coordinate executes. Within an interval wrapper,
the existing scalar calls are still made before assembly. The trace counts interval
requests, not scalar calls or rounded instructions.

This is a conditional enclosure proof plus tested native execution. It is not a
kernel proof that the IO externs implement `CallSound`, that native comparisons
satisfy `SelectSound`, or that Float bit transport agrees with the exact decoder.
Those adapter/compiler/hardware obligations remain the existing trust boundary.
`none` means no available bound, not that the real dot product is undefined.
Overflow in an intermediate can therefore return `none` even if cancellation
would make the exact final result finite. Both operand boxes use the original
coordinate witnesses; endpoint tightness for correlated operands is not inferred.

## Reproduction and checks

Run the usual `./check.sh`, then `./hardware/check.sh` with the pinned Lean toolchain
on PATH. The latter compiles the real Lean entry point, links the unchanged scalar
core, runs all existing hardware checks, and invokes
[hardware/check_dot.py](hardware/check_dot.py) on the executable. No hosted CI is
needed. The executable's `--dot` mode accepts lines containing a caller rounding
mode 0–3 followed by groups of four decimal raw binary64 words (left lower/upper,
right lower/upper). The number of complete groups determines the dimension.
Oversized words and incomplete groups are protocol errors before evaluation.

The independent oracle decodes bits using integers and rational arithmetic, rounds
by searching the ordered finite binary64 bit space, and compares **raw result
words**, availability and interval-operation trace. It separately checks enclosure
of the exact independent-box image. It does not use host float arithmetic or libm
to compute the reference results. This rational work is test-only, not in the
compiled dot-product path.

A separate-versus-fused control uses point vectors
a = [−(1 + 2^-51), 1 + 2^-52], b = [1, 1 + 2^-52]. The exact dot is 2^-104;
the required separate multiply/add enclosure is [0,2^-52], whereas a fused last
step could return the exact singleton. The check compares decoded lower zero and
the exact upper word, without promoting a zero-sign policy into the proof contract.

Cases include empty input, fixed/uncertain inputs, signed zeros, normal/subnormal
boundaries, half the least subnormal, product and intermediate overflow, nonfinite
endpoints, reversed intervals and reversed subnormal endpoints. The order control
compares (1,2^-53,-1) with (1,-1,2^-53), with singleton unit weights: both have the
same exact sum, but their directed enclosures differ. Failure controls verify that
later coordinates and additions are skipped. Kernel-checked StateM traces in
[tests/DirectedDotProductProgram.lean](tests/DirectedDotProductProgram.lean) provide
separate proof-side controls for that scheduling behavior.

Every native case is repeated under all four caller rounding modes with a
pre-existing FE_INVALID flag. Test-only adapter probes verify the mode, standard
exception flags and platform FP control settings after the entire traced traversal, then restore
the original caller environment. On x86, the existing Float comparisons can set
the extra sticky denormal-operand status bit outside the scalar calls. This is
recorded separately, not hidden or counted as full FP-status preservation. The plain entry point is also executed and its raw result compared with the instrumented traversal. This sequential harness is
not a concurrent environment-management API. Signaling-NaN raw input transport is
empirical; rejection tests do not prove payload preservation.

No binary32/mixed-precision execution, GPU path, native exponential, training,
performance result, or new floating-point assumption is introduced. Linux and
Apple Silicon qualification must be reported separately; passing one does not
certify the other.

## Initial Linux qualification

The compiled entry point passed 291 cases in each of four caller modes: 1,164
traced executions plus 1,164 uninstrumented repeats, with 952 available bounds and
212 unknown results per set. Raw words, availability, traces and exact-image
containment matched the independent oracle. The cancellation orders produced
[-0,2^-52] and [2^-53,2^-53], respectively. The test separately recorded 732 x86
denormal-status changes; rounding/control settings and standard flags passed.
The existing native core gate also passed its 7,440 exact-oracle vectors / 59,520
calls, instruction checks, environment controls and fault-injection tests.

Environment: Linux x86-64, pinned Lean 4.19.0, GCC 14.2.0 for the scalar core and
adapter, and leanc's Clang 15.0.1. No Apple Silicon execution was available in this
cloud task; these results do not qualify that platform. Existing hardware-suite
timing output is incidental and is not a dot-product performance measurement.
