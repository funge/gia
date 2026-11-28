# Shared finite binary-format proofs

This layer reuses `FiniteFormat.Format` and `FormatDigits.Repaired`. It adds no
new representation hierarchy or floating-point assumption. The repaired
magnitude convention is distinct from Tupper's literal coefficient formula;
see [the source comparison](FORMAT_DIGITS.md) and
[the binary64 correspondence](BINARY64_FORMAT.md).

## What is proved

[BinaryFormatReuse.lean](BinaryFormatReuse.lean) supplies three general rules:

- `include_format`: same radix, sufficient target precision, and an exponent
  interval containing the precision-adjusted source interval imply value inclusion.
- `scale_presentation`: multiplying a supplied presentation by radix^k preserves
  representability if its shifted exponent remains in range. This is a sufficient
  condition on that presentation, not a necessary test on its value.
- `product_format`: sufficient target coefficient precision and exponent range
  give exact representability of products, for either sign and zero.

These rules apply to arbitrary radix formats. Binary specializations use precision
and normal-exponent limits (11,-14,15), (24,-126,127), and (53,-1022,1023).
Minimum-exponent coefficients include subnormals; no leading-bit requirement is
imposed there. Existing normalization results relate these presentations to the
normal-or-minimum convention.

`binary16_product` proves every product of two represented finite binary16 values
is represented in binary32. The product coefficient needs at most 22 bits, versus
24 available; the constructed exponent lies in [-25,33], within [-126,127].
Tests include the product of the minimum subnormals, 2^-48, maximum magnitudes,
negative values, zero, and the subnormal/normal transition. Binary16 embeds in
binary32, and binary32 embeds in the *existing* binary64 format.
`binary32_has_binary64_word` therefore produces an existential raw word whose
exact decoder returns the same rational value.

`positive_minimum` gives a general lower bound on positive repaired values.
The bfloat16 control admits 2^-126 but proves its square is not representable in
binary32: 2^-252 is below the binary32 minimum positive unit 2^-149.
Thus sufficient coefficient precision alone does not justify the product rule;
its exponent hypotheses matter independently. This control does not implement
bfloat16 encoding or conversion.

This is mathematical finite-value representability. It does not prove a native
binary16/binary32 encoding, conversion, multiply instruction, rounding mode,
NaN/infinity behavior, signed-zero bits, or tensor-core behavior. Rational zero
identifies both zero signs. Exact product representability does not make a sum of
products exact: accumulation can round or overflow.

## Reuse in inference

`DirectedDotProduct.run_encloses` and `primitiveRun_encloses` already quantify over
a carrier and optional real decoder. `LinearModelInference.run_encloses` reuses
that contract; the logistic and ReLU soundness proofs likewise do not prescribe
an IEEE format. They remain unchanged. The directed dot program currently uses
one carrier for inputs, products, accumulator and output.

For mixed precision, specify each of those formats separately. One future route
is to prove exact/outward input conversion into the accumulator carrier, reuse
the existing homogeneous program, then prove outward output conversion. A
binary16 product followed by a binary32 sum must still discharge the observed
operation contracts. This document does not wire the existing binary64 IO adapter
or add binary32 native operations. Fused/reordered accumulation is a separate
algorithm and proof obligation.

## Verification

Run `./check.sh` with the pinned Lean toolchain. The module and semantic fixture
[tests/BinaryFormatReuse.lean](tests/BinaryFormatReuse.lean) are registered in the
standard build, axiom audit and integration tests. No native/default files change.
