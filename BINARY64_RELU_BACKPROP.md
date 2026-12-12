# Directed binary64 backpropagation for one example

[The exact theorem](RELU_NETWORK_INFERENCE.md#exact-backpropagation-for-one-example)
differentiates half the squared prediction error with respect to the real
parameters at a fixed input and target. The native adapter uses finite binary64
parameters and target, with a closed input box. A successful run encloses the
derivative coefficients for **every real input in that box**. This differentiates
the mathematical network. No derivative of a rounding operation is involved.

## What Lean checks

[DirectedRelu.forward_encloses](DirectedRelu.lean) covers both the scalar output
and the hidden affine bounds saved before clipping. The original forward entry
point projects the scalar from that same traversal. An output enclosure can
succeed even when no mask can be certified.

[DirectedBackprop.run_encloses](DirectedBackprop.lean) combines the saved bounds
with the exact derivative theorem. Its premises are containment of the data,
decoding of zero, correct finite comparisons and maximum selection, and
enclosures for successful addition, multiplication and subtraction. The
[shared program](DirectedBackpropProgram.lean) subtracts the target from the
output to obtain the error interval E, which also supplies dc. Each row uses its
saved preactivation interval P as follows.

| Condition | Result |
| --- | --- |
| P.lo > 0 | Compute db = E × V, dWᵢ = db × Xᵢ and dv = E × P outward. |
| P.hi < 0 | Return point zeros for dW, db and dv without multiplying. |
| P contains zero | Return unknown for the whole gradient. |

A failed operation also returns unknown. Success proves the nonzero premise for
each exact preactivation. Unknown does not establish a kink or an overflow in
the exact model.

## Checks at the boundary

The [Lean fixture](tests/DirectedBackprop.lean) uses the existing binary64
decoder, finite-format minimum and rounding relations. For the positive exact
product `2⁻¹⁰⁷⁴ × ½`, it proves directed endpoints `[0, 2⁻¹⁰⁷⁴]` and a nearest
tie. The zero word has the even low bit. The fixture checks that this interval
returns unknown and counts the products executed by active and inactive rows.

[The native tests](hardware/check_backprop.py) compare compiled result words
with an independent directed oracle and check containment against exact rational
interval arithmetic under four caller rounding modes. They include a strictly
inactive row with error 2 and the largest finite output weight. Forming their
product would overflow, but the row must still succeed with all zeros. Other
cases exercise each required gradient operation overflowing, the two-neuron
fixture, empty dimensions and invalid inputs.

Run `./check.sh` and `./hardware/check.sh` with the pinned toolchain. The
`--backprop` test protocol appends one target word to the `--relu` input.
It returns each row's dW entries, db and dv in order, then dc. Native checks
exercise the adapter, compiler and hardware empirically. The theorem remains
conditional on the contracts above.
