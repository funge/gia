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
with the exact derivative theorem. The [shared program](DirectedBackpropProgram.lean)
subtracts the target from the output to obtain the error interval E, which also
supplies dc. It first checks the saved preactivation interval P for each row.

| Condition | Result |
| --- | --- |
| P.lo > 0 | Compute db = E × V, dWᵢ = db × Xᵢ and dv = E × P outward. |
| P.hi < 0 | Return point zeros for dW, db and dv without multiplying. |
| P contains zero | Consult the optional sign certificate. Without one, return unknown. |

## Exact sign recovery

The binary64 [backward pass](ExactSignProgram.lean) recomputes only ambiguous
rows, using the original fixed weights, bias and full input box. For example,
the exact preactivation `2⁻¹⁰⁷⁴ × ½` is positive even though its directed
bounds are `[0, 2⁻¹⁰⁷⁴]`. The fallback certifies that row as active. If the
input instead spans `[0, 2⁻¹⁰⁷⁴]`, the exact preactivation attains zero and
the gradient stays unknown.

Each finite binary64 word represents an integer multiple of `2⁻¹⁰⁷⁴`.
[Binary64.units](Binary64Units.lean) uses the same fields and significand
as the rational decoder. Products have a common denominator of `2²¹⁴⁸`, so
arbitrary-precision integers suffice. For each weight the algorithm takes
the minimum and maximum of its two endpoint products, sums each bound and
includes the bias at the product scale.

[ExactSign.lean](ExactSign.lean) proves three properties.

- `units_exact` and `bounds_exact` connect the integer calculation to
  `Binary64.decode` and both endpoints of `LinearModelInference.bounds`.
- `certify_iff` uses endpoint attainment to prove that a sign is returned
  exactly when it holds strictly for **every** real input in the box.
  Touching or crossing zero leaves the mask unknown.
- `run_encloses` discharges the sign premise for all rows. Successful output
  encloses the total derivative under the existing decoding, comparison,
  maximum selection, addition, subtraction and multiplication contracts.

Recovery supplies only the mask. An active row still uses the original P
for dv, so the enclosure may be wider than the exact activation range.
An inactive row skips all gradient products, including ones that would
overflow. Failed forward or gradient arithmetic still returns unknown.

## Checks at the boundary

The [Lean fixture](tests/DirectedBackprop.lean) uses the existing binary64
decoder, finite-format minimum and rounding relations. For the positive exact
product `2⁻¹⁰⁷⁴ × ½`, it proves directed endpoints `[0, 2⁻¹⁰⁷⁴]` and a nearest
tie. The zero word has the even low bit. The fixture checks the default
guard without a certificate. The [recovery fixture](tests/ExactSign.lean)
checks both signs, negative weights, bias scaling, exact zeros, invalid
inputs and the inactive short circuit.

[The native tests](hardware/check_backprop.py) compare compiled result words
with an independent directed oracle and check containment against exact rational
interval arithmetic under four caller rounding modes. For every case where
the strict guard alone succeeds they require unchanged endpoint words.
They include an inactive row with error 2 and the largest finite output weight. Forming their
product would overflow, but the row must still succeed with all zeros. Other
cases exercise each required gradient operation overflowing, the two-neuron
fixture, empty dimensions and invalid inputs.

Run `./check.sh` and `./hardware/check.sh` with the pinned toolchain. The
`--backprop` test protocol appends one target word to the `--relu` input.
It returns each row's dW entries, db and dv in order, then dc. Native checks
exercise the adapter, compiler and hardware empirically. The theorem remains
conditional on the contracts above.

## Mini-batches

The [batch program](DirectedBatchProgram.lean) takes one pass per example,
with shared weights and biases. Each example has its own closed input box
and fixed target. Each mask is checked on that example's box, so different
examples may activate different rows. A single box that touches or crosses
a kink still makes the batch unknown.

Starting with point zeros, the program adds each example's four gradient
blocks outward in index order. An empty sum returns zeros. The mean requires
at least one example. It builds a count interval by adding point ones to
zero and divides the completed sum by that interval using directed division.
A failed pass or operation aborts the batch. In particular, intermediate
overflow can return unknown even when the mathematical mean is finite.

[DirectedBatch.lean](DirectedBatch.lean) connects this program to the
[real batch derivative](RELU_NETWORK_INFERENCE.md#exact-mini-batch-gradients).

- `exactSign_samples` supplies the per-example derivative and enclosure
  contract from `ExactSign.run_encloses` under the single-example assumptions.
- `sum_encloses` uses directed addition and decoded zero. `mean_encloses`
  also uses decoded one, `count_sound` and the directed division contract.
  A successful result encloses all coefficients of the total derivative
  for every simultaneous choice of real inputs from the boxes.

The [Lean fixture](tests/DirectedBatch.lean) exercises the shared program
with rational endpoints. [Compiled tests](hardware/check_batch.py) check
binary64 endpoint words, exact rational containment and caller environment
restoration. They include a sum of errors `(2⁵⁴, 1, −2⁵⁴)` with dc enclosure
`[0, 4]`. Reordering to `(2⁵⁴, −2⁵⁴, 1)` gives `[1, 1]`.

The `--batch-sum` and `--batch-mean` test protocols take a header of caller
mode, input width, hidden width and batch size. Supply all input boxes in
example order, then the shared W (row-major), b, v, c and all targets.
Each interval uses two raw words, lower first. Responses use the single-example
gradient layout. Only the test client limits widths to 64 and batch size to 256.
