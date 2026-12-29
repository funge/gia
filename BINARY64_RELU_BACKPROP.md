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

## Two hidden layers

For one example, [DirectedTwoHidden.run_encloses](DirectedTwoHidden.lean)
proves that every successful pass encloses all six blocks of the
[exact total derivative](RELU_NETWORK_INFERENCE.md#exact-backpropagation-through-two-hidden-layers)
for every real input in the original closed box. The widths are arbitrary
finite sizes and all parameters and the target are fixed. The proof uses
the same decoding, ordering, selection and arithmetic contracts as the
one-hidden-layer pass. `binary64_sound` supplies the sign certificate.

The [program](DirectedTwoHiddenProgram.lean) stores each first-layer
mask and activation interval together. Certified inactive activations
become point zeros. It runs the existing backward pass on the resulting
box, retaining the second-layer bias gradients δ₂. For active first-layer
row j, the directed dot product of δ₂ and column j of U encloses δ₁[j].
Multiplying by each input interval gives the first weight gradients.
An inactive first row skips the entire dot product and all its weight
products, even if an unused intermediate would overflow.

Both layers try the strict endpoint tests before exact sign recovery.
In the second layer, the fallback is exact for the **activation box**.
That box can include unattainable combinations. For example, two identical
first activations over [1, 2] give an exact difference of zero. Adding
1/2 makes the second preactivation positive everywhere. Treating the two
activations independently gives [−1/2, 3/2], so the pass returns unknown.
An unresolved sign or failed required operation aborts the whole pass.

Run `./hardware/check.sh` for the [native checks](hardware/check_two_hidden.py).
The `--two-hidden` client accepts caller mode, input width and the two hidden
widths, then the input endpoint pairs, W, b, U, d, v, c and target as raw
words in row-major order. It emits each first row's weight gradients and
bias gradient, followed by the one-hidden-layer layout for the remaining
blocks. The test client caps all three widths at 64.

## How tight are the gradient bounds?

A successful result guarantees containment. The operation contracts alone
give no bound on excess width. Even exact interval operations can lose
dependence between quantities computed from the same input.

[Width attribution and iterative refinement](GRADIENT_WIDTH.md) separates
the representable endpoint cost from dependency and intermediate rounding.
For a line with strict masks, the [directed refinement client](GRADIENT_WIDTH.md#directed-binary64-refinement)
keeps the input coordinates correlated and can recover the sign in the
identical-activation example above. Lean proves containment and nesting
for the directed algorithm. The geometric error bound applies to its
exact rational reference.

For independently varying coordinates, the [box client](GRADIENT_WIDTH.md#multidimensional-input-boxes)
subdivides the full Cartesian product. It can recover a strict sign
lost to interval dependency and returns one accuracy bit per coefficient.
The bits compare the enclosure to the extrema over the entire box.
The [guided client](GRADIENT_WIDTH.md#guided-subdivision-and-extremum-witnesses)
uses the signs of the input sensitivities to choose additional samples
and the absolute contributions of active paths to rank splits.
For small fixed-mask boxes, the [exact edge evaluator](GRADIENT_WIDTH.md#exact-gradient-extrema-on-box-edges)
computes both extrema and the rational inputs that attain them.
The [selective binary64 client](GRADIENT_WIDTH.md#selective-interior-witnesses-in-binary64)
uses at most two extra directed point evaluations per successful box
to try to certify coefficients before splitting.
The [shared affine client](GRADIENT_WIDTH.md#shared-affine-bounds-across-opposite-faces)
also tightens the outer bounds by propagating both factors between
opposite faces of the input box. On x(x − 3) it recovers the exact
interval [−9/4, −2] before any subdivision.
The [joint client](GRADIENT_WIDTH.md#joint-affine-bounds-in-all-input-coordinates)
retains coefficients for every input and combines the factors before
squaring. On [1, 2]² it recovers the exact range [−25/16, 1] for
x(x − y − 1/2) at the root.
The [quadratic client](GRADIENT_WIDTH.md#quadratic-gradient-bounds-on-monotone-faces)
fixes monotone coordinates at their extremal endpoints and keeps one
remaining coordinate symbolic in both factors. For x(3x − y − 7) on
[1, 2]² it gives [−27/4, −4] at the root, including the minimum
at (3/2, 2).
The [low-rank client](GRADIENT_WIDTH.md#low-rank-products-in-the-affine-image)
retains the two affine values together as all inputs vary. On [1, 2]²
it bounds (x + y)(3x + 2y − 17) by the tightest binary64 enclosure
of [−361/12, −24] before subdivision.
The [zonotope witness client](GRADIENT_WIDTH.md#extremum-witnesses-from-the-zonotope)
also reconstructs inputs from the support segments. A directed point
evaluation at each accepted input supplies evidence for stopping.
On [1, 2]³, it recovers (3/2, 3/2, 3/2) for the minimum of
(3s − 27)s with s = x + y + z.
The [optimal stopping client](GRADIENT_WIDTH.md#optimal-binary64-stopping)
keeps exact rational witnesses to prove that moving either endpoint
inward would exclude a gradient value. Each coefficient can stop on
absolute tolerance or binary64 optimality. The two flags stay separate.
The [rational bounds client](GRADIENT_WIDTH.md#direct-bounds-from-rational-extrema)
checks all support segments and uses their exact rational values to
contract the outer bounds. It then runs the same optimality test.
The [complete client](GRADIENT_WIDTH.md#complete-binary64-gradient-evaluation)
uses the same rational sweep directly. It returns the tightest binary64
interval for every coefficient whenever both hidden layers are strictly
stable and all gradient values are within the finite binary64 range.
Even intermediate activations may exceed that range.

For boxes that touch or cross activation planes, the
[exact reference evaluator](GRADIENT_WIDTH.md#boxes-crossing-activation-boundaries)
returns the least binary64 intervals over all inputs with strictly
nonzero preactivations. This includes one-sided limits and leaves
the derivative at a kink unspecified. The existing native clients
retain their full-box semantics.
The [adaptive evaluator](GRADIENT_WIDTH.md#adaptive-activation-region-subdivision)
uses the direct sweep on stable boxes and splits crossing boxes only
along feasible activation boundaries. It has the same strict-input
guarantee as the exhaustive reference evaluator.
[Certified branch-and-bound](GRADIENT_WIDTH.md#certified-branch-and-bound-with-extremum-witnesses)
then skips feasible regions and segments whose bounds cannot improve
the extrema already witnessed for a coefficient. The final binary64
intervals remain tight over all strict inputs.
The [depth-first evaluator](GRADIENT_WIDTH.md#pruning-during-activation-region-construction)
can also skip both children of a crossing in either layer before
clipping them, when earlier witnesses cover every gradient coordinate.
[Coordinate-selective pruning](GRADIENT_WIDTH.md#coordinate-selective-subtree-pruning)
can retire individual derivatives while continuing to search for the
others. Lean proves both modes return identical binary64 words.
[Shared affine bounds](GRADIENT_WIDTH.md#shared-affine-dependence-in-subtree-bounds)
preserve cancellation through the second preactivations, residual and
backward coefficients. On a clipped region with a strict completion,
every gradient bound used for pruning is at least as tight as the
independent interval bound. The returned words remain identical.
The optional [quadratic screen](GRADIENT_WIDTH.md#quadratic-dependence-in-subtree-bounds)
bounds each weight product along a shared affine direction and checks
its interior stationary points. Lean proves the resulting pruning
intervals lie inside the affine bounds and the final binary64 table
is unchanged.
[Adaptive pruning](GRADIENT_WIDTH.md#adaptive-selection-of-subtree-bounds)
uses the overlap with earlier witnesses to decide when to pay for a
quadratic bound. Skipping that check keeps the coordinate live for
further search. Lean proves agreement with the full quadratic mode.
[Certified branch ordering](GRADIENT_WIDTH.md#certified-branch-ordering)
allows the search to visit the active side first, either throughout
the traversal or until it finds its first feasible region. Lean proves
that every sibling order yields identical exact endpoints and binary64
results on ordered boxes.
[Certified boundary selection](GRADIENT_WIDTH.md#certified-boundary-selection)
also lets each child choose which remaining neuron to process next
within its layer. The optional balanced rule maximizes an exact
rational score on the current clipped region. All selectors preserve
the same tight binary64 table.
[Witness-aware boundary selection](GRADIENT_WIDTH.md#witness-aware-boundary-selection)
favors neurons whose inactive side forces many live gradient coordinates
to zero inside the ranges already established by earlier leaves.
[Early retirement](GRADIENT_WIDTH.md#early-retirement-of-inactive-gradient-coordinates)
uses that same test after entering an inactive child. It skips covered
coordinates before the next enclosure or exact search. If no work
remains, it finishes the child immediately.
[Direct zero evaluation](GRADIENT_WIDTH.md#certified-zero-gradients-at-feasible-leaves)
can supply a missing zero once a complete activation pattern is
feasible. An exact coefficient test can initialize a coordinate at
[0, 0] or extend its previous range to include zero without searching
the region's segments.
[Shared bias extrema](GRADIENT_WIDTH.md#shared-bias-extrema-at-feasible-leaves)
let each feasible leaf scan the affine residual once, then multiply
its exact endpoints by the signed coefficient of each remaining bias.
This works even if earlier leaves already cover the output bias.
[Shared quadratic extrema](GRADIENT_WIDTH.md#shared-quadratic-extrema-for-weights)
let a column of hidden weights reuse one exact product search at a
feasible leaf. The [XOR example](XOR_NETWORKS.md) shows a maximum and a
minimum recovered from the same interior witness.

### Proved examples

The [Lean fixture](tests/DirectedTwoHidden.lean) uses the shared program
with rational interval arithmetic. The native binary64 tests reproduce
both examples with the same endpoints.

| Input and network | Coefficient | Exact range | Interval result |
| --- | --- | --- | --- |
| x ∈ [1, 2], identity layers, target 3 | First weight | [−9/4, −2] | [−4, −1] |
| x ∈ [1, 2], duplicate second neurons with opposite readout weights | First bias | [0, 0] | [−2, 2] |

The first coefficient is x(x − 3), with minimum at x = 3/2. Multiplying
[1, 2] by [−2, −1] loses the shared x and produces twelve times the
necessary width. The second example rules out any finite multiple of
the exact range width as a general upper bound.

### Point-input measurements

The test oracle evaluates each real gradient with exact fractions. It
rounds each coefficient outward once to obtain the narrowest binary64
pair and compares decoded endpoints, treating signed zeros as equal.
Counts use one caller mode per case. All four modes are checked for the
same output words and environment restoration. Unknown results are
excluded from coefficient counts.

| Regression set | Successful point cases | Unknown | Tight pairs | Tight among nonzero coefficients |
| --- | ---: | ---: | ---: | ---: |
| One hidden layer | 23 | 16 | 98/120 | 52/74 |
| Multi-example sum | 10 | 4 | 28/29 | 28/29 |
| Multi-example mean | 10 | 4 | 28/29 | 28/29 |
| Two hidden layers, boundary cases | 10 | 4 | 82/89 | 62/69 |
| Two hidden layers, seeded dense networks | 64 | 0 | 1,137/1,920 | 13/796 |

The regression sets have different inputs and purposes, so comparing
their fractions does not isolate the effect of depth. The batch rows
exclude empty and singleton batches.

For 64 seeded networks of widths 2 → 3 → 4 → 1, all 1,920 coefficients
were enclosed. The generator uses Python's `Random(1729)` and draws the
inputs, parameters and targets uniformly from [−1, 1]. Of 1,137 tight
pairs, 1,124 corresponded to exact zeros. For the 796 nonzero coefficients,
13 pairs were tight. The median relative width (upper minus lower, divided
by the absolute exact value) was 1.44 × 10⁻¹⁵, the 95th percentile was
9.22 × 10⁻¹⁵ and the maximum was 1.36 × 10⁻¹³. These describe this sample
only. The separate integer regression gives 30 exact singletons.

Cancellation can dominate even at a point. With δ₂ = (1, 1, 1) and
an active first neuron, accumulating the column (2⁵⁴, 1, −2⁵⁴) gives
[0, 4] for the exact first bias gradient 1. Permuting the neurons to
cancel the large terms first gives [1, 1].
