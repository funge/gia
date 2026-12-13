# Gradient width and shared input refinement

For one example and two hidden ReLU layers, vary the input along a line
`X(t) = (1−t) X₀ + t X₁`, with `0 ≤ t ≤ 1`. All endpoints, weights, biases
and the target are rational. This includes finite binary64 data after decoding.
A point or a box with one varying coordinate fits directly. A diagonal
through a larger box covers only that line.

## Where the width comes from

[GradientWidth.account](GradientWidth.lean) uses five finite intervals.
Their widths are upper minus lower, with exact rational arithmetic.

| Symbol | Meaning |
| --- | --- |
| A | Exact range of a gradient coefficient, with both endpoints attained |
| B | A rounded outward once to the tightest representable endpoints |
| C | Ordinary interval evaluation of the network using exact rationals |
| E | C rounded outward once to the tightest representable endpoints |
| D | Decoded result of the directed evaluation |

Write w for width. The identity uses the chain A ⊆ B ⊆ E ⊆ D.

| Term | Interpretation |
| --- | --- |
| w(A) | Genuine variation over the input domain |
| w(B) − w(A) | Unavoidable cost of storing the exact range in the endpoint format |
| w(E) − w(B) | Extra width from independent interval evaluation, compared after endpoint rounding |
| w(D) − w(E) | Extra width accumulated by the directed computation beyond rounding C once |

The four nonnegative terms sum to w(D). For an alternative comparison
before endpoint rounding, use w(C) − w(A) for lost dependence and
w(D) − w(C) for all widening relative to rational interval evaluation.
The two comparisons overlap. Adding w(B) − w(A) to this latter breakdown
would double-count endpoint rounding.

The theorem uses [discrete demotion](DiscreteDemotion.lean) for any finite
rational endpoint set. Its hypotheses include exact extremal rounding for
B and E, membership of D's endpoints, enclosure of the coefficient by C,
and **C ⊆ D**. Ordinary soundness of D alone does not imply the last
condition. The [test oracle](hardware/gradient_width.py) checks it with
exact fractions on each successful test. The last term can include
amplification of earlier rounding by interval dependency. None of these
widths measures the error of a separate nearest-even training run.

## Exact reference and iterative GIA bounds

[GradientLine.Line](GradientLine.lean) uses one shared `QAffine` parameter
throughout the network. The executable `enclose?` checks strict signs at both
endpoints of every first-layer affine row. With the resulting fixed masks,
the second-layer rows are affine too, so the same check applies. An endpoint
zero or a change of sign returns unknown. Tests of the second layer are
meaningful only after checking the first. Under these conditions
`factors_sound` proves the total derivative and represents any of its six
blocks coordinatewise as a product of two affine factors a(t) and b(t).
Bias gradients use a constant second factor.

[GradientProduct.exact_range](GradientProduct.lean) evaluates the endpoints
and the stationary point clamped to [0, 1]. A separate zero-curvature proof
covers linear and constant products. Both extrema are attained. This gives
a direct optimum for this special case and a reference for the refinement
experiment.

[GradientRefinement](GradientRefinement.lean) reuses the project's
[linear interval product](LinearMultiplication.lean), [parameter restriction](ParameterRestriction.lean)
and [closed subdivision](Subdivision.lean). At depth zero it multiplies
the separate ranges of the two factors. The preceding affine calculation
already retains dependence, so this baseline may be narrower than C.
Depth one applies the shared-parameter chord correction. Each further step
bisects every parameter cell, recomputes the chord and curvature on each
child, takes the hull of the full cover and intersects with the previous
accepted interval. No endpoint or shared midpoint is omitted.

`sound` proves containment and `nested` proves that the accepted interval
never widens. At depth d ≥ 1 there are 2^(d−1) cells in the newest cover.
For either endpoint, `endpoint_gap` bounds the excess over the exact range by

```
|(a(1) − a(0)) (b(1) − b(0))| / 4^d
```

The bound shrinks by four per split level. Actual improvement can be zero.
This rate applies to rational restriction and chord correction before finite
endpoint conversion. It does not assert a rate for arbitrary networks,
independent input boxes or the binary64 adapter. The refinement is a
proof-side evaluator separate from the existing native pass.

## Checked examples

The [Lean fixture](tests/GradientLine.lean) uses identity layers on [1, 2].
With target 13/4 the first weight coefficient is x(x − 13/4). Its minimum
occurs at x = 13/8, corresponding to t = 5/8.

| Depth | Accepted interval | Width |
| ---: | --- | ---: |
| 0 | [−9/2, −5/4] | 13/4 |
| 1 | [−11/4, −9/4] | 1/2 |
| 2 | [−43/16, −9/4] | 7/16 |
| 3 | [−169/64, −9/4] | 25/64 |

Depth three attains the exact range. The initial and final endpoints
decode exactly from binary64 words. The entire 183/64 of excess width in
the initial interval is present before rounding. With target 3, the first
chord correction alone recovers [−9/4, −2] from [−4, −1]. For duplicate
second-layer neurons with opposite readout weights, retaining the same
parameter gives the first bias gradient [0, 0] instead of [−2, 2].
For identical first activations, their difference plus 1/2 is certified
positive even though the independent activation box loses the sign.

Run `lake build`, `lake env lean tests/GradientLine.lean` and
`./hardware/check.sh`. The native checks use the existing unrefined
[directed pass](BINARY64_RELU_BACKPROP.md#two-hidden-layers). For each
successful line or point, the Python oracle evaluates C independently,
checks strict signs, reconstructs each quadratic from three exact values,
checks interior extrema and compares against D. This interpolation is
justified by the fixed masks and quadratic degree. Endpoint sampling
alone would miss the interior minimum above.

### Measured width components

These rows use compiled binary64 results from `--two-hidden`.
The reference and all differences are exact fractions. Each row sums
to the observed interval width.

| Coefficient | True variation | Endpoint cost | Dependency after endpoint rounding | Additional directed width |
| --- | ---: | ---: | ---: | ---: |
| First weight, identity, target 3 | 1/4 | 0 | 11/4 | 0 |
| First weight, identity, target 13/4 | 25/64 | 0 | 183/64 | 0 |
| First bias, duplicate neurons | 0 | 0 | 4 | 0 |
| First bias, sum (2⁵⁴, 1, −2⁵⁴) | 0 | 0 | 0 | 4 |
| Same sum, cancelling large terms first | 0 | 0 | 0 | 0 |
| First weight, binary64 input 0.1, identity, target 0 | 0 | 2⁻⁵⁹ | 0 | 0 |

In the last row the coefficient is the square of the exact decoded
binary64 input. Even rounding only once requires distinct endpoints.
For the 64 seeded point networks, 793 of 1,920 coefficients needed distinct
endpoints even with optimal rounding and 783 had additional directed
width. The counts can overlap. The checks use one observation per case
after comparison against the directed oracle in all four caller modes.
