# Gradient width and shared input refinement

For one example and two hidden ReLU layers, vary the input along a line
`X(t) = (1−t) X₀ + t X₁`, with `0 ≤ t ≤ 1`. All endpoints, weights, biases
and the target are rational. This includes finite binary64 data after decoding.
A point or a box with one varying coordinate fits directly. A diagonal
through a larger box covers only that line. For independent coordinates,
see [multidimensional input boxes](#multidimensional-input-boxes).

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
independent input boxes or the binary64 adapter.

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
`./hardware/check.sh`. The baseline measurements use the unrefined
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

## Directed binary64 refinement

The [compiled client](hardware/Main.lean) accepts `--refine` with the same
row-major raw words and output order as [`--two-hidden`](BINARY64_RELU_BACKPROP.md#two-hidden-layers).
Insert the requested depth after the two hidden widths. The test client
caps depth at eight because each extra level doubles the number of cells.
**Each input pair is ordered by parameter**, first Xᵢ(0), then Xᵢ(1).
Coordinates can decrease. For example, (1, 2) and (2, 1) specify a line
on which the sum is always 3. Off-line points in the enclosing square
have no guarantee from this call.

[DirectedGradient.factors](DirectedGradientProgram.lean) propagates
directed bounds at both ends, layer by layer. At each row the existing
strict sign check and exact binary64 fallback must certify the same mask
at both ends. A zero, sign change or unresolved sign returns unknown.
The second layer can still fail if rounding has widened the first
activations too far at an endpoint. Inactive rows skip their delta
products or transpose sums. A factor certified zero at both ends skips
the final product and all subdivision. A rounded zero or a bound that
merely includes zero cannot certify inactivity.

The [refinement program](DirectedRefinementProgram.lean) starts from the
product of the factor hulls. Depth one uses the existing directed
[affine product](HardwareAffineProduct.lean) with residual multiplier
[0, 1/4]. To bisect a cell, it halves both endpoint intervals before
adding them with directed rounding. This keeps even large same-sign
averages finite but can widen an average near underflow. Each level
requires a full closed cover. If any child fails, the whole level is
discarded for that coefficient. Later levels still run. For example,
on [−2¹⁰²³, 2¹⁰²³] with first weight 2⁻¹⁰²⁴, bias 1, identity second
layer and readout, and target 1, the first weight gradient is 2⁻¹⁰²⁴x².
The difference of the input endpoints overflows at depth one. Depth
two improves the lower bound from −2¹⁰²² to −2¹⁰²⁰. Failure to prepare
the factors or obtain the initial enclosure for any coefficient returns
unknown for the whole request.

[DirectedGradient.enclose_sound](DirectedGradient.lean) proves the total
derivative and containment for every coordinate, depth and real parameter
in [0, 1]. `DirectedGradient.nested` proves that a successful result
survives each additional level and never widens. These theorems require
the stated decoding, arithmetic, comparison, constant and sign contracts.
`DirectedTwoHidden.binary64_sound` discharges the sign certificate for
the bit decoder. The native arithmetic, IO and compiler are tested
separately. No binary64 convergence rate follows from containment.

### Compiled measurements

Run `lake build`, `lake env lean tests/DirectedGradient.lean` and
`./hardware/check.sh`. The [test oracle](hardware/check_refinement.py)
checks raw words including signed-zero ties, caller environment restoration
and nesting. It independently computes continuous quadratic extrema from
exact gradients and the rational refinement from the original endpoint
factors. For every successful coefficient it checks that the exact range
lies inside the rational refinement, which in turn lies inside the
directed result. The second inclusion is an empirical comparison here.

Across four caller modes and depths 0 through 4, 520 of 680 requests
succeeded and 160 returned the expected unknown. The binary64 identity
example reproduces every endpoint in the target 13/4 table above.
The duplicate-neuron bias already gives [0, 0] at depth zero. The
identical-activation example that lost its sign in the box pass succeeds.

The following sums count each of the 120 coefficients from eight seeded
lines once at each depth. Rational excess is the rational refinement
width minus true variation. Additional binary64 width is the directed
width minus the rational refinement width, including endpoint storage.
The sum of true widths was about 1.20750 at every depth.

| Depth | Narrower than depth zero | Rational excess | Additional binary64 width |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0.146964 | 3.76945 × 10⁻¹⁴ |
| 1 | 44 | 0.00205447 | 3.85949 × 10⁻¹⁴ |
| 2 | 44 | 0.000528161 | 3.84877 × 10⁻¹⁴ |
| 3 | 44 | 0.000124896 | 3.85485 × 10⁻¹⁴ |
| 4 | 44 | 0.0000318781 | 3.89470 × 10⁻¹⁴ |

None of these 120 intervals attained the tightest binary64 pair at the
tested depths. Subdivision reuses the endpoint bounds, so it cannot
generally undo rounding in the deltas. The point sum (2⁵⁴, 1, −2⁵⁴)
still gives [0, 4] throughout. With identity layers on the line from
binary64 0.1 to 0.9 and target 1, the first weight improves at depth one
and then stalls above the representable optimum through depth four.

## Adaptive binary64 refinement

The [adaptive evaluator](AdaptiveGradientProgram.lean) uses the same
shared input line, mask checks and affine factors. Depth zero gives the
independent product. Depth one adds the root chord. Higher caps allow
different branches to stop at different depths.

Each cell inherits its parent's enclosure P. Intersect P with the local
chord enclosure when available. Track a separate interval S, the hull of
directed products sampled at the root endpoints and the midpoints along
the current path. Stop when P lies inside S. Otherwise sample the midpoint
and repeat the test before splitting. Both children inherit the updated S.
The final result is the hull of the retained cell enclosures.

For example, x(x − 3) on [1, 2] has the same value −2 at both endpoints.
The root chord gives [−9/4, −2]. Sampling the midpoint adds −9/4 to S
and stops the search before either child needs a chord. On the target
13/4 example, further splits find the off-centre minimum at depth three.

**The stopping test is a heuristic.** Rounded samples may be too wide to
justify a claim of optimality. They only control where to spend work.
Every stopped branch returns P, which still covers the entire cell.
A failed midpoint retains P. A failed child chord retains the inherited
bound on that half and allows deeper splits. Neither failure drops a
piece of the input line. If the baseline fails, the result is unknown.

[AdaptiveGradient.enclose_sound](AdaptiveGradient.lean) connects every
successful coefficient to the total derivative. `walk_sound` holds for
arbitrary initial sample bounds. `nested` proves that raising the depth
cap preserves success and can only narrow the accepted interval, under
the same arithmetic contracts as the uniform pass. Equality with uniform
refinement at a given cap is an experimental observation on the seeded
lines below. There is no general binary64 convergence or speed guarantee.

### Comparing work at equal depth caps

Run `lake build`, `lake env lean tests/DirectedGradient.lean` and
`./hardware/check.sh`. The [compiled checks](hardware/check_adaptive.py)
use `--adaptive` and `--refine-count`. Both take the `--refine` input
format and append the interval operation count to the response. The
original `--refine` protocol is unchanged.

The table uses the same eight seeded lines and 120 coefficients as above.
At each listed cap, all 120 pairs of decoded endpoints agreed between
the two methods. Excess is the sum of the measured widths minus the sum
of the exact widths, including the effect of rounding.

| Depth cap | Uniform operations | Adaptive operations | Sum of excess widths |
| ---: | ---: | ---: | ---: |
| 1 | 1,080 | 1,080 | 0.0020544745 |
| 2 | 3,720 | 2,332 | 0.00052816147 |
| 4 | 22,440 | 4,425 | 0.000031878149 |
| 6 | 101,640 | 6,564 | 0.0000020812413 |

At cap six the adaptive pass used 93.5% fewer interval operations.
The counters include sampling and count each interval add, subtraction
or multiplication once. They exclude factor preparation, comparisons
and control flow. The uniform implementation rebuilds each level.
The adaptive implementation visits each chosen node once, so the savings
reflect both reuse and early stopping. These counts do not measure elapsed
time. Across 34 cases, seven caps and four caller modes, 728 adaptive
requests returned enclosures and 224 returned expected unknowns.

## Certified stopping by absolute endpoint error

The [certified evaluator](CertifiedGradientProgram.lean) answers a
question about each gradient coefficient separately. How far could
either endpoint of the current enclosure move inward if we continued
refining, even with higher precision?

Write [m, M] for the exact range on the original input line and [L, U]
for the returned interval. The requested tolerance ε is a finite
nonnegative absolute error in the units of the coefficient. A successful
certificate proves both inequalities

```
0 ≤ m − L ≤ ε
0 ≤ U − M ≤ ε.
```

Thus the width exceeds the true variation by at most 2ε. The interval
itself can be wide. With ε = 0, a certificate proves both endpoints
are exact. This can be impossible when a real extremum is between two
binary64 numbers.

### Why the sample directions matter

Every sample encloses one value of the product of the two affine factors
at a shared parameter. For a sample [l, u], we have m ≤ u and l ≤ M.
Keep the smallest sampled **upper** endpoint B and the largest sampled
**lower** endpoint C. Initialize them to the upper and lower endpoints
of the baseline enclosure, respectively. B and C need no ordering.

A cell with enclosure [p, q] can stop when B − p ≤ ε and q − C ≤ ε.
Both inequalities are tested using upward bounds on the differences.
Comparison alone suffices when a difference is nonpositive. A failed
subtraction cannot establish a positive gap test. The outward hull of
the samples used by the earlier heuristic would be unsafe for this test.
For instance, samples all equal to [0, 1] could enclose a constant 1/2
and give no evidence that either 0 or 1 is attained.

The baseline gets a test before subdivision. Each later cell intersects
its inherited bound with the directed chord when available and samples
the midpoint, including at the last permitted level. A failed sample
adds no evidence. Every cell retains a bound on its entire closed domain.
Two certified children certify their hull because each lower endpoint
is at least m − ε and each upper endpoint is at most M + ε. Finally,
combine witnesses from both subtrees and retest the global hull if needed.
This lets different branches establish opposite extrema.

[CertifiedGradient.enclose_sound](CertifiedGradient.lean) proves the
total derivative and containment for every returned coefficient under
the same strict sign, decoding and arithmetic contracts. Its accuracy
conclusion uses the attained extrema from `GradientProduct.exact_range`
via the shared affine factorization. `remaining` bounds how much any
other valid enclosure could improve either endpoint. `nested` proves
that raising the cap preserves success, never widens the interval and
preserves previously established accuracy. Branches that pass their own
test stop immediately. A certificate obtained only from the final pooled
check may allow a tighter result when rerun at a higher cap.

### Running the binary64 checks

Use `lake build`, `lake env lean tests/DirectedGradient.lean` and
`./hardware/check.sh`. The `--certify` client accepts the `--refine`
input layout with one additional raw binary64 tolerance word immediately
after the depth cap. The output appends an interval operation count and
one bit per coefficient in the same order as the enclosures.

| Result | Meaning |
| --- | --- |
| Interval with bit 1 | Both endpoint errors are at most ε |
| Interval with bit 0 | Containment holds and the requested accuracy remains unproved |
| `none` with `-` | No complete baseline result, invalid tolerance or invalid network input |

A zero bit does not prove that the accuracy target is impossible. The
samples can be too imprecise or the cap too small. Increasing the cap
does not recover digits already lost during endpoint propagation.

For x(x − 13/4) on [1, 2], a cap of one certifies tolerance 1/8 and
declines the immediately smaller binary64 tolerance. A cap of two
certifies 1/16. With a cap of three, the sample at x = 13/8 and the
endpoint at x = 2 together certify [−169/64, −9/4] with zero tolerance.
For the square of the binary64 input 0.1, the enclosure is already the
tightest representable pair. The test certifies 2⁻⁵⁹ but leaves the
next smaller tolerance unproved through cap six.

### Measured accuracy and work

The [native oracle](hardware/check_certified.py) independently evaluates
sample gaps as exact fractions and checks the returned intervals against
the continuous quadratic extrema. Across four caller rounding modes,
3,136 requests produced 1,712 fully certified networks, 668 networks
with valid enclosures and at least one unconfirmed coefficient, and
756 expected unknowns. Invalid tolerances are included in the last group.

For the same eight seeded lines at cap six, counting each case once,
the largest measured endpoint error among certified coefficients was
below the requested tolerance in both positive-tolerance runs.

| Absolute tolerance | Certified coefficients | Largest certified endpoint error | Interval operations |
| ---: | ---: | ---: | ---: |
| 0 | 0/120 | — | 36,339 |
| 1/4096 | 120/120 | 0.000241894398 | 1,082 |
| 1/256 | 120/120 | 0.00349179253 | 680 |

The counts include witness products and directed gap checks. They exclude
network factor preparation and comparisons. Exact certification can cost
more than the earlier heuristic because an unresolved cell continues
until the cap even when rounding has stalled progress. The precision
claim is conditional on the existing arithmetic and decoding contracts.
The native binary64 adapter is tested separately.

## Multidimensional input boxes

Suppose the residual is x − y on [1, 2]². Along the diagonal it vanishes.
Over the whole square the output bias gradient ranges from −1 to 1.
The first weight gradient x(x − y) ranges from −1 to 2. The ordinary
interval product gives [−2, 2] because it can pair x = 2 with the
residual at (1, 2). Splitting x once improves this to [−3/2, 2].
Splitting y next gives the same answer. One more split along x gives
[−5/4, 2]. All these numbers are exactly representable in binary64.

### What Lean proves

[GradientBox.enclose_sound](GradientBox.lean) covers one example with
fixed parameters, two hidden ReLU layers and arbitrary finite input and
hidden widths. Each coordinate varies independently over its closed
interval. Under the existing decoding, comparison, sign and directed
arithmetic contracts, success establishes the total parameter derivative
of the half-squared loss at every real input in the box and encloses all
six blocks of that gradient.

For a coefficient with returned interval [L, U], let m and M be its
infimum and supremum over the full box. A positive certificate proves

    0 ≤ m − L ≤ ε     and     0 ≤ U − M ≤ ε.

This bounds excess at each endpoint even when the true variation M − m
is large. A zero bit leaves the accuracy open. If a complete enclosure
is unavailable, the result is unknown.

The [shared program](GradientBoxProgram.lean) builds one tree for the
whole gradient. Each node runs the existing two-hidden-layer box pass.
A successful pass gives outer bounds. Directed evaluations at the low
and high corners and, in dimension two or higher, two alternating
corners give evidence for the stopping test. A sample's upper bound
bounds m from above, and its lower bound bounds M from below. Failed
samples contribute nothing. The proof never assumes that a corner
attains either extremum.

A split uses one strictly interior representable word on both sides.
`split_domain` proves that the two closed children cover their parent
and share the cut face. When both succeed, the algorithm hulls their
bounds and intersects with any successful parent. It also combines
their evidence. When either fails, the algorithm keeps the parent,
including an unknown parent. This prevents a partial cover from
justifying a gradient over a box containing a ReLU kink.
For a fixed deterministic split policy, `nested` proves that increasing
the cap preserves success and can only narrow the intervals.

### Binary64 checks

The `--box` test client uses the `--certify` word layout. Each input pair
now specifies an ordered lower and upper bound. A node stops if every
coefficient certifies locally, the depth budget runs out, or no directed
midpoint provides an interior word. Otherwise the client splits the
widest eligible coordinate by upward-rounded width, preferring the first
on ties or width overflow. The client limits widths to 64 and depth to
eight. A full tree can grow exponentially with depth. There is no
guarantee that a given tolerance will be reached.

The [native tests](hardware/check_box.py) compare every result word and
accuracy bit with an independent replay. For successful small examples
they also check continuous extrema using exact rationals. Strict signs
at all vertices fix each layer's masks in turn, since the preactivations
are then affine. Each gradient coefficient is a product of two affine
functions. On a face of dimension at least two, a line preserving one
factor makes the product affine. An extremum can therefore be moved to
the boundary, repeatedly, until it lies on an edge. The test checks
endpoints and interior quadratic vertices on every edge. For instance,
x(x − y − 1/2) has minimum −25/16 at (5/4, 2), missed by every corner.
The binary64 client uses subdivision. The [exact Lean reference](#exact-gradient-extrema-on-box-edges)
now proves the edge reduction and returns the attaining inputs.

A second regression uses two copies of x + y on [1, 2]². Their difference
plus 3/2 is strictly positive, but interval evaluation loses the sign.
The whole box and the first two halves return unknown. All four quarters
succeed, recovering the gradient over the full square. A true crossing
of x − y + 1/2 remains unknown.

### Limits of the stopping test

On [−1, 1]⁴ with residual x₁ − x₂ − x₃ + x₄, the output bias interval
[−4, 4] is already exact. All four initial samples give zero. Even at
depth four the test leaves exactness unconfirmed. Better witnesses could
save work here without changing the outer bound.

At depth four on the three-dimensional fixture, tolerance 1/4 certified
16 of 17 coefficients. The largest endpoint error over all 17 was about
0.595. This is why the client emits a separate bit for each coefficient.
The operation counts below include the network passes, corner evaluations,
split selection and accuracy checks through the interval engine.

| Absolute tolerance | Certified coefficients | Interval operations |
| ---: | ---: | ---: |
| 0 | 4/17 | 7,693 |
| 1/4 | 16/17 | 6,520 |
| 32 | 17/17 | 292 |

These measurements exercise the compiled binary64 implementation.
The proof assumes the arithmetic contracts and does not verify the
native adapter or floating-point environment.

## Guided subdivision and extremum witnesses

The `--box-guided` client uses the same request, tolerance, depth cap and
coefficient order as `--box`. It reports the tag `GUIDED_BOX`. The original
client remains available for comparison.

### Choosing witnesses

On a box with fixed masks g and r in the two layers, define the signed
input sensitivity and the sum of absolute contributions by

    sᵢ = Σⱼ Wⱼᵢ gⱼ Σₗ Uₗⱼ rₗ vₗ
    mᵢ = Σⱼ |Wⱼᵢ| gⱼ Σₗ |Uₗⱼ| rₗ |vₗ|.

[GradientBox.predict_difference](GradientBox.lean) proves that the
prediction difference between two inputs with those masks is the dot
product of s with their difference. Thus the maximum residual uses the
upper endpoint wherever sᵢ > 0 and the lower endpoint elsewhere. The
opposite corner minimizes it. [GradientBox.residual_extrema](GradientBox.lean)
proves this over the whole fixed-mask box. The output bias gradient equals
the residual. Weight gradients can also have interior extrema along edges.

[The program](GradientBoxProgram.lean) retains the original samples and
adds the signed pair only if the direction is new. There are at most six
corner passes per successful node, independent of dimension. On the
four-dimensional example above, the two additional corners are
(1, −1, −1, 1) and (−1, 1, 1, −1). They certify both endpoints of [−4, 4]
at depth zero.

### Choosing a split

At each unresolved node we rank splittable coordinates by mᵢ times
the current width. Ties favor larger width, then earlier input order.
The absolute values are important when two paths cancel. For example,
take two copies of y on (x, y) ∈ [−64, 64] × [1, 2] and a second
preactivation y − y + 3/4. The signed slope is zero everywhere. The
two paths contribute a combined weight of 2 for y and 0 for x. One
split of y recovers a strict sign on both halves. Widest-first is still
splitting x at depth four and returns unknown.

The client computes the hints once at the original lower corner using
integer counts of minimum subnormal units. A zero preactivation there
can only affect scheduling. Every evaluation still requires the same
strict sign checks. Even incorrect hints are safe. The proofs of
containment, endpoint accuracy and nesting cover arbitrary fixed lists
of corners and deterministic split policies. Nesting compares successive
caps for one policy. Changing policy can change the answer at a given cap.

### Paired measurements

[The native oracle](hardware/check_box.py) enumerates the active paths
independently with exact fractions. It compares raw words, checks every
positive bit against continuous extrema, and verifies nesting within
each policy. The implementation of the integer hints is tested separately
from the real sensitivity theorem.

For each policy the same 1,700 requests ran across four caller rounding
modes, including invalid data and genuine crossings. Guided subdivision
returned 1,376 enclosures, with all coefficients certified in 540 cases.
Widest-first returned 1,328 enclosures, with 492 fully certified.

On the strip [−64, 64] × [1, 2] with residual y − 3, the gradient
coefficient y(y − 3) has true range [−9/4, −2]. The widest-first policy
keeps returning [−4, −1] through depth four. At tolerance 1/4, the guided
policy reaches [−39/16, −15/8] at depth three and certifies all seven
coefficients. The largest endpoint error is 3/16. At cap four the guided
run used 1,549 interval operations, compared with 3,128 for widest-first.

For eight seeded dense networks with unequal input widths, the advantage
was smaller. The table counts each network once at depth cap four.
Operation counts include extra witness evaluations and exclude integer
hint computation, comparisons and bookkeeping.

| Absolute tolerance | Widest-first certified | Guided certified | Widest-first interval operations | Guided interval operations |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0/184 | 0/184 | 91,384 | 99,952 |
| 1/4 | 143/184 | 145/184 | 93,645 | 102,021 |
| 32 | 184/184 | 184/184 | 3,616 | 3,904 |

The extra samples can cost more than the splits they save. Neither
policy is guaranteed to use fewer operations or meet a given tolerance.

## Exact gradient extrema on box edges

For the coefficient x(x − y − 1/2) on [1, 2]², the smallest corner
value is −3/2. On the edge y = 2 the coefficient is x² − (5/2)x.
It reaches −25/16 at x = 5/4. A corner-only search would miss 1/16
of the range even in exact arithmetic.

[GradientEdge.extrema?](GradientEdgeWitness.lean) takes a rational
`GradientLine.Line` and a gradient coordinate. It interprets the two
values of each input as independent lower and upper bounds. A successful
call returns a pair of witnesses. Each stores the full rational input
and the coefficient value there. The [regression tests](tests/GradientEdge.lean)
include a two-input network with this coefficient.

| Witness | Input | Value |
| --- | --- | ---: |
| Minimum | (5/4, 2) | −25/16 |
| Maximum | (2, 1) | 1 |

### Why edges suffice

[GradientEdge.edge_between](GradientEdge.lean) applies to any product
of two real affine functions on a finite closed box. If a point has
at least two coordinates strictly between their endpoints, choose a
nonzero direction supported on those coordinates that preserves the
first factor. The product is affine along that line. Move both ways
until an endpoint is reached. The original value lies between the two
new values. Each move decreases the number of free coordinates, so
repeating the argument brackets every value by values on edges.

The evaluator checks ordered endpoints and consistent strict activation
signs on the enumerated paths. The first preactivations are affine.
Applying the edge argument with a constant second factor extends their
strict signs to the full box. The first activations are now affine, so
the same argument works for the second layer. A reversed interval, a
zero preactivation or an inconsistent mask causes rejection.

With these masks each gradient coefficient is the residual times a
second affine factor. This holds for all six parameter blocks. On an
edge the product is at most quadratic. The evaluator reuses
[GradientProduct.candidate](GradientProduct.lean) to test the stationary
point clamped to the unit interval, along with both endpoints. Endpoints
alone suffice for a linear or constant product.

[GradientEdge.extrema_sound](GradientEdgeWitness.lean) proves that the
two witnesses attain the minimum and maximum and that the total parameter
derivative holds at every real input in the box. `exact_range` packages
the result as `GradientWidth.Exact` for width attribution and outward
rounding. These theorems do not require a hardware arithmetic contract.

### Cost and binary64 interpretation

The reference enumerates 2ⁿ vertex paths and n·2ⁿ⁻¹ oriented edges for
n positive, including repeated values on collapsed axes. With no input
coordinates it checks one point. The exponential cost limits this method
to small boxes in practice. The adaptive binary64 clients keep their
existing sampling budgets.

Even binary64 data can produce an extremizer between representable
inputs. On [1, 2], x(3x − 8) reaches −16/3 at 4/3. The reference retains
both numbers as rationals. A rounded binary64 sample at a nearby input
would need a separate error bound to establish the same conclusion.

## Selective interior witnesses in binary64

The `--box-interior` client accepts the `--box-guided` request format and
returns the tag `INTERIOR_BOX`. Both clients start with the same signed
corners, outer intervals and split priorities. Interior samples can help
a cell stop earlier. A sample never reduces the outer interval directly.

For example, x(x − 3) on [1, 2] gives [−4, −1] by ordinary interval
multiplication. Both corners give −2. At tolerance 7/4 the lower gap
of 2 is too large to certify. Sampling x = 3/2 gives −9/4, so the
lower gap becomes exactly 7/4 and the upper gap remains 1. The same
outer interval now passes both tests. At the immediately smaller
binary64 tolerance the lower gap still fails.

### Selecting the points

[The selector](GradientInteriorProgram.lean) runs only after a successful
box pass. For each cell it chooses the coordinate with largest absolute
signed residual slope times current width. If this score vanishes on
every coordinate, it skips the search. The split policy continues to
use the sum of absolute path contributions, which can detect cancellation.

Along the chosen axis, consider the edges through the two signed corners.
A single varying coordinate gives just one edge. On each edge look at
products with exactly one endpoint gap still open. First-layer weights
on the axis, second-layer weights and output weights can each supply
a candidate. Bias gradients are affine under fixed masks.

Integer arithmetic models both affine factors along the edge. For
C + Bt + At², the stationary parameter is −B/(2A). The selector looks
for the first strict interior minimum or maximum on that edge whose
predicted value could close the missing gap. It rounds the input to a
binary64 word with ties to even. There are at most two additional point
evaluations per cell, regardless of input dimension. Each evaluation
provides evidence for the entire gradient. The search can miss useful
points on other edges or later products.

### What the certificate trusts

[GradientInterior.vertex_sound](GradientInterior.lean) proves the
stationary-point and threshold claims for the supplied integer factors.
`suggest_limit` proves the two-point budget. The selector uses a shift
to convert a binary64 significand into minimum-subnormal units.
`shiftedUnits_eq` proves agreement with the existing unit decoder.

[GradientBox.sampling_encloses](GradientBox.lean) allows arbitrary
proposals, including inaccurate guesses. In addition to the existing
contracts, the finiteness test must accept only decodable values.
The program checks strict membership after rounding, fixes every other
coordinate at a box endpoint, and evaluates the network with directed
operations at the actual word. Failed trials leave the previous evidence
intact. `probe_bounds` proves that sampling preserves the outer bounds,
and `sampling_nested` proves nesting for increasing caps under one fixed
policy. Correctness of the hint model and nearest-word conversion is
unnecessary for these guarantees.

On [1, 2] the minimum of x(3x − 10) is −25/3 at 5/3. The initial lower
bound is −14. The binary64 tolerance just above the exact gap 17/3 is
5.666666666666667. The directed sample at the nearest word to 5/3
cannot certify it. The next tolerance, 5.666666666666668, succeeds.
The [native tests](hardware/check_box.py) reconstruct quadratics from
three exact rational evaluations and check both outcomes.

### Measured work

These cases use depth cap four. Certificate counts refer to the root
before splitting. Interval operations include the additional directed
evaluations and exclude integer selection work.

| Case | Tolerance | Guided certified | Interior certified | Guided operations | Interior operations |
| --- | ---: | ---: | ---: | ---: | ---: |
| x(x − 3) | 7/4 | 3/6 | 6/6 | 169 | 76 |
| Unequal-width strip | 7/4 | 4/7 | 7/7 | 313 | 145 |
| x(x − y − 1/2) on [1, 2]² | 23/16 | 4/7 | 5/7 | 926 | 758 |
| x(3x − 8) | 4.666666666666667 | 3/6 | 4/6 | 391 | 409 |

On the eight seeded dense networks at tolerance 1/4, both clients
certified 145/184 coefficients at cap four using 102,021 interval
operations. Searching for witnesses still incurs integer work.
The choice of policy remains workload dependent.

A local arm64 timing check at cap four illustrates that distinction.
Median time per request in microseconds includes the test protocol and
amortized process startup. Each client ran one warmup batch followed by
seven timed batches in alternating order, with caller mode zero.

| Case | Requests per batch | Guided (µs) | Interior (µs) |
| --- | ---: | ---: | ---: |
| x(x − 3), tolerance 7/4 | 400 | 200 | 140 |
| x(x − y − 1/2), tolerance 23/16 | 200 | 983 | 1,155 |
| Eight seeded dense networks, tolerance 1/4 | 32 | 12,557 | 14,894 |

Across four caller modes, each policy received the same 2,220 requests.
Both guided policies returned 1,896 enclosures and 324 expected unknowns.
Interior witnesses increased the number of fully certified requests
from 816 to 840. These counts include regressions chosen around stopping
thresholds and repeated caps, so they do not estimate a general success rate.

## Shared affine bounds across opposite faces

The opt-in `--box-affine` client accepts the same requests as
`--box-interior` and returns the tag `AFFINE_BOX`. It tightens the outer
interval before collecting evidence or deciding whether to split.
The same interior witness policy can then certify the new endpoints.

### One shared coordinate per node

The [program](GradientAffineProgram.lean) starts with the ordinary
box pass, including its strict sign checks. After success it selects
the axis with largest predicted residual variation, as in the interior
witness search. If all scores vanish, it keeps the original answer.
This also skips the extra work on point samples.

Fix that coordinate first at its low endpoint and then at its high
endpoint. Keep every other coordinate as a full interval on both faces.
For any particular real input, the selected coordinate has the form
(1 − u) lo + u hi with 0 ≤ u ≤ 1. Its other coordinates can take their
actual values on both faces. Thus one parameter u suffices for both
factors of every gradient product, even for inputs away from all edges.

The [directed factor pass](DirectedGradientProgram.lean) checks that
each row has the same strict sign on the two faces. This lets the
program propagate interval endpoints through the two activation layers
and the backward sums. For factors with endpoint values a, b and c, d,
the [affine product](HardwareAffineProduct.lean) uses the identity

    ((1 − u)a + ub)((1 − u)c + ud)
      = (1 − u)ac + ubd − (b − a)(d − c)u(1 − u).

The correction uses u(1 − u) ∈ [0, 1/4]. Taking the hull of the
corrected endpoints gives an outer bound for the whole box.
Intersect it with the ordinary bound for first-layer weights on the
selected axis, second-layer weights and output weights. The remaining
coefficients are affine along this axis and keep their ordinary bounds.
The two face evaluations are shared across all products.

A failed face pass leaves the node unchanged. An unavailable product
only loses the improvement for that coefficient. For example, on
[−2¹⁰²³, 2¹⁰²³] with first weight 2⁻¹⁰²⁴, first bias 1, identity
subsequent layers and target 2, the input width overflows binary64.
The first weight keeps its finite ordinary bound while the second
weight still tightens to [−1, −3/4]. Zero factors bypass curvature work.

### Guarantees and limitations

[GradientAffine.faces_cover and factors_sound](GradientAffine.lean)
prove the shared-parameter representation for arbitrary real inputs.
`improves` proves that every successful nonempty node remains successful
and every new coefficient interval is contained in the original one.
This holds for any axis selector. `evaluate_sound` supplies the total
derivative and enclosure contract for [the box traversal](GradientBox.lean),
including its nesting and endpoint accuracy theorems. These guarantees
assume valid decoding, directed operations and sign certificates.
The native implementation is tested separately.

The comparison is per node. A tighter result can stop a traversal
earlier, so two policies with the same cap can return different trees.
Other axes still contribute interval uncertainty on both faces.
The chord correction can also overestimate curvature when extrema
are off center. Further subdivision remains useful.

### Comparison with exact extrema

These first-weight intervals use binary64 endpoints before subdivision.
The inputs vary independently over [1, 2]. The last column uses the
exact rational edge calculation.

| Gradient | Interior | Affine | Exact |
| --- | --- | --- | --- |
| x(x − 3) | [−4, −1] | [−9/4, −2] | [−9/4, −2] |
| x(3x − 8) | [−10, −2] | [−23/4, −4] | [−16/3, −4] |
| x(x − y) | [−2, 2] | [−3/2, 2] | [−1, 2] |
| x(x − y − 1/2) | [−3, 1] | [−2, 1] | [−25/16, 1] |

For the last row, at cap four and zero tolerance the lower endpoint
improves from −15/8 to −51/32. Its excess over the true range drops
from 5/16 to 1/32. All endpoints in this example are exactly
representable, so the remaining gap comes from interval dependence.

[The native comparison](hardware/check_box.py) counts interval
operations through cap four and checks all coefficient bounds against
continuous extrema. The count excludes integer scheduling work.

| Case | Tolerance | Interior certified | Affine certified | Interior operations | Affine operations |
| --- | ---: | ---: | ---: | ---: | ---: |
| x(x − 3) | 0 | 3/6 | 6/6 | 1,596 | 116 |
| Unequal-width strip | 0 | 4/7 | 7/7 | 3,098 | 189 |
| x(x − y − 1/2) | 1/4 | 4/7 | 5/7 | 2,913 | 4,540 |
| Eight seeded dense networks | 1/4 | 145/184 | 161/184 | 102,021 | 153,397 |

For the dense networks, sum the excess of each interval width over its
exact range width. At tolerance 1/4 the affine pass reduces this sum
by 54.54% at the root and by 29.05% at cap four. At cap four, 85 of
184 intervals narrow and the rest are unchanged. The additional work
per node pays off most when it avoids substantial subdivision.

Including the curvature overflow case, each strategy ran 2,240 requests
across four caller rounding modes on arm64. Both interior and affine
returned 1,916 enclosures and 324 expected unknowns. Fully certified
requests rose from 840 to 1,036. This suite includes repeated caps
and boundary tolerances selected to exercise the stopping rule.

## Joint affine bounds in all input coordinates

The opt-in `--box-joint` client accepts the `--box-affine` request
format and returns the tag `JOINT_BOX`. It starts with the single-axis
result and intersects it with additional bounds at each successful
node. All point samples still use the original point evaluation.

### How the coordinates stay coupled

[GradientJointProgram](GradientJointProgram.lean) represents a factor
by an interval intercept and a vector of interval coefficients in the
original input coordinates. For every admitted real input x there are
coefficients in those intervals such that

    A(x) = a₀ + ∑ᵢ aᵢ xᵢ.

The first layer supplies its weights and biases directly. Once the
usual box checks certify activation signs, each later linear operation
acts on every coefficient column and separately on the intercept.
An inactive row contributes a zero form. The representation works for
arbitrary finite dimension, including collapsed input axes. It needs
no division by a box width and no enumeration of vertices.

For each weight gradient with factors A and B, evaluate both their
individual ranges and the following difference of squares.

    A(x) B(x) = ((A(x) + B(x))/2)² − ((A(x) − B(x))/2)²

Add and subtract coefficients **before** evaluating the two ranges.
The same xᵢ therefore contributes once to each sum or difference.
For a square, multiply the halved range by itself and clamp the lower
bound to at least zero. Bias gradients need only one affine range.
All products and sums use the existing directed interval operations.

For example, take A = x + y − 6 and B = x + y on [1, 2]².
The two coefficients of A − B both cancel. The halved difference is
exactly −3, and the halved sum ranges over [−1, 1]. Subtracting 9
from [0, 1] gives the exact range [−9, −8]. A single-axis sweep
leaves the other coordinate uncertain and gives [−13, −6].

### Proof and fallback

[GradientJoint.entries_sound](GradientJoint.lean) represents all six
gradient blocks at the same real input. `polar_sound` proves the
difference-of-squares enclosure, and `improves` proves preservation
of success and inclusion in the single-axis enclosure at every
nonempty node. `evaluate_sound` supplies the derivative and containment
premises for the existing sampling, accuracy and nesting theorems.
Each result assumes the existing decoding and arithmetic contracts.
The compiled adapter and caller environment have separate tests.

A failed coefficient pass retains the single-axis result. For example,
a first weight of 2¹⁰²³ followed by a weight of 4 overflows when
composing coefficients, although the network stays finite on
[2⁻¹⁰²³, 2⁻¹⁰²²]. If an individual factor range fails, its entry
keeps the previous bound. Given both ranges, the independent product
and difference of squares can each succeed even if the other fails.
An exact zero factor bypasses both products. Zero-inclusive activation
bounds still require a separate strict sign proof.

### Measurements against the single-axis client

These are outer bounds at the root for independent x and y in [1, 2].
The exact ranges come from the rational edge calculation.

| Coefficient | One axis | Joint | Exact |
| --- | --- | --- | --- |
| (x + y − 6)(x + y) | [−13, −6] | [−9, −8] | [−9, −8] |
| x(x − y) | [−3/2, 2] | [−1, 2] | [−1, 2] |
| x(x − y − 1/2) | [−2, 1] | [−25/16, 1] | [−25/16, 1] |
| x(3x − 8) | [−23/4, −4] | [−23/4, −4] | [−16/3, −4] |

The last example illustrates a remaining source of excess width.
The two squares can reach extrema at different inputs, and subtracting
their interval ranges loses that dependence. Subdivision still helps.

For the eight seeded dense networks, the [native comparison](hardware/check_box.py)
sums each coefficient's excess width over its exact continuous range.
Each row compares the same 184 coefficients.

| Depth cap | Tolerance | Narrower | Wider | Reduction in summed excess width |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1/4 | 177 | 0 | 77.21% |
| 4 | 0 | 180 | 0 | 83.09% |
| 4 | 1/4 | 178 | 2 | 81.51% |

At cap four and tolerance 1/4 the joint client certifies 177/184
coefficients, up from 161/184. Two intervals end up wider because
the policies can stop on different boxes. Both are first-layer weights
in seed3. Their largest joint endpoint gaps are approximately 0.01315
and 0.11788, within the requested 1/4. The zero-tolerance run removes
that early stopping effect on these dense fixtures.

The cost depends on how much subdivision the joint pass saves.
These counts include all directed interval operations at cap four.

| Network or set | Tolerance | One axis | Joint |
| --- | ---: | ---: | ---: |
| x(x − y − 1/2) | 0 | 4,835 | 346 |
| x(x − 3) | 0 | 116 | 215 |
| Eight dense networks | 1/4 | 153,397 | 297,845 |

For x(x − y − 1/2), all seven coefficients certify at zero tolerance
at the root. For x(x − 3), the single-axis result is already exact.

Across four caller modes on arm64, the expanded suite ran 2,320
requests per strategy. The one-axis and joint clients each returned
1,996 enclosures and 324 expected unknowns. Fully certified requests
rose from 1,076 to 1,392. These are regression counts across repeated
caps and tolerances.

## Quadratic gradient bounds on monotone faces

For x(3x − 8) on [1, 2], the joint client gives [−23/4, −4].
The minimum is −16/3 at x = 4/3. Neither number is representable in
binary64. The optional `--box-quadratic` client bounds the vertex
value directly and gives [−5.333333333333334, −4] at the root.
This is the tightest possible binary64 enclosure, though the lower
endpoint still cannot certify zero error. The request format matches
`--box-joint` and the response tag is `QUADRATIC_BOX`.

### Choosing the faces

The [program](GradientQuadraticProgram.lean) reuses the joint table
of affine forms. For a product A(x)B(x) with slopes u and v it bounds
each Dᵢ = uᵢ B(X) + vᵢ A(X) over the original box X. If Dᵢ is
nonnegative, the minimum can be sought at the lower endpoint of
coordinate i and the maximum at the upper endpoint. If Dᵢ is
nonpositive the choices reverse. A mixed sign leaves the axis free.
The [Lean proof](GradientQuadratic.lean) justifies fixing all such
coordinates simultaneously by the identity

    A(x)B(x) − A(y)B(y) = ∑ᵢ (uᵢ B(x) + vᵢ A(y)) (xᵢ − yᵢ).

The same real coefficients work at both inputs. Each mixed coefficient
in parentheses belongs to Dᵢ, so every term has the required sign
when moving from a minimizing face or toward a maximizing face.
For x(3x − y − 7) on [1, 2]² the y derivative is −x. Fixing y at
2 for the minimum and 1 for the maximum leaves two quadratics in x.

### Bounding the remaining product

On each face, keep one varying coordinate t in both factors, preferring
the first axis where neither slope is certified zero. The other free
coordinates enter interval intercepts a and b. Setting t to zero in
the affine forms computes these intercepts algebraically, even if zero
lies outside the input box. The network is only evaluated on its domain.
If no direction was fixed, the program uses the original box once.

For (a + ut)(b + vt), take the hull of the two endpoint products and
the unconstrained vertex value

    −((u b − v a)/2)² / (u v).

`chord_vertex` uses the endpoint chord for one side and a completed
square for the other. This covers both signs of curvature. Including
an exterior vertex is safe and can add width. Several free coordinates
can also leave dependence between the two intercepts. The directed
operation count per product grows linearly with the input dimension.

Exact zero curvature needs only the endpoints. An uncertain curvature
containing zero rules out division. If the slice fails, the independent
product on the face is still available. If the entire attempt fails,
the joint bound stands. Biases and singleton bounds skip this pass.
The original strict ReLU sign checks still apply.

`improves` proves that every successful joint enclosure on a nonempty
box survives and that each new interval lies inside its joint interval
on that box. `evaluate_sound` connects all six blocks of the total
derivative to the existing adaptive accuracy and nesting proofs.
These theorems assume the joint client's contracts and sound directed
division. The compiled adapter is tested separately.

### Measurements against the joint client

The [native tests](hardware/check_box.py) check raw endpoints against
a [directed replay](hardware/check_quadratic.py) and compare enclosures
with the exact rational extrema. Each variable below ranges over [1, 2].

| Coefficient | Joint at root | Quadratic at root | Exact |
| --- | --- | --- | --- |
| x(3x − 8) | [−23/4, −4] | [−5.333333333333334, −4] | [−16/3, −4] |
| x(8 − 3x) | [4, 23/4] | [4, 5.333333333333334] | [4, 16/3] |
| x(3x − y − 7) | [−7, −4] | [−27/4, −4] | [−27/4, −4] |

On the last network all seven coefficients certify at zero tolerance
at the root. At depth cap four this cuts directed interval operations
from 10,440 to 585. On x(x − y − 1/2) the joint client already
certifies at the root and the extra work raises the count from 346 to 566.

For the eight seeded dense networks the comparison covers 184
coefficients. Excess width is the returned width minus the exact
continuous width, summed over the same coefficients for both clients.

| Depth cap | Tolerance | Narrower | Wider | Excess width reduction | Certified, joint → quadratic | Directed operations, joint → quadratic |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1/4 | 107 | 0 | 95.20% | 152 → 184 | 12,776 → 23,776 |
| 4 | 1/4 | 105 | 6 | 85.39% | 177 → 184 | 297,845 → 24,144 |
| 4 | 0 | 125 | 0 | 97.81% | 0 → 0 | 378,208 → 671,796 |

At tolerance 1/4 the quadratic client stops at the root on all eight
networks. The joint client sometimes subdivides further, leaving six
final intervals narrower than their quadratic counterparts. The largest
quadratic endpoint error among those six is about 0.0591. At zero
tolerance neither client certifies any of the 184 coefficients by
depth four, and the extra arithmetic increases the total cost.

Across four caller rounding modes on arm64, each client returned
2,136 enclosures and 324 expected unknowns in 2,460 requests.
Fully certified requests rose from 1,472 to 1,676 across the tested
depth caps and tolerances.

## Low-rank products in the affine image

The optional `--box-low-rank` client uses the same request format as
`--box-quadratic` and returns `LOW_RANK_BOX`. It keeps all input
coordinates coupled through the two affine factors. For example, on
[1, 2]² the minimum of (x + y)(3x + 2y − 17) occurs at (7/6, 2).
The quadratic client gives [−36.75, −20] at the root. The low-rank
client gives [−30.083333333333336, −24], the tightest binary64
enclosure of [−361/12, −24].

### From the input box to a polygon

Write A(x) = c + u·x and B(x) = d + v·x. The Hessian of A(x)B(x)
is uvᵀ + vuᵀ, of rank at most two. Map the input box to the plane
with coordinates (B,A). Each input interval contributes a segment
in direction (vᵢ,uᵢ). Their translated sum is a zonotope, possibly
just a segment or a point.

For fixed B, the product is linear in A. The two ends of the vertical
slice through (B(x),A(x)) therefore bracket the product at x. When B
is negative their roles reverse. At B = 0 both products are zero.

[GradientZonotope.support](GradientZonotope.lean) proves that whenever
some vᵢ is nonzero, the upper end of this slice lies on a face
maximizing A − r B for some r = uᵢ/vᵢ. For each candidate slope, the
proof considers both ends of the face in the B direction. It chooses
the largest slope whose right end still reaches B(x). The next
larger slope, if present, puts the left end of the chosen face at
or below B(x). Interpolation along the face then recovers B(x)
exactly. Applying the argument to −A gives the lower end as well.
This handles parallel generators and collapsed input intervals.

### Directed evaluation and fallback

The [program](GradientLowRankProgram.lean) visits both faces for each
candidate ratio. It forms D = A − r B coefficient by coefficient.
A strictly positive coefficient fixes that input high for the maximum
of D and low for the minimum. A strictly negative one reverses the
choices. A coefficient interval touching zero leaves the input free.
On an exact support face D is constant, even when several parallel
generators vary. With directed arithmetic we enclose D and B over
the entire retained face and apply the scalar quadratic client to

    (D + r t)t,    t ∈ B(face).

The hull of these results covers the product on the entire box.
There are at most 2n face evaluations for n inputs, each with linear
cost in directed operations. The program needs no slope ordering or
enumeration of the original box edges.

An exactly zero vᵢ contributes no candidate ratio. Its coordinate
still participates in D for all other directions. If no candidates
remain, a denominator has uncertain sign, or any required operation
fails, the coefficient keeps its previous quadratic bound. A partial
sweep cannot justify an intersection. The new pass skips biases,
singleton bounds and boxes with fewer than two varying coordinates.
ReLU sign checks and witness selection are unchanged.

[GradientLowRank.enclose_sound](GradientLowRank.lean) proves containment
for the directed sweep. `improves` proves that a successful quadratic
enclosure on a nonempty box survives and every resulting interval
is a subset of its previous interval at that node. `evaluate_sound`
provides the total derivative and enclosure premises for the existing
adaptive accuracy and nesting results. These use the same decoding,
arithmetic and directed division contracts as the quadratic client.
The compiled adapter is checked separately.

### Measurements against the quadratic client

Each variable below ranges independently over [1, 2]. All four
low-rank results at the root are the tightest possible binary64
enclosures of the continuous extrema.

| Coefficient | Quadratic | Low rank | Exact |
| --- | --- | --- | --- |
| (x + y)(3x + 2y − 17) | [−36.75, −20] | [−30.083333333333336, −24] | [−361/12, −24] |
| (x + y)(17 − 3x − 2y) | [20, 36.75] | [24, 30.083333333333336] | [24, 361/12] |
| (x + y)(3x + 3y − 18) | [−36.75, −18] | [−27, −24] | [−27, −24] |
| (x + y + z)(2x + 3y + 4z − 27) | [−96.75, −33.75] | [−65.33333333333334, −54] | [−196/3, −54] |

On the eight seeded dense networks, 45 of 184 root intervals narrowed
and none widened. Summing the returned widths minus the exact continuous
widths gave 1.69510 for the quadratic client and 5.88253 × 10⁻¹² for
the low-rank client. The largest remaining excess width was about
4.59 × 10⁻¹². Coefficient rounding, uncertain face choices and
interval evaluation of the projected quadratic can all leave slack.
The proof makes no general claim of optimal rounding.

| Depth cap | Tolerance | Certified out of 184, quadratic → low rank | Directed operations, quadratic → low rank |
| ---: | ---: | ---: | ---: |
| 0 | 1/4 | 184 → 184 | 23,776 → 46,138 |
| 0 | 1/4096 | 111 → 130 | 23,873 → 46,246 |
| 4 | 1/4096 | 130 → 138 | 668,176 → 1,346,478 |
| 4 | 0 | 0 → 0 | 671,796 → 1,355,528 |

The additional work roughly doubled the operation count here.
Certification still needs inner witnesses close enough to both ends.
The sweep tightens the outer interval without adding any samples.
Different stopping depths can change the comparison of final intervals.

The [native tests](hardware/check_box.py) compare endpoint words with
a [directed replay](hardware/check_low_rank.py) and check containment
against rational edge extrema. On 96 additional seeded boxes with
two to five inputs, 518 of 1,728 coefficients narrowed. The count
with both endpoints optimally rounded rose from 1,106 to 1,507.
A separate case checks that an overflowing final ratio after two
successful directions preserves the previous enclosure.

Across four caller rounding modes on arm64, the expanded box suite
ran 2,700 requests per client. The quadratic and low-rank clients
each returned 2,376 enclosures and 324 expected unknowns. Fully
certified requests rose from 1,768 to 1,836 across repeated depths
and tolerances.

## Extremum witnesses from the zonotope

`--box-witness` uses the same input as `--box-low-rank` and returns
`WITNESS_BOX`. The outer evaluator, strict activation checks and
subdivision rule stay the same. The new sampler uses the supporting
faces to find inputs that can close gaps in the stopping test.

For example, set s = x + y + z on [1, 2]³. The product (3s − 27)s
is smallest at s = 9/2. From the all-low corner a single coordinate
can take s only as far as 4. From the all-high corner it can take s
down to 5. Moving all three together reaches (3/2, 3/2, 3/2). The
directed evaluation there supplies the missing minimum −243/4.
All eight coefficients in this fixture certify at zero tolerance
at the root, up from four.

### Reconstructing the input

For a support slope r and a choice of upper or lower face, maximize
the corresponding signed functional ±(A − rB). Fix coordinates with
nonzero signed coefficients at their maximizing endpoints. For each
tie, choose its endpoint first to minimize B, then to maximize B.
This gives two input corners L and H. Interpolating them with one
shared parameter t covers the support segment in the (B,A) plane,
even when several parallel generators contribute.

[GradientZonotope.boundary_segment](GradientZonotope.lean) constructs
such a segment through the desired B value on either boundary.
On that segment, write the product as (a + tu)(b + tv). To find
both extrema it suffices to test the endpoints and, when uv is
nonzero, any strictly interior stationary parameter

    t = −(av + bu) / (2uv).

[GradientWitness.attains](GradientWitness.lean) proves that for
arbitrary real affine factors on an ordered finite box the candidate
inputs include a global minimum and a global maximum. It handles
negative B, flat products, collapsed coordinates and constant B.
When B is constant the two signed corners of A suffice.

### Binary64 evidence

The [selector](GradientWitnessProgram.lean) propagates integer affine
changes from the same lower corner in each input direction. It compares
support slopes by cross multiplication and tracks rational parameters
and product values until it selects an input. It considers both gaps
of each unresolved product independently. A candidate must reach the
requested threshold in the integer model to trigger a trial. The
selector keeps at most one new input per gap and removes duplicates,
including previous corners and edge trials.

The real theorem precedes conversion to binary64. Rounding each input
coordinate can move the point away from an extremum. The candidate
score never enters the certificate. [GradientBox.trialPoint_sound](GradientBox.lean)
justifies testing general samples for finiteness and membership in
every closed input interval. The older edge proposals retain their
strict interior check. Rejected samples and failed directed evaluations
add no evidence. A successful probe can improve the inner witnesses
for every coefficient. `probe_bounds` proves the outer bounds at that
node stay unchanged. An earlier stop can still change the final box
returned at a given depth cap.

### Measurements against the low-rank client

For the same eight dense networks, all 184 coefficients certify at
the root at tolerance 1/4096. The counts below include directed
interval operations for point evaluations and stopping checks. They
exclude integer work for selecting the inputs.

| Depth cap | Tolerance | Certified out of 184, previous → witnesses | Directed operations, previous → witnesses |
| ---: | ---: | ---: | ---: |
| 0 | 1/4096 | 130 → 184 | 46,246 → 47,794 |
| 4 | 1/4096 | 138 → 184 | 1,346,478 → 48,162 |
| 4 | 2⁻²⁴ | 131 → 184 | 1,346,885 → 48,234 |
| 4 | 1/4 | 184 → 184 | 46,506 → 46,506 |
| 4 | 0 | 0 → 0 | 1,355,528 → 1,355,528 |

At tolerance 1/4096 the additional samples increase the root operation
count by 3.3% and avoid 96.4% of the work at cap four. At zero
tolerance even a perfectly placed sample cannot certify an inexact
outer endpoint. On (x + y)(3x + 2y − 17) the true minimum −361/12
at (7/6, 2) remains uncertified at zero tolerance.

The integer search has a cost even when no new trial is evaluated.
In a local arm64 timing run at cap four, processing the eight networks
at tolerance 1/4096 took about 1.25 s with the low-rank client and
63 ms with witnesses. At zero tolerance the times were 1.13 s and
2.55 s, respectively. These are medians of five timed batches after
one warm-up, alternating client order, with other checks running.
Each batch included process startup and used caller mode zero.
The 1/4096 batches repeated the eight networks twice and the times
are divided by two. The zero-tolerance batches used one repetition.

The [native checks](hardware/check_box.py) compare raw endpoints and
certification flags with a [rational witness calculation](hardware/check_witness.py).
The latter recovers the second factor by differencing gradients at
two output biases and fits each segment quadratic through three values.
The continuous extrema for these small cases come from an independent
enumeration of the original box edges.

On the additional 96 seeded boxes with two to five inputs, all 1,728
root enclosures were identical between the two clients. At tolerance
1/4096, certifications rose from 1,180 to 1,728. At zero tolerance
they rose from 975 to 1,267. Across 2,980 requests per client on arm64
in four caller rounding modes, both clients returned 2,656 enclosures
and 324 expected unknowns. Fully certified requests rose from 1,896
to 2,216 across the tested tolerances and depth caps.

## Optimal binary64 stopping

A nonzero endpoint gap can be unavoidable. For example, the minimum
of x(3x − 8) on [1, 2] is −16/3 at x = 4/3. Neither the input nor the
minimum has a finite binary expansion. A lower endpoint rounded down
from −16/3 is already optimal even though its absolute error is positive.

### Exact criterion

Let V be the nonempty set of exact values of one coefficient over the
real input box. Suppose the finite binary64 interval [L, U] encloses V.
[GradientOptimal.tightest_iff](GradientOptimal.lean) proves that every
other finite binary64 enclosure of V contains [L, U] exactly when L = U
or both of the following hold.

* Some value in V is strictly less than the successor of L.
* Some value in V is strictly greater than the predecessor of U.

The witnesses may differ. Neither needs to attain an extremum.
The proof uses numerical order, identifying the two signed zeros.
If one of the inequalities fails, moving that endpoint inward one
step still encloses V. Equality with the inward neighbor therefore
does not suffice. Equality with the current endpoint always suffices
for that side, including at a finite extreme with no finite successor
or predecessor. For a singleton value 2⁻¹⁰⁷⁵, both endpoints of
[0, 2⁻¹⁰⁷⁴] are necessary.

### Checking witnesses and stopping

The [executable checker](GradientOptimalProgram.lean) reuses the guided
corners and zonotope support segments. It retains an exact rational
interpolation parameter for the selected candidates. Even a directed
binary64 evaluation at a perfectly chosen input can lose the strict
inequality by rounding up to the successor or down to the predecessor.

Each candidate must have a positive denominator D and pass every
closed input bound. The checker recomputes all six gradient blocks at
the resulting rational input. With S = 2¹⁰⁷⁴ and R = SD, the integer
model and inputs have scale R, the two activation layers have scales
R² and R³, and the residual has scale R⁴. The common gradient scale
is R⁷. Multiplying a binary64 endpoint in units of 1/S by DR⁶ puts
it on the same scale. Comparisons use integer arithmetic throughout.

[GradientOptimal.score_sound and verdict_sound](GradientOptimal.lean)
justify the checked values and the resulting optimality flag. The
search may miss a witness. A clear bit leaves optimality undecided.
The proposed masks, scores and ordering need no accuracy guarantee.
The existing directed evaluator supplies the outer enclosure and
derivative validity. The new samples only affect stopping.

Use `--box-optimal` with the same input as `--box-witness`. The
`OPTIMAL_BOX` response keeps the absolute tolerance mask in field six
and appends a separate optimality mask in field seven. Both fields
are `-` for an unknown result. At each successful node the planner can
stop if every coefficient passes at least one test. For example,
`101010` and `111101` together justify stopping. The depth cap and
absence of a legal split can still end refinement without a certificate.
Both masks are computed again for the returned table on the original
box. A local certificate does not automatically transfer to a parent.

[GradientOptimal.done_sound and sampling_optimal](GradientOptimal.lean)
prove the mixed stopping rule and connect the optimality verdict to
a successful adaptive low-rank evaluation. As before, the native
adapter is tested under decoding and directed arithmetic contracts.

### Measurements against the witness client

At depth cap four and zero tolerance the following fixtures stop at
the root. Counts cover all gradient blocks. The operations column
counts directed interval operations and excludes exact integer work.

| Fixture | Zero tolerance | Optimal | Directed operations, witness → optimal |
| --- | ---: | ---: | ---: |
| x(3x − 8) | 3/6 | 6/6 | 2,673 → 317 |
| (x + y)(3x + 2y − 17) | 13/15 | 15/15 | 16,199 → 1,779 |
| (x + y + z)(2x + 3y + 4z − 27) | 15/17 | 17/17 | 45,107 → 2,952 |

The new mode stays opt-in. On the eight dense networks, zero of
184 coefficients earned optimality at cap four. Directed counts
stayed at 1,355,528 with zero tolerance and 48,162 at 1/4096.
At 1/4096 all 184 already passed the tolerance test. A local arm64
run took about 65 ms for the eight networks with witnesses and 183 ms
with the extra check. On the three-input fixture above the time fell
from 74 ms to 14 ms. Times are medians of three batches after warm-up,
alternating client order with other checks running. They include process
startup, using caller mode zero and four repetitions per batch for the
three-input fixture with time divided by four.

The [native regression suite](hardware/check_optimal.py) compares raw
endpoints, both masks and depth-dependent stopping with an independent
enumeration of exact edge extrema rounded outward once. Across four
caller rounding modes, 1,248 requests gave 1,012 enclosures and 236
expected unknowns. The [Lean checks](tests/DirectedGradient.lean)
cover zero signs, subnormal steps, unequal spacings around one, finite
extremes, strict comparisons and invalid rational samples.

On the separate [96 seeded boxes](hardware/check_box.py) with two to
five inputs, 1,507 of 1,728 root intervals were already the tightest
binary64 enclosures. The new test identified all 1,507 and flagged
none of the other 221. Only 1,267 passed the zero-tolerance test.
This measures coverage on those examples. The proof of the executable
checker guarantees soundness for arbitrary proposals.

## Direct bounds from rational extrema

`--box-rational` uses the support segments to contract the outer
intervals, then runs the independent optimality check. It accepts the
same requests as `--box-optimal` and returns `RATIONAL_BOX` with the
same absolute tolerance and optimality masks.

The key extra obligation is coverage. An isolated witness proves that
a value is possible. To discard values outside two proposed endpoints
we must also bound every other input in the closed box.

### From the network to a finite list of values

The [executable pass](GradientRationalProgram.lean) uses integers in
units of 1/S, where S = 2¹⁰⁷⁴. It retains a full vector of coefficients
for each affine form in the original scaled coordinates Sx. It checks
the two extreme corners of every preactivation in the direction of
its own coefficients. A strictly positive minimum keeps the form.
A strictly negative maximum gives the zero form. Any unresolved sign
leaves the original directed result in place.

[GradientRational.factors_sound](GradientRational.lean) proves that
the resulting products equal S⁷ times the exact derivative coefficients
throughout the box. This includes the bias blocks, which use a constant
second factor. Neither collapsed input coordinates nor zero widths
require a division.

For each product the pass uses both support directions at each nonzero
pivot of the second factor. A constant second factor needs just the two
signed corners. The proof relates the integer normal to the real one by
a strictly positive multiplier, so reversing a negative denominator and
breaking ties along a support segment preserve its two endpoints.

On a segment the product has the form (a + tu)(b + tv). The list
contains its endpoint values and, when 0 < t < 1, its value at
t = −(av + bu)/(2uv). A zero denominator produces no interior candidate.
Each value is a ratio of integers. For n inputs this gives at most
6 max(1, n) values per coefficient. Constructing each segment takes
linear work in n, excluding the cost of large integer arithmetic.

[GradientRational.sweep_cover](GradientRational.lean) uses the
zonotope recovery theorem in both directions. For every real input,
some listed value is at most its scaled coefficient and some listed
value is at least that coefficient. These can come from different
segments. No enumeration of the original box edges is needed in the
client.

### Checked outward rounding

The pass selects extrema by cross-comparing the ratios. It tries the
nearest-word routine and steps outward when needed. It checks the
proposal and its inward neighbor, falling back to the
[finite-order search](#complete-binary64-gradient-evaluation).
It checks the actual words after conversion back from the native type.
For endpoints L and U in minimum-subnormal units, every listed p/q
must satisfy

```
q > 0     and     L S⁶ q ≤ p ≤ U S⁶ q.
```

[GradientRational.rounded_sound and enclose](GradientRational.lean)
prove containment independently of the proposal algorithm. A missing
or nonfinite endpoint, invalid denominator or failed comparison keeps
the previous bound. The client intersects successful pairs with the
existing enclosures and skips numerical singletons. A failed base
evaluation still goes through the existing adaptive fallback.

[GradientRational.improves](GradientRational.lean) proves containment
and nesting at a given input box. The same pass applies to probes.
The adaptive plan can change, so the nesting statement compares the
two evaluations at one node. The [sampling theorem](GradientRational.lean)
connects the independent optimality mask to least finite binary64
enclosures of the derivative over the entire original real box.
As before, native guarantees depend on the decoding and directed
arithmetic contracts. Coverage of the outer bounds is proved even if
the separate optimality test fails to find a witness.

### Measurements against the optimal stopping client

On the [96 seeded boxes](hardware/check_box.py), all 221 remaining
loose root intervals contracted. The other 1,507 already had optimal
endpoints. All 1,728 resulting pairs matched independent rational
edge enumeration with a single outward rounding and passed the
optimality test.

For the eight dense networks, all 184 coefficients reached optimality
at the root. Summed excess width is the sum of returned widths minus
the exact real range widths. For these examples the unavoidable
binary64 contribution is 5.30361 × 10⁻¹⁴.

| Zero tolerance | Previous client | Rational bounds |
| --- | ---: | ---: |
| Tightest pairs at the root | 0/184 | 184/184 |
| Summed excess at the root | 5.88253 × 10⁻¹² | 5.30361 × 10⁻¹⁴ |
| Summed excess at depth cap four | 8.46259 × 10⁻¹³ | 5.30361 × 10⁻¹⁴ |
| Directed operations at depth cap four | 1,355,528 | 45,810 |
| Time at depth cap four | 4.31 s | 0.45 s |

None of those 184 passed zero absolute tolerance. The two masks
continue to express distinct guarantees. At tolerance 1/4096 both
clients certified every coefficient and the additional exact work
increased the time from 201 ms to 503 ms. This mode stays opt-in.
The arm64 timings are medians of three batches after a warm-up,
alternating order with other checks running. Each batch includes
process startup and one pass over all eight networks in caller mode
zero. Directed operation counts exclude integer work.

The [native regression suite](hardware/check_optimal.py) checked
1,248 requests in four caller rounding modes against independently
computed extrema and stopping decisions. It returned 1,012 enclosures
and 236 expected unknowns. The [Lean fixture](tests/DirectedGradient.lean)
also exercises malformed endpoint conversions, signed half-subnormals,
both signs of curvature and zero-inclusive activation ranges.

## Complete binary64 gradient evaluation

[GradientRational.binary64_complete](GradientComplete.lean) proves that
the [direct sweep](GradientRationalProgram.lean) returns the tightest
finite binary64 interval for each parameter derivative of the
two-hidden-layer network. It applies to finite binary64 parameters and
target, arbitrary finite widths and a nonempty closed binary64 input
box. The two remaining conditions are exact real statements.

* Every preactivation in both hidden layers is nonzero everywhere on
  the box, including its boundary.
* Every gradient coefficient stays between −MAX and MAX, where MAX
  is the largest finite binary64 value. By `fits_iff`, this includes
  nonrepresentable extrema such as −16/3 and positive values smaller
  than the least subnormal.

`direct_iff` proves that these conditions are necessary and sufficient
for this algorithm to return a table on valid data. `direct_optimal`
also proves the total derivative at every real input in the box and
matches the output list to the parameter coordinates in order. Each
interval is contained in every other finite binary64 enclosure of that
coefficient. Different coefficients may attain their extrema at
different inputs.

### Why the sweep succeeds

1. `factors_iff` derives both sets of masks. An affine preactivation
   whose corner extrema straddle zero must vanish on the segment
   joining those corners. Once the first layer is resolved, the same
   argument applies to the second layer.
2. `sweep_attained` proves that each candidate comes from a real
   input in the box. Combined with `sweep_cover`, this gives
   `exact_sweep`. The least and greatest ratios are attained extrema.
3. `rounded_complete` proves that rounding each extremum outward
   succeeds and gives the least enclosing pair. Exact integer checks
   establish that the proposed endpoint covers the extremum and the
   next word inward excludes it. If that fast path fails, bisection
   finds the last covering key in at most 64 steps, reversing the
   finite order for upper bounds. Both zeros share a key. The final
   coverage check accepts the resulting pair whenever the range fits.

### Direct and adaptive clients

`--box-complete` takes the same input as `--two-hidden`, with no depth
or tolerance fields. It returns `COMPLETE_BOX` followed by all endpoint
pairs or `none`, then the environment and flag checks. It needs no
subdivision or separate stopping masks. The Lean proof covers the
integer algorithm on raw words. The native parser, bit conversions
and compiled execution are tested separately. The qualification
client limits each width to 64.

The adaptive `--box-rational` client starts with a directed forward
and backward evaluation. That prerequisite can fail even when every
gradient fits. In a [regression](hardware/check_complete.py), x ranges
over [2, 3] and the first activation is MAX times x. The second layer
has weight zero and bias one. With readout weight one, output bias
zero and target 3/4, the residual is 1/4. The first activation overflows
binary64 everywhere, yet the second weight derivative ranges from
MAX/2 to 3 MAX/4. The direct client returns the whole table.

Across four caller rounding modes the direct client returned 608
optimal tables and 44 expected unknowns in 652 requests. The tests
compare endpoint words against independent rational edge enumeration
and include both signs of MAX and values one minimum subnormal beyond.
On the eight dense networks the direct and adaptive rational clients
agreed numerically on all 184 pairs. Raw zero signs can differ. The
direct batch took 49 ms versus 457 ms for the adaptive client at zero
tolerance and depth cap four. These are arm64 medians of five batches
after warm-up, alternating order with other checks running, including
process startup in caller mode zero.

## Boxes crossing activation boundaries

[GradientBoundary.binary64_crossing](GradientBoundary.lean) allows
the activation pattern to change within the input box. Its domain is
the set of **strict inputs**, all real points in the closed box where
every preactivation in both hidden layers is nonzero. At each such
input the theorem proves the total derivative with respect to the
parameters. For every coefficient it returns the smallest closed
binary64 interval containing all those derivatives together.

With a valid finite model and nonempty input box, `evaluate_iff` gives
two conditions for success.

* At least one strict input exists.
* Every coefficient at every strict input stays within the finite
  binary64 range.

If either fails, the reference evaluator returns `none`. In particular,
a box lying entirely on an activation plane can have no strict input.
The result leaves open whether the loss is differentiable at individual
zeros, including cases where cancellation might make that possible.
It assigns no derivative to ReLU at zero. A successful result for a
crossing box therefore has a different domain from the full-box
guarantee of `--box-complete`.

### Why limits matter

Take x in [0, 1], first preactivation 3x − 1, second preactivation
equal to the first activation, unit readout, no output bias and target
−1. Only x in (1/3, 1] is strict. The first weight derivative is 3x²,
with range (1/3, 3]. The lower endpoint of the least closed interval
is a limit. Its binary64 encoding after rounding down is
`0x3fd5555555555555`. Including an inactive derivative on the entire
left side would incorrectly lower the bound to zero.

For a two-dimensional example, take (x, y) in [−1, 1]², first
preactivation x + y, second preactivation ReLU(x + y) − 1/2, unit
readout, no output bias and target 1. Both activation planes cut the
square. With s = x + y, the second weight derivative is s(s − 3/2)
on the active side s > 1/2 and zero on the other strict regions. Its
tight range is [−9/16, 1], with the minimum at s = 3/4. The first bias
derivative approaches −1 from the active side as s decreases to 1/2.
The [Lean fixtures](tests/GradientBoundary.lean) check the full table.

### Exact cuts and extrema

1. Enumerate both layers' sign patterns. For each pattern, express the
   preactivations as signed affine forms and require them all to be
   strictly positive. The fixed masks give the same six gradient
   blocks as in the stable sweep.
2. [Clip the box](GradientClip.lean) one plane at a time using rational
   coordinates. Keep points on the closed positive side and add exact
   intersections of segments between opposite signs. Reject a step
   with no strictly positive point. If all points on the new plane
   lie on a segment joining two of them, `trim` can keep just those
   two. It verifies the interpolation in every coordinate before
   removing any point. The support proof shows that the
   point list can match or improve every linear objective at every
   surviving strict input. Each retained point is approachable by
   strict inputs of that pattern. This last check excludes patterns
   that are feasible only after replacing strict inequalities by weak
   ones.
3. For a product of affine factors, slice through a given input at
   constant second factor. The first factor can be optimized in either
   direction on a segment between listed points. Evaluate the quadratic
   on every such segment, including its interior stationary point when
   present. Diagonals are safe because the relaxed region is convex.
4. `exact_candidates` proves coverage and attainability in the closure
   of the strict gradient values. Taking the closure preserves exactly
   the same closed interval enclosures. The existing binary64 rounding
   proof then gives optimality across all patterns.

This is an executable reference algorithm for small problems. It
enumerates 2^(h+k) masks and starts with 2^n corners. Each cut can add
quadratically many points and the product sweep considers every pair.
The Lean theorem applies to arbitrary finite widths. For stable boxes
the earlier zonotope sweep avoids this enumeration.

### Running the reference check

From the repository root, run

```sh
lake build GradientSubtree
python3 experiments/activation_boundaries/check.py
```

The [Lean driver](experiments/activation_boundaries/Main.lean) runs
with `lake env lean --run experiments/activation_boundaries/Main.lean`.
Each line starts with n, h and k, then the same decimal words as
`--box-complete` for the input bounds, W, b, U, d, v, output bias
and target. Omit the caller mode. The exhaustive mode accepts n ≤ 2 and
h + k ≤ 4. It returns comma-separated lower:upper words or `none`,
including on malformed or oversized requests.

The [independent check](experiments/activation_boundaries/check.py)
intersects pairs of lines, finds the edges of each feasible polygon
and reconstructs the quadratic on each edge. It extrapolates the
one-sided values from three strict inputs along a segment towards
the vertex average. This checks the Lean reference program separately
from the native directed arithmetic tests.

Across 77 requests, 70 tables matched all 873 independently computed
binary64 endpoint pairs. Seven requests returned the expected
`none` for invalid inputs, overflow or an empty strict domain.

## Adaptive activation-region subdivision

[GradientSubdivision.binary64_subdivision](GradientSubdivision.lean)
gives the same least binary64 intervals over strict inputs as the
exhaustive crossing theorem. The guarantee still includes one-sided
limits, and the derivative at a kink remains unspecified. On valid
data, `evaluate_iff` proves that a table exists exactly when there is
at least one strict input and all parameter derivatives at strict
inputs stay within the finite binary64 range.

### Choosing the calculation

The first pass tests signs on the whole box using the exact affine
forms. If all signs are strict, the evaluator takes the zonotope sweep
without constructing corners. `stable_result` proves equality with
`GradientRational.direct`, including its behavior on overflow.

Otherwise, subdivision starts with the distinct corners of the box.
The evaluator processes the first layer one neuron at a time. For each
surviving first-layer mask, it forms the second-layer preactivations
and processes those neurons on that region. Within each layer it visits
indices in descending order. The choice to split depends on the exact
signs in each region.

| Signs present among the retained points | Action |
| --- | --- |
| Both positive and negative | Cut along the exact activation plane and keep both sides |
| One strict sign, possibly with zeros | Keep just that mask and reuse the closed geometry |
| All zero | Discard the branch before processing another neuron |

The [shared clipping step](GradientClip.lean) applies these tests to
each proposed side. Zero-valued points can remain in the geometry
because they describe limits from a strict side. They cannot justify
a branch on their own. `layer_feasible` proves that a partial mask
survives exactly when a strict input realizes it. `leaves_spec`
extends that result to the two layers together. Reordering the plane
intersections preserves the region for each complete mask.

A clipped region can have oblique faces. On these regions the
evaluator uses the segment calculation from the crossing theorem.
It combines all exact candidates before rounding either endpoint.
Dropping an infeasible branch requires no error tolerance, depth
limit or floating-point sign heuristic.

### Running the adaptive evaluator

Use the same requests as the exhaustive driver. The separator passes
the remaining flags through Lean to the program.

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --adaptive --profile
```

Omit `--profile` for just the pairs or `none`. With profiling enabled,
the first field is `stable` for the direct sweep, the number of strict
regions for subdivision, or `invalid` for a rejected request. Adaptive
mode accepts up to two inputs and 24 hidden units in total. These
limits apply to the experimental driver. The theorem allows arbitrary
finite widths. A crossing box can still have exponentially many
corners and feasible masks.

### Subdivision measurements

The [independent check](experiments/activation_boundaries/check.py)
compares the feasible masks counted by line intersections with the
number of regions retained by the Lean evaluator. The same run checks
the endpoint words against the rational polygon calculation. On the
48 seeded two-input networks the exhaustive mode tries 768 complete
patterns. The adaptive mode resolves one network with the direct sweep
and retains 186 regions across the other 47 networks.

The following times are milliseconds for one complete request through
the Lean interpreter on arm64. They are medians of three runs after
one warm-up, alternating order in one process with other checks
running. They include parsing and output formatting, excluding process
startup. Both modes use the same shortcut for a forced sign. These
small examples measure the benefit of reusing partial regions. The
number of regions alone does not predict the cost of sweeping the
segments in each region.

| Fixture | Possible masks | Strict regions | Exhaustive ms | Adaptive ms |
| --- | ---: | ---: | ---: | ---: |
| correlated | 16 | 2 | 195 | 55 |
| seed1 | 16 | 4 | 2,109 | 1,414 |
| seed6 | 16 | 2 | 208 | 53 |

A separate one-input case has twelve identical first neurons with
preactivation x on [−1, 1], twelve second neurons with identity weights
and unit bias, one nonzero readout weight of one, output bias zero and
target two. Only two of the 16,777,216 masks are feasible. Writing
a = ReLU(x), the residual is a − 1, every readout derivative is a² − 1
and the active first weight derivative is x(x − 1). The test checks
all 193 coefficients against these formulas. The adaptive request
took about 22 seconds in a single run including interpreter startup.
We did not run exhaustive enumeration on this case.

In total the adaptive check matched 1,066 endpoint pairs across 71
successful requests and seven expected unknowns. The exhaustive check
matched all 873 pairs and seven unknowns on the original 77 requests.
Both checks exercise the Lean reference driver independently of the
native arithmetic adapter.

## Certified branch-and-bound with extremum witnesses

[GradientPruning.binary64_pruning](GradientPruning.lean) proves that
skipping work on feasible activation regions preserves the least
binary64 enclosure of each parameter derivative. The strict-input
domain, one-sided limits and success conditions are the same as for
adaptive subdivision. Stable boxes still take the direct zonotope
path. The new search runs after subdivision has constructed the
feasible regions, before the quadratic segment sweeps.

### When is it safe to skip a region?

The search treats each gradient coefficient separately. On each
region its value is a product of two affine factors, with the common
positive scale from the rational evaluator. Cache both factor values
at each listed point. Initialize L and U to the least and greatest
**products at the same point** across all regions. Each such value is
a witness on a constant segment. At a boundary the witness can be a
limit approached from its own strict region.

For a region, form the independent ranges of the two factors and
multiply them using the four-corner interval product. If this entire
outer bound lies in [L, U], including equality, skip the region for
that coefficient. The bound can overestimate the product because the
two factors depend on the same input. That can cost extra work, but
only genuine witnesses can change L or U.

For the remaining regions, examine each unordered pair of distinct
listed points once. Write (a, b) and (c, d) for the factor values at
the two ends. The product along their segment is

```
(1 − t)² ab + 2t(1 − t) (ad + bc)/2 + t² cd,    0 ≤ t ≤ 1.
```

The three weights are nonnegative and sum to one. The two endpoint
products already lie in [L, U]. If the middle Bernstein coefficient
(ad + bc)/2 does too, the segment cannot improve either extremum.
Otherwise the search solves the quadratic exactly and updates the
witnesses before continuing. The middle coefficient itself need
never be attained.

For example, consider two segments with factor pairs (1, 0) to (0, 1)
and (1/2, 0) to (0, 1/2). Every vertex product is zero. The first
segment gives a maximum of 1/4 at t = 1/2. This suffices to discard
the second segment's entire region because its independent product
bound is [0, 1/4]. In reverse order both quadratics are solved and
the final range is still [0, 1/4]. The [Lean fixture](tests/GradientPruning.lean)
checks both orders.

`search_spec` proves that both returned endpoints come from the full
candidate family and bound every member of that family. `pruned_exact`
transfers coverage and attainability in the closure to just those two
values. Binary64 rounding happens after the search. An empty strict
domain supplies no initial witnesses and returns `none`. An extremum
beyond the finite range also returns `none`.

### Running and measuring pruning

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --pruned --profile
python3 experiments/activation_boundaries/check.py
```

Use the same input as `--adaptive`, with the same experimental limits.
Omit `--profile` for just pairs or `none`. The profile for a subdivided
request starts with five colon-separated counts, in order.

1. Strict regions.
2. Region and coefficient combinations skipped by the independent bound.
3. Possible unordered segments summed over all regions and coefficients.
4. Segments tested against the middle coefficient.
5. Exact quadratic solves.

The `stable` and `invalid` tags retain their earlier meanings. Counters
measure work in the Lean reference program. They exclude construction
of the regions, vertex evaluations and the final rounding step.

Across 78 requests the pruned evaluator matched 1,066 independently
checked pairs and seven expected unknowns. Of the 3,275 combinations
of region and coefficient, 3,038 needed no segment sweep. Of 15,338
possible segments, 1,168 reached the middle-coefficient test and 231
needed an exact quadratic solve. In the oblique example, 19 of 21
region and coefficient combinations were skipped and four of 84
possible segments needed a solve.

| Fixture | Adaptive ms | Pruned ms |
| --- | ---: | ---: |
| correlated | 48.1 | 24.7 |
| seed1 | 1,204.4 | 273.5 |
| seed6 | 46.7 | 27.5 |
| oblique | 73.5 | 20.4 |

These are paired arm64 Lean interpreter measurements from the same
run with the same endpoints, without profiling. Times include parsing
and formatting and exclude startup. Each entry is the median of three
runs after a warm-up, alternating order with other checks running.
The comparison includes caching affine values and eliminating repeated
and reversed pairs. It does not isolate the cost of each pruning test.

## Pruning during activation-region construction

[GradientSubtree.binary64_subtree](GradientSubtree.lean) proves the same
least binary64 enclosures over the strict domain while constructing
regions depth first. The search can discard a crossing in **either**
hidden layer before intersecting any segments with its plane. This
saves both the geometry and the gradient computations below that node.

By default the search visits neurons in descending index order and
takes the negative side first. [Boundary selection](#certified-boundary-selection)
chooses the next neuron within the layer. [Branch ordering](#certified-branch-ordering)
chooses which child supplies the first witnesses.
One-sided steps reuse the geometry. A zero-only preactivation has no
strict child. At each completed, nonempty region, solve the affine
products using the segment pruning above. Store the hull of these exact
rational ranges with the results of earlier leaves. The two endpoints
for a coordinate may come from different regions and may be one-sided
limits. A partial mask never supplies an endpoint, even when it has a
strict input so far. A later neuron could still be identically zero.

At a crossing with witnesses already available, compute a rational
interval bound for every gradient block on the current region.

1. Range each input and first preactivation over the listed points.
   The support theorem bounds every linear objective there.
2. Propagate intervals through both ReLUs, the residual and the backward
   products. If a preactivation can have either sign, include both the
   zero and active deltas. A one-sided interval touching zero permits
   just the nonzero sign **on this strict domain**. This rule cannot
   establish differentiability at zero or certify a strict sign on a
   closed input box.
3. Skip both children only if every coordinate bound lies inside the
   corresponding witnessed range. Equality suffices. The test can stop
   at the first coordinate that escapes.

`envelope_sound` bounds the gradient products for every consistent
strict completion. `search_spec` proves that only full-region extrema
supply endpoints and that the final table covers every strict input.
`exact_search` extends coverage to the closure. The final rounding
and finite-range checks are unchanged. Stable boxes still take the
direct zonotope path. Empty strict domains and out-of-range gradients
still return `none`.

### A split that disappears

Use first activations max(0, −x) and max(0, x), and one second
activation max(0, |x| − 1). Set the output weight to zero and the
residual to one. Only the output weight derivative varies, and it
equals that second activation. On [−2, 2] the negative side already
witnesses [0, 1]. The positive side's interval bound is [0, 1] too,
so the search skips the cut at x = 1. On [−2, 3] that one coordinate
can reach 2. The search must continue and returns [0, 2].

The [Lean regressions](tests/GradientSubtree.lean) also cover a
first-layer skip and an infeasible first subtree. The independent
[Python check](experiments/activation_boundaries/check.py) generalizes
the symmetric example to ten second neurons with thresholds 1 through
10 on [−11, 11]. One skipped split avoids constructing eleven of the
22 strict regions. All 45 coefficients have analytic reference bounds.

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --subtree --profile
python3 experiments/activation_boundaries/check.py
```

The input format and driver limits match `--adaptive`. On divided boxes
the profile gives `leaves:splits:skipped` before the result. These count
completed strict regions, expanded two-sided splits and discarded
subtrees. One skipped subtree can contain many regions or no feasible
completion. Omit `--profile` to run the proved evaluator directly.

### Work saved and cost of the bound

The subtree evaluator matched 1,150 independently checked endpoint
pairs and seven expected unknowns across 83 requests. It used 16
direct sweeps. On the other valid requests it visited 211 of 237
strict regions, expanded 170 crossings and pruned seven subtrees.
The 48 seeded cases alone accounted for four pruned subtrees and
eleven avoided regions. All four skips occurred in three networks.

The shared clipper now stores the coordinates of each new intersection
once. Otherwise a point represented as a function can replay earlier
cuts every time a descendant requests a coordinate.
[GradientClip.materialize_eq](GradientClip.lean) proves this preserves
the exact list. Both columns below use this change, so the older
timings above come from a different version of the clipper.

| Fixture | After construction ms | During construction ms |
| --- | ---: | ---: |
| seed1 | 64.3 | 65.3 |
| seed8 | 103.0 | 78.0 |
| seed14 | 82.3 | 19.5 |
| seed45 | 74.6 | 18.1 |
| oblique | 11.9 | 12.7 |
| first_split | 17.6 | 9.5 |
| second_split | 10.5 | 6.3 |
| one_escape | 10.2 | 10.7 |
| symmetric | 2,082.8 | 988.2 |

Paired arm64 Lean interpreter times use the same warm-up, alternating
order and median of three as above. All endpoint words matched. In
`seed14` just one of six strict regions needed solving. When little
can be discarded, the extra interval pass can cost time. Depth-first
search also seeds the segment solver separately in each leaf, whereas
`--pruned` can use the vertices of every region before any segment
solve. Neither traversal is uniformly faster.

## Coordinate-selective subtree pruning

A subtree can be useful for one derivative and redundant for all the
others. The `--selective` mode of [GradientSubtree](GradientSubtree.lean)
passes a Boolean mask of unresolved gradient coordinates through both
hidden layers. These flags are separate from the neurons' activation
signs. The original `--subtree` mode remains the default in Lean.

The first feasible leaf initializes every coordinate. At each later
two-sided split, compare the current rational bound for each live
coordinate with its witnessed range. Retire the coordinate if the
range contains the bound, including equality. Skip the entire subtree
if that leaves no live coordinates. Otherwise pass the reduced mask to
both children. The second child gets the improved witnesses from the
first child, but retains its own copy of the parent's mask. A narrower
region can justify dropping a coordinate that its sibling still needs.

A final test at a completed leaf can use the smaller clipped region and
the latest witnesses. The solver evaluates the affine products only for
coordinates that survive. Other coordinates carry their previous bounds
forward. The interval pass still computes shared intermediate quantities
and the table still has one entry per parameter.

### Why the returned words agree

- `screen_subset` proves that a retired coordinate stays retired along
  the current path. `screen_sound` proves that the previous witnesses
  cover every consistent strict completion for that coordinate.
- `search_spec` proves coverage and witness provenance for both modes.
  The induction requires each subtree to cover its incoming coordinates
  and preserve every previously covered value.
- `endpoints_eq` proves equality of the rational endpoint lists. Each
  mode covers the other's witnesses because a closed interval covering
  all strict inputs also covers their one-sided limits.
- `selective_eq` proves identical optional tables of binary64 words for
  every ordered input box and integer model. This includes the encoding
  of zero and agreement on `none`. The same `binary64_subtree` theorem
  gives optimality under the decoding, strict-domain and finite-range
  hypotheses in either mode.

### Where the work goes

Consider the earlier example with |x| on [−2, 3]. The negative side
already settles eight of the nine coordinates. Only the derivative of
the output weight can exceed its previous upper bound of 1. The positive
side still needs subdivision at x = 1. Passing just that one coordinate
to both children reduces the possible 36 searches across four regions
to 20. The final leaf checks leave 11 searches and the correct upper
bound of 2.

The [Lean fixtures](tests/GradientSubtree.lean) also check a mask
carried from the first layer into the second and a sibling that must
recover its parent's live coordinate. In the latter case, the output
derivative max(0, x − 3/4) vanishes throughout (0, 1/2). Dropping it
globally would miss its maximum of 1/4 at x = 1.

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --selective --profile
python3 experiments/activation_boundaries/check.py
```

The divided profile is `leaves:splits:skipped:requested:solved`.
The first three counts have the same meaning as for `--subtree`.
The final two count coordinates arriving at leaves and those sent to
the exact region solver after the last check. A region search can
itself skip segments, so these counts differ from the quadratic solve
counts in `--pruned`.

Across 85 requests the independent check matched 1,174 endpoint pairs
and seven expected unknowns. The selective traversal visited 220 of 246
strict regions. Among the 3,812 possible coordinate searches in visited
regions, 3,284 reached the leaves and 2,169 needed exact search. This
saved 528 searches at internal nodes and another 1,115 at leaves,
a reduction of 43.1% in total.

| Fixture | Whole subtree ms | Selective ms |
| --- | ---: | ---: |
| seed1 | 50.4 | 24.9 |
| seed8 | 76.8 | 32.6 |
| seed14 | 19.8 | 19.4 |
| seed45 | 18.6 | 19.1 |
| oblique | 13.4 | 10.7 |
| one_escape | 11.2 | 5.3 |
| across_layers | 10.1 | 5.7 |
| siblings | 35.3 | 17.5 |
| symmetric | 915.9 | 207.2 |

These paired arm64 Lean interpreter measurements use the same driver,
without profiling, and include parsing and formatting. Each time is
the median of three runs after a warm-up with alternating order, while
other checks were running. All returned words agreed. On `symmetric`,
both modes visited eleven leaves. Only 100 of 495 coordinate searches
were needed in selective mode. The mask and interval tests can cost
more than they save when whole-subtree pruning already removes most
of the work.

In a separate paired run over all 48 seeded networks with the same
timing method, selective pruning was faster on 39. The median per-case
speedup was 1.24×. Summing the individual medians gave 2.32 seconds
for whole-subtree pruning and 1.74 seconds for selective pruning.

## Shared affine dependence in subtree bounds

The `--affine` mode uses the same coordinate-selective search with a
tighter bound at internal nodes and leaves. It can exploit cancellation
even before all first-layer signs have been determined.

For example, on [−1, 1]² let the first layer produce two copies of x + 2
and a third activation max(0, y). Subtract the copies, add the third
activation and add 1/2. Independent interval arithmetic gives
[−3/2, 7/2] before the next ReLU and [0, 7/2] after it. Combining the
two copies as functions of the **same x** gives [1/2, 3/2] both before
and after the ReLU. The result is exact even though y crosses zero.
The [Lean fixture](tests/GradientSubtree.lean) checks these bounds
through the output bias gradient with unit readout and zero offset.

### What the bound retains

[GradientSubtreeBounds](GradientSubtreeBounds.lean) represents a
quantity by an affine function of the original inputs and an interval
remainder. At a weighted sum it adds the affine coefficients first,
then ranges that single function over the current clipped points.
The remainders are summed independently. The same rule applies to
second preactivations and the readout residual.

* If the upper endpoint is nonpositive, the activation is zero.
* If the lower endpoint is nonnegative, the activation preserves the
  affine function and its remainder.
* If both signs are possible, the activation becomes an independent
  remainder from zero to the positive upper endpoint. Other neurons
  keep their shared input coefficients.

At a zero-only preactivation these rules describe the activation
value. As before, only strict completions enter the derivative proof.

The backward pass also uses the common prediction error e. With
second-layer signs represented by gates g, readout weights v and
second-layer weights U, the contribution to first neuron j before
its own gate is

```
e · Σₗ Uₗⱼ gₗ vₗ .
```

The bound sums gated coefficients before multiplying by the error.
For example, two paths carrying e and −e cancel exactly even if e
varies. The resulting gradient products still use interval
multiplication for screening. The exact product solver handles any
coordinate whose bound can still improve a witnessed extremum.

### Guarantees

* `extent_exact` proves that affine minima and maxima computed from
  clipped points are exact on the closure of a nonempty strict region.
  `second_exact` applies this result when the cuts include every
  first-layer sign. Each second preactivation then has its least
  closed interval, even if its own sign is still unresolved.
* [`sharedForward_inside` and `envelope_inside`](GradientSubtreeRefinement.lean)
  compare both bounds on the **same** clipped node. The affine
  second-preactivation and residual intervals lie inside the
  independent bounds. If the node contains a strict network input,
  the containment holds for every gradient coordinate as well.
  The latter condition excludes zero-only gates when comparing
  derivative masks. These are local containment theorems. They make
  no claim about elapsed time or total tree size.
* [`endpoints_eq` and `affine_eq`](GradientSubtree.lean) prove exact
  agreement of the extremum lists and the optional binary64 tables
  with the earlier traversals on ordered boxes. Only witnesses from
  completed feasible regions can change the endpoints. The finite
  overflow and empty-domain rules are unchanged.

### Work and timings

```sh
lake build GradientSubtree GradientSubtreeRefinement
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --profile
python3 experiments/activation_boundaries/check.py
```

The input format, driver limits and five profile fields match
`--selective`. The existing modes remain available. On the same 88
requests, the independent check matched 1,222 endpoint pairs and
seven expected unknowns in each mode. Both took 16 direct sweeps.

| Work on divided boxes | Selective | Affine |
| --- | ---: | ---: |
| Strict regions visited out of 255 | 229 | 221 |
| Two-sided splits expanded | 183 | 178 |
| Subtrees skipped | 7 | 10 |
| Coordinates arriving at leaves | 3,390 | 3,300 |
| Exact region searches | 2,258 | 1,982 |

Three added regressions isolate cancellations in a second preactivation
(`shared_inputs`), the residual (`shared_error`) and a first-layer
delta (`shared_delta`). In `shared_error`, two identical active
readout terms have opposite weights. The residual vanishes even though
another second neuron crosses. One feasible leaf witnesses the entire
zero gradient table, so the affine search skips the remaining split.

| Fixture | Selective ms | Affine ms |
| --- | ---: | ---: |
| shared_inputs | 11.5 | 9.4 |
| shared_error | 10.2 | 4.4 |
| shared_delta | 37.7 | 33.7 |
| seed8 | 26.3 | 22.0 |
| seed14 | 15.7 | 16.6 |
| oblique | 8.1 | 8.8 |
| symmetric | 191.1 | 193.1 |

Across the 48 seeded networks, affine pruning needed fewer exact
searches on 25 and the same number on 23, reducing their total from
1,679 to 1,427. Computing the additional affine forms takes time.
It ran faster on 27 networks with a median per-case speedup of 1.01×.
The sums of individual medians were 1.53 and 1.40 seconds respectively.
These paired arm64 Lean interpreter measurements used the same
warm-up, alternating order and median of three as above. All output
words matched. Timings include parsing and formatting, exclude startup
and were collected while other checks were running.

## Quadratic dependence in subtree bounds

For a weight derivative the residual and its other factor depend on
the same input. For example, on the positive half of `folded_product`
the output derivative is x(x−1) for x in [0,1]. Independent multiplication
gives [−1,0]. Both endpoints of the input interval give zero, yet
the minimum is −1/4 at x = 1/2. The negative half already supplies
witnesses for [−1/4,0]. The quadratic screen can retire this coordinate
before splitting the positive half.

A [two-dimensional check](tests/GradientSubtree.lean) keeps a
nonzero remainder even after extracting the dependence on x. For
x in [0,1] and y in [0,1/8], the output weight product x(1−x+y)
has upper bound 9/8 by independent multiplication. The new bound is
81/256, attained at (9/16,1/8). The fixture also checks the negative
of this product in each hidden weight block.

### A strip in the plane of the two factors

The [rational screen](GradientSubtreeQuadratic.lean) uses the shared
affine forms for an input or activation a and the residual e. Choose
a slope r and bound two quantities on the current clipped geometry.

* X encloses a.
* D encloses d = e − ra. Evaluate the **difference of the affine
  parts** at each listed point, then add the residual remainder
  minus r times the remainder of a.

For fixed a the product a(ra + d) is affine in d. Its two extreme
values over D occur at the ends of D, in either order. Along each
edge the [one-variable solver](GradientProduct.lean) checks both
endpoints of X and the clamped stationary point. A singleton D
needs just one solve. This takes a linear scan of the listed points
and at most two quadratic solves per distinct product, without
enumerating point pairs.

The implementation picks the secant between points minimizing and
maximizing the affine part of a, using zero slope for zero span.
All listed points contribute to D, including those off the secant.
The slope only affects tightness. The proofs cover every rational r.

* `strip_exact` proves both endpoints are attained on the relaxed
  strip. The strip can include factor pairs that no network input
  realizes. Its extrema therefore supply no new witnesses.
* `productBound_sound` covers shared forms with unresolved terms.
  The first two weight blocks multiply this product by the interval
  of gated coefficients. The output weights use it directly. Biases
  keep their affine bounds.
* `quadratic_sound` and `quadratic_inside` prove enclosure and
  containment in the affine screen at the same node. The screen
  intersects both bounds, retaining the affine result on an empty
  intersection. A feasible strict input belongs to both bounds.
* [`quadratic_eq`](GradientSubtree.lean) proves identical optional
  binary64 tables on ordered boxes. The strict input domain,
  treatment of one-sided limits and final rounding are unchanged.

### Search work and cost

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --quadratic --profile
python3 experiments/activation_boundaries/check.py
```

The mode is opt-in. It uses the same input and profile fields as
`--affine`. It skips products for retired coordinates and affine
bounds already covered by witnesses. Repeated products with the
same input or first activation are cached on demand at each screen.

On 90 requests, each mode matched the independent reference on
1,258 optimal endpoint pairs and seven expected unknowns. Both
used 16 direct sweeps.

| Work on divided boxes | Affine | Quadratic |
| --- | ---: | ---: |
| Strict regions visited out of 265 | 231 | 229 |
| Two-sided splits expanded | 186 | 185 |
| Subtrees skipped | 10 | 11 |
| Coordinates arriving at leaves | 3,388 | 3,367 |
| Exact region searches | 2,058 | 2,008 |

In `quadratic_skip`, the last rectangle has x > 5/8 and y < 1.
Earlier regions already witness the ranges of x(x−1) and
(x−5/8)(x−1) there. Certifying both lets the traversal skip the
cut at y = 1/4 and both its children. It visits four of six regions
and runs 31 exact searches instead of 48. In `folded_product` both
modes visit all four regions, but exact searches
drop from 28 to 20.

| Fixture | Affine ms | Quadratic ms |
| --- | ---: | ---: |
| folded_product | 17.7 | 16.7 |
| quadratic_skip | 109.1 | 77.8 |
| shared_delta | 55.1 | 58.7 |
| oblique | 12.1 | 14.5 |
| symmetric | 307.0 | 310.8 |

Across 48 seeded networks, 11 needed fewer exact region searches
and 37 tied. The count fell from 1,427 to 1,402. On these small
cases the arithmetic generally cost more than it saved. The sums
of per-case medians were 2.02 seconds for affine and 2.24 seconds
for quadratic. A separate three-run comparison gave 2.48 and
2.72 seconds. The quadratic mode was faster on two seeded cases
in the five-run comparison and six in the three-run comparison.

The table uses paired arm64 Lean interpreter measurements with
one warm-up per mode, alternating order and medians of five runs.
They include parsing and formatting, exclude startup and ran
alongside project checks. All output words matched. These timings
are illustrative and vary with load.

## Adaptive selection of subtree bounds

The opt-in `--adaptive-pruning` mode decides separately for each live
weight coordinate whether to try a quadratic bound. It shares the
affine forward pass with the quadratic mode. A node only builds the
extra coefficient tables on the first request for a refined product.

### The decision

Let A be the affine enclosure and B the interval between the current
extremum witnesses. If A is inside B, retire the coordinate immediately.
Otherwise the coordinate stays live unless a tighter enclosure certifies
retirement. Only weights with varying affine bounds and a varying
residual are eligible for the extra work.

1. Skip refinement when the overlap of A and B has zero width or
   they are disjoint.
2. If A contains zero, try refinement when the overlap covers at
   least a quarter of A. This includes equality for x(1−x) on [0,1],
   where the affine product gives [0,1] and [0,1/4] suffices.
3. If A excludes zero, try any positive overlap. On [9,11], x(20−x)
   ranges over [99,100] inside [81,121]. Here even 1/40 coverage
   can justify a successful check.

These thresholds control cost. They may miss opportunities to prune.
Declining a trial keeps the coordinate live. Only containment in B
can retire it. Before the first feasible region supplies witnesses,
all coordinates remain live.

### What Lean proves

* [`trial_sound` and `trial_sandwich`](GradientSubtreeQuadratic.lean)
  prove enclosure for either choice and nest the chosen bound between
  the full quadratic and affine bounds.
* [`screen_between`](GradientSubtree.lean) proves that, given the same
  node, witnesses and incoming coordinates, the jobs left by full
  quadratic screening are a subset of those left by adaptive screening,
  which are a subset of those left by affine screening.
* [`adaptive_eq`](GradientSubtree.lean) gives identical optional
  binary64 results on ordered boxes. The traversal still covers strict
  inputs and their limiting extrema, with the previous unknown cases.
  The local containment results give no guarantee about total work or
  runtime.

### Running and measuring the policy

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --adaptive-pruning --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

The existing `--adaptive` flag selects activation-region subdivision
and keeps its original behavior. On divided boxes `--adaptive-pruning`
appends three counters to the five fields used by `--quadratic`.
These count eligible coordinate checks, attempted refinements and
additional retirements due to successful refinements, in that order.
A product shared across coordinates can contribute several checks.
One retirement before a split can avoid several exact region searches.

On the 90-request suite all three policies matched the independent
reference for 1,258 optimal endpoint pairs and seven expected unknowns.
Adaptive pruning attempted 269 of 986 eligible checks and retired 39
additional coordinates. It matched full quadratic pruning on all five
aggregate work counts, including 229 visited regions and 2,008 exact
searches. On `folded_product` all seven attempts succeeded. On
`quadratic_skip` seven of ten succeeded, including the retirements
needed to skip both children of the last cut.

| Fixture | Affine ms | Quadratic ms | Adaptive pruning ms |
| --- | ---: | ---: | ---: |
| folded_product | 16.4 | 16.5 | 14.4 |
| quadratic_skip | 98.7 | 72.9 | 68.8 |
| oblique | 11.1 | 13.5 | 11.2 |
| shared_delta | 48.7 | 53.8 | 50.5 |
| symmetric | 280.2 | 282.0 | 280.5 |

Across the 48 seeded networks the adaptive policy attempted 247 of
904 eligible checks and kept all 25 additional retirements. Both
quadratic policies required 1,402 exact searches, compared with
1,427 for affine screening. The sums of per-case median times were
1.87 seconds for affine, 2.22 for quadratic and 1.94 for adaptive
pruning. Adaptive pruning was faster than quadratic on 45 networks
and faster than affine on nine.

These arm64 Lean interpreter measurements used a single process,
rotating the order of the three modes, with one warm-up and three
timed runs per mode and request. Times include parsing and formatting
and exclude startup. All output words matched. Timing depends on
system load and the distribution of activation regions.

The [comparison script](experiments/activation_boundaries/compare_pruning.py)
also tests 96 additional two-dimensional networks on [−1,1] × [−1/2,2],
with hidden widths two or three and half-integer parameters. All three
policies matched the independent reference on 1,896 endpoint pairs.
Adaptive pruning attempted 2,021 of 4,957 eligible checks and retired
184 additional coordinates. The two quadratic policies each required
4,960 exact searches, compared with 5,139 for affine screening. Their
first five profile fields agreed on each network in both seeded sets.

Using the same timing procedure on the additional networks, the sums
of per-case medians were 10.19 seconds for affine, 12.46 for quadratic
and 10.79 for adaptive pruning. Adaptive pruning was faster than full
quadratic on 95 of 96 and faster than affine on two. Saving quadratic
checks helped compared with running all of them. The smaller number
of exact searches usually did not pay for the extra screening compared
with affine alone.

## Certified branch ordering

Consider the output weight derivative max(0, |x|−1) on [−2,3] in
`one_escape`. Visiting x < 0 first witnesses [0,1]. The positive
side can still improve the upper bound, so both halves are explored.
Visiting x > 0 first witnesses [0,2]. Those endpoints cover the
entire negative half, including the limit at x = −1. The search
can now skip the cut at −1 before constructing either child. It
visits two strict regions instead of four.

### The guarantee

A [`Priority`](GradientSubtree.lean) chooses the first side of a
two-sided split that survived pruning. It can inspect the cutting
plane, clipped points, remaining coordinates and current search
state. The traversal stores that choice once, visits the chosen
child, then visits its complement using the updated witnesses.
Both children inherit the parent's live coordinates. A coordinate
retired inside one child may still need solving in its sibling.

The proof of `search_spec` routes each strict input to the child
matching its sign. If that child ran first, the proof uses the
second child's preservation of earlier enclosures. If the child ran
second, its own coverage suffices. An empty child cannot contain a
strict input. The existing proof for a pruned parent uses only
certified bounds and witnesses. No accuracy assumption about the
priority enters any of these arguments.

For any two policies, on the same ordered input box and in each
subtree pruning mode, Lean proves the following results.

* `priority_endpoints_eq` gives identical rational endpoint lists
  per coordinate, including the empty list for an empty strict domain.
* `priority_eq` gives identical optional binary64 tables, including
  overflow and the encoding of zero. The strict-domain derivative and
  optimality guarantees in `binary64_subtree` apply to either order.

Changing the sibling order alone leaves the neuron order fixed.
Stable boxes still use the direct sweep. The proof concerns the
result of the search and gives no speed guarantee.

### Choosing a policy

The default still visits the inactive side first. Two optional flags
work with `--subtree`, `--selective`, `--affine`, `--quadratic` and
`--adaptive-pruning`. Place the flag after the mode and before
`--profile`. With either flag, divided-box profiles append the number
of expanded splits that visited the active side first. Earlier profile
formats stay unchanged when the flag is absent.

* `--active-first` prefers the active side at every split. This can
  expose nonzero gradient blocks early.
* `--active-seed` prefers the active side until the first complete
  feasible region supplies a table. It then reverts to inactive-first
  at subsequent splits. An infeasible path cannot trigger the switch.

```sh
lake build GradientSubtree
lake env lean --run experiments/activation_boundaries/Main.lean -- --adaptive-pruning --active-first --profile
lake env lean --run experiments/activation_boundaries/Main.lean -- --adaptive-pruning --active-seed --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

### Work and timing

On the 90-request suite, all three orders with adaptive pruning matched
the independent reference on 1,258 optimal endpoint pairs and seven
expected unknowns. Each performed 16 direct sweeps.

| Work on divided boxes | Inactive first | Active first | Active seed |
| --- | ---: | ---: | ---: |
| Strict regions visited out of 265 | 229 | 237 | 237 |
| Expanded splits | 185 | 190 | 190 |
| Active side first | 0 | 190 | 128 |
| Subtrees skipped | 11 | 10 | 10 |
| Coordinates arriving at leaves | 3,367 | 2,953 | 2,981 |
| Exact region searches | 2,008 | 1,643 | 1,618 |

Fewer exact searches can accompany more visited regions. On the
ten-threshold `symmetric` case all three visit 11 regions and skip
one subtree. Exact searches fall from 100 to 90 with active-first
and to 54 with active seeding. In `quadratic_skip` reversing the
order delays the witnesses needed to prune the last cut. The default
visits four regions and runs 31 searches. Both alternatives visit
six regions and run 41 and 37 searches respectively.

The [comparison script](experiments/activation_boundaries/compare_pruning.py)
holds adaptive pruning fixed while changing the order on both seeded
families. The original 48 networks matched all 720 reference pairs
and the additional 96 matched all 1,896.

| Metric | Inactive first | Active first | Active seed |
| --- | ---: | ---: | ---: |
| Exact searches on 48 networks | 1,402 | 1,104 | 1,121 |
| Exact searches on 96 networks | 4,960 | 3,952 | 4,019 |
| Time on 48 networks (s) | 1.96 | 1.68 | 1.70 |
| Time on 96 networks (s) | 13.12 | 11.40 | 11.61 |
| Time on quadratic_skip (ms) | 68.7 | 98.4 | 88.3 |
| Time on symmetric (ms) | 281.2 | 271.5 | 182.2 |

Across the 144 networks, active-first reduced exact searches on 109,
tied on 18 and increased them on 17. It ran faster on 111. Active
seeding ran faster on 110. Times use the arm64 Lean interpreter,
one warm-up per order and the median of three timed runs in rotating
order in a single process. Family times sum the individual medians.
They include parsing and formatting and exclude startup. Other checks
were running concurrently, so the timings are illustrative.

A separate paired run compared the cheaper affine screen using the
same method. Across 144 networks the sums of per-case medians were
11.95 s for affine with inactive-first, 10.41 s for affine with
active-first and 10.94 s for adaptive pruning with active-first.
Affine with active-first beat its inactive-first counterpart on 114
networks and adaptive pruning with active-first on 121. Absolute times
vary between runs, so compare configurations within the same run.

## Certified boundary selection

Consider the first-layer thresholds −2, 0, 2 and 3 on [−4, 4].
In the [regression example](tests/GradientSubtree.lean) the sole neuron
in the second hidden layer has constant activation 1, its readout weight is zero
and the error is 1. All five strict regions have identical gradients.
With inactive children first, descending order cuts at 3, 2, 0 and
−2 before reaching the first leaf. Cutting at zero first and then
at −2 produces witnesses early enough to prune the whole positive
half. With active children first, the short path above 3 already
gives descending order a good first leaf.

| First side | Leaves with descending order | Leaves with balanced selection |
| --- | ---: | ---: |
| Inactive | 5 | 2 |
| Active | 1 | 3 |

### What Lean certifies

A [`Selector`](GradientSubtree.lean) returns an index into the
remaining planes of the current layer. Each child can choose again
using its own clipped points, live coordinates and the latest witnesses.
The search removes exactly one index at each step. It restores the
chosen sign at that index when assembling the mask. The first mask
must be complete before the second layer's affine planes are known.

Clipping in a different order can change the list of points and hence
the segments tested for extrema. `insert_region` proves that restoring
the sign recovers the same strict region. The search carries the actual
clipping history through the proof. [`candidate_limit`](GradientBoundary.lean)
uses equality of strict regions to show that each retained extremum
is a limit of true gradient values. Coverage still follows by routing
each strict input through its own signs or applying a certified pruning
bound. No sign is assigned to a zero preactivation.

On ordered boxes, `selector_endpoints_eq` proves that any two selectors
give identical rational endpoints for each coordinate, even on an empty
strict domain or before an overflow. `selector_eq` proves equality of
the optional binary64 tables. These statements apply in all five pruning
modes and with any sibling priority. Stable boxes retain the direct sweep.

### Balanced selection

The optional `--balanced` rule scores each remaining preactivation
using its exact rational extent [L, U] over the current clipped points.

* An identically zero plane scores 3. It has no strict child.
* Any other one-sided plane scores 2. It fixes a sign without splitting.
* A crossing scores `min(−L, U) / max(−L, U)`. Equal margins score 1.
  This measures balance in preactivation units, independently of the
  scale of the plane. It gives no guarantee about child volumes or cost.

`balanced_max` proves that the selected score is maximal. Ties favor
the highest remaining index. The default continues to take that index
without scoring. Use the flag after any sibling preference and before
`--profile`. For divided boxes it appends the number of expanded
two-sided splits that chose a different index from the default at
that node. Forced signs and pruned splits do not contribute.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --balanced --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

### Work with affine pruning and active children first

The 90-request suite matched all 1,258 reference pairs and seven
expected unknowns with balanced selection. It changed 23 of the 188
expanded splits. The two seeded families below include the 48 seeded
networks from that suite and 96 additional networks. Both selectors
matched all 2,616 pairs from the independent edge oracle.

| Work on 144 networks | Descending | Balanced |
| --- | ---: | ---: |
| Visited regions | 771 | 768 |
| Expanded splits | 664 | 659 |
| Pruned subtrees | 13 | 15 |
| Coordinates arriving at leaves | 9,396 | 9,494 |
| Exact searches on 48 networks | 1,126 | 1,104 |
| Exact searches on 96 networks | 4,158 | 4,094 |
| Total exact searches | 5,284 | 5,198 |

Balanced selection changed 122 of its 659 expanded splits. It reduced
exact searches on 21 networks, tied on 110 and increased them on 13.
Fewer leaves can still mean more coordinates arriving at those leaves
because each path can retire a different set of coordinates.

Scoring the remaining planes also takes time. In a paired arm64 Lean
interpreter run the sum of per-network median times was 13.13 s with
descending order and 13.30 s with balanced selection. Balanced was
faster on 48 of the 144 networks. Each configuration ran once to warm
up and three times for measurement, alternating which ran first. Times
include parsing and formatting and exclude startup. Other checks ran
concurrently, so the small aggregate difference is illustrative.
There is no clear overall speedup to justify changing the default.

## Witness-aware boundary selection

The first complete strict region gives the search a table of rational
gradient ranges. As later regions extend those ranges, the table can
change which boundary is worth trying next. The optional
`--witness-aware` rule asks how many live coordinates would be forced
to zero on a neuron's inactive side **and** already have zero between
their witnessed endpoints. This costs a few interval comparisons per
unit and requires no trial clipping or evaluation of either child.

### An example where the witnesses change the next cut

Take the box [−3, 3], a first activation x + 4, and second preactivations
−x − 1, x + 1/2 and x. Set all readout weights to zero and the residual
to 1. Only the three output weight derivatives vary. They equal the
three second-layer activations.

1. With active children first, the default first cut at zero gives a
   leaf on x > 0. Its closed derivative ranges are [0, 0], [1/2, 7/2]
   and [0, 3].
2. The remaining cuts are at −1 and −1/2. The first row's output
   derivative already has zero in its range. The second row's range
   still excludes zero. The witness-aware rule therefore chooses −1.
3. Visiting x < −1 supplies the missing zero for the second row and
   the upper endpoint 2 for the first. The ordinary affine screen
   can now skip the split at −1/2 and both children.

This [regression](tests/GradientSubtree.lean) visits two regions
instead of four. Both orders run 14 exact coordinate searches. With
`--active-seed` the same second cut visits the other side first and
all four regions are needed by this traversal.

### What Lean certifies

The [selector](GradientSubtree.lean) receives the original neuron
identity of every remaining plane. This keeps duplicate planes with
different parameter rows distinct. For a custom Lean `Selector`, the
new argument follows the remaining size parameter and precedes the
planes. The search removes the same index from both functions.

| Inactive unit | Gradient coordinates forced to zero |
| --- | --- |
| First layer, row j | First weight row j, first bias j, second weight column j |
| Second layer, row l | Second weight row l, second bias l, output weight l |

* `inactive_zero` proves these identities for the fixed-pattern gradient
  products. `gated_nodup` ensures each row's list counts a coordinate
  at most once.
* `mem_witnessedZeros` characterizes the counted coordinates exactly
  within this list. For any completion with that unit inactive, the
  coordinate must be live and the current table must contain its value.
  Containment includes equality at either endpoint. Zero can lie between
  two witnessed values even if no earlier leaf attained zero.
* `witnessAware_max` proves that once a table exists the chosen unit
  maximizes that count. Before the first table and on ties the search
  uses descending order.

The count uses the incoming live mask. It can favor a one-sided plane
and gives no guarantee that an inactive child is feasible. Only the
existing certified screens can discard work. The selector agreement
theorems still preserve every rational endpoint and the optional
binary64 table, including overflow and empty strict domains.

Choose either `--witness-aware` or `--balanced` after the optional
sibling order. Both use the same final profile field for expanded
splits that changed the descending choice. The default stays descending.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --witness-aware --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

### Comparison with descending and balanced selection

The [comparison](experiments/activation_boundaries/compare_pruning.py)
holds affine pruning and active-first traversal fixed. It adds 48
one-dimensional networks with three to five neurons per hidden layer
to the previous 144 two-dimensional networks. Wider layers give the
selector more choices after the first witnesses arrive.

| Work | Descending | Balanced | Witness-aware |
| --- | ---: | ---: | ---: |
| Regions visited | 1,074 | 1,071 | 1,066 |
| Expanded splits | 933 | 926 | 929 |
| Subtrees pruned | 20 | 22 | 24 |
| Coordinates reaching leaves | 15,520 | 15,692 | 15,437 |
| Exact searches on the original 144 | 5,284 | 5,198 | 5,284 |
| Exact searches on the wider 48 | 3,706 | 3,771 | 3,686 |
| Total exact searches | 8,990 | 8,969 | 8,970 |

Against descending order the witness-aware rule tied on exact searches
on all 144 original networks, despite visiting four fewer regions.
On the wider family it improved two networks and regressed on one.
For example, network 23 (zero-based) dropped from 99 searches to 82,
while network 37 went from 60 to 61. The score certifies a local
property of a possible inactive branch. It cannot predict which
additional witnesses will be found in the other child.

All three selectors matched the independent oracle on 4,149 optimal
pairs and one expected unknown. Wider network 13 has a first-layer
preactivation that is identically zero, leaving the strict domain empty.
The separate 90-request suite matched 1,258 optimal pairs and seven
expected unknowns with witness-aware selection.

In a paired arm64 Lean interpreter run across the 192 networks, the
sums of per-case median times were 21.61 s for descending order and
21.57 s for witness-aware selection. Witness-aware selection was
faster on 85 networks. Each configuration ran once to warm up and
three times for measurement, alternating which ran first. Times include
parsing and formatting and exclude startup. Other checks ran concurrently.
The small difference gives no clear evidence of a general speedup.

## Early retirement of inactive gradient coordinates

Once a child has been clipped to the inactive side, every strict
completion on that side gives zero for the coordinates in the
[corresponding block](#witness-aware-boundary-selection). The search
can stop working on any such coordinate whose current rational range
contains zero. The optional `--retire-inactive` flag applies this test
in either hidden layer, including at a one-sided step.

A forced zero can itself be a missing extremum. Consider the
[regression](tests/GradientSubtree.lean) on [−1, 1] with first
activation x + 2, second preactivation x, readout weight 1 and
residual 1 + max(0, x). Visiting x > 0 first gives the following
closed ranges.

| Coordinate | Active side | Action for x < 0 | Final range |
| --- | --- | --- | --- |
| Second weight | [2, 6] | Keep live | [0, 6] |
| Second bias | [1, 2] | Keep live | [0, 2] |
| Readout weight | [0, 2] | Retire | [0, 2] |

The first two coordinates still need evidence from the inactive side.
The third already includes zero at its lower endpoint. Early retirement
never inserts zero into the table. A partial region can still fail to have
any strict completion, for example if a later preactivation is pinned
at zero.

### Proof and execution

* [`inactiveMask_iff`](GradientSubtree.lean) identifies the surviving
  jobs as the incoming live coordinates minus precisely the covered
  zeros from `witnessedZeros`. An ancestor's retired jobs stay retired.
* `inactiveMask_sound` proves the incumbent covers every newly dropped
  job on the inactive side. The traversal tracks the original neuron
  identity and its sign through arbitrary choices of the next cut.
* The child uses the latest table, including any new witnesses found
  by its sibling. Each sibling starts with the parent's mask. With no
  table yet, the search keeps all jobs for its first feasible leaf.
* When no live coordinates remain, the child returns immediately.
  Otherwise the smaller mask reaches the next selector, screen or leaf.
  Shared forward and backward computations can still be needed for the
  remaining coordinates.
* `retirement_endpoints_eq` and `retirement_eq` prove agreement with
  retirement disabled, before and after rounding, for any pruning mode,
  selector and sibling order on an ordered box. Empty strict domains
  and overflow are included. Stable boxes still take the direct path.

### Running the comparison

Append `--retire-inactive` after any sibling and boundary choices and
before `--profile`. Omitting it preserves the earlier behavior and
profile format.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --subtree --active-first --retire-inactive --profile
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --witness-aware --retire-inactive --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

For divided boxes the last two fields count coordinates retired at
inactive children and children finished by that test. These are
separate from quadratic retirements and whole splits skipped before
clipping. One retirement can save work at multiple leaves, or none
if the branch would have been pruned later. In `--subtree` mode the
flag also adds the usual counts of jobs reaching leaves and exact
searches immediately after the three basic counters.

### Results on 192 networks

The [seeded comparison](experiments/activation_boundaries/compare_pruning.py)
used descending neuron order and active children first in all four
configurations. All matched the independent oracle on 4,149 optimal
endpoint pairs and one empty strict domain.

| Work on divided boxes | Whole subtree | Whole + early | Affine | Affine + early |
| --- | ---: | ---: | ---: | ---: |
| Regions visited | 1,078 | 1,078 | 1,074 | 1,057 |
| Coordinates retired on entry | 0 | 7,234 | 0 | 5,031 |
| Children finished on entry | 0 | 0 | 0 | 19 |
| Coordinates reaching leaves | 25,036 | 14,519 | 15,520 | 12,398 |
| Exact coordinate searches | 25,036 | 14,519 | 8,990 | 8,990 |

Whole-subtree pruning normally solves every coordinate at each visited
leaf. Early retirement saved 10,517 exact searches (42.0%), reducing
the count on 184 networks and tying on eight. The affine screen already
rejects covered zero products at the leaf. Early retirement sent 20.1%
fewer coordinates to that screen, with the same exact search count on
every network. The 19 children finished early saved 17 leaf visits.
A nonempty partial child need not lead to a feasible complete pattern.

In paired runs of the arm64 Lean interpreter, the sums of per-network
median times fell from 46.24 s to 28.95 s with whole-subtree pruning
(37.4% less time, faster on 188 networks). With affine pruning the sums
were 23.18 s and 23.20 s respectively, with no clear speedup. Each
pair used one warm-up and three timed iterations per configuration,
alternating which ran first. Times include parsing and formatting and
exclude startup. Other checks ran concurrently. Compare times within
each pair. The benefit depends on the pruning mode, so early retirement
remains opt-in.

## Certified zero gradients at feasible leaves

Once a complete activation pattern has a strict realization, a zero
gradient on that region is evidence we can use. With `--zero-leaves`,
the first feasible leaf initializes each such coordinate directly to
[0, 0]. Later leaves take the hull of [0, 0] and the existing range.
In the [example above](#early-retirement-of-inactive-gradient-coordinates),
the inactive leaf supplies the missing lower endpoints for both the
second weight and the second bias. Early retirement alone must keep
both coordinates live until feasibility is known.

### Which zeros qualify

Each gradient coordinate on the leaf is a product of two affine forms
with a common positive scale. After screening, `zeroProduct` checks
whether either factor has zero constant term and zero coefficients in
every input direction. The test uses exact integers. It catches inactive
units in either layer and algebraic cancellations such as an identically
zero residual. A form that vanishes only on a lower-dimensional box
can still require a search. Even zero products at every vertex would
be insufficient in general. For example, x(1 − x) on [0, 1] reaches
1/4 in the interior.

* [`inactive_zeroProduct`](GradientSubtree.lean) proves the test detects
  all the coordinates forced to zero by an inactive unit.
* [`extrema_zero`](GradientClip.lean) and `solve_zero` show that the
  ordinary exact search on a nonempty leaf would return [0, 0].
  `recordLeaf_best` proves equality of the entire updated table.
* `zero_endpoints_eq` and `zero_leaves_eq` prove agreement before and
  after binary64 rounding on ordered boxes, for every pruning mode,
  priority, selector and setting of early retirement. The stable-box
  path is unchanged. Empty strict domains and overflow still return
  unknown. No derivative is assigned at a ReLU kink.

### Measuring the work

Append `--zero-leaves` after the other subtree options and before
`--profile`. For divided boxes the last two counters count direct zero
evaluations and the subset used to initialize the first table. The
search count excludes direct evaluations. With either optional zero
optimization, `--subtree` reports incoming jobs and searches after its
three basic counters.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --zero-leaves --profile
lake env lean --run experiments/activation_boundaries/Main.lean -- --subtree --active-first --retire-inactive --zero-leaves --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

The [192 seeded networks](experiments/activation_boundaries/compare_pruning.py)
used descending neuron order and active children first. All configurations
matched the independent oracle on 4,149 endpoint pairs and one empty
strict domain. Each direct evaluation replaced one exact coordinate
search with the same leaf visits and splits for these schedules.

| Pruning | Searches without direct zeros | First-leaf zeros | Later zeros | Searches with direct zeros | Reduction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Whole subtree | 25,036 | 1,605 | 13,323 | 10,108 | 59.6% |
| Whole subtree + early retirement | 14,519 | 1,605 | 2,806 | 10,108 | 30.4% |
| Affine | 8,990 | 1,605 | 543 | 6,842 | 23.9% |
| Affine + early retirement | 8,990 | 1,605 | 543 | 6,842 | 23.9% |

Early retirement can still reduce the number of jobs sent to a leaf.
For example, it cut the whole-subtree total from 25,036 to 14,519.
With direct evaluation enabled the removed jobs would all have been
handled as zeros on this corpus.

### Timing the shortcut

Both paths now share the residual and both layers' backpropagated
affine forms across jobs at a leaf. Without this sharing, testing the
factors and then searching the remaining products repeated much of
the network evaluation. The timings below isolate the effect of
`--zero-leaves` with sharing in place on both sides.

| Pruning | Off | On | Less time | Faster networks out of 192 |
| --- | ---: | ---: | ---: | ---: |
| Whole subtree | 8.36 s | 7.00 s | 16.4% | 176 |
| Whole subtree + early retirement | 10.02 s | 9.67 s | 3.5% | 120 |
| Affine | 10.85 s | 10.57 s | 2.6% | 120 |

Each entry sums per-network medians from the arm64 Lean interpreter.
Each configuration ran once to warm up and three more times for timing,
alternating which ran first. The measurements include parsing and
formatting and exclude startup. Other checks ran concurrently, so
compare only within each row. The smaller changes may be sensitive
to system load. Checking every remaining job also costs time, so
direct evaluation remains opt-in.

## Shared bias extrema at feasible leaves

For a complete activation pattern, let e be prediction minus target
and let g and h be the first and second layers' exact masks. All bias
gradients are constant multiples of the same affine residual.

| Bias | Multiplier of e |
| --- | --- |
| Output | 1 |
| Second layer, row l | hₗ vₗ |
| First layer, row j | gⱼ ∑ₗ Uₗⱼ hₗ vₗ |

If the leaf's residual ranges over [L, H], the range for multiplier c
is [min(cL, cH), max(cL, cH)]. Taking both endpoints handles negative
weights and exact cancellation. For example, one [fixture](tests/GradientSubtree.lean)
has e = 1 − 4x on [−1, 1]. A single scan gives [−3, 5]. Multipliers
−4, 2 and −1 give [−20, 12], [−6, 10] and [−5, 3] respectively.

The range must come from this leaf. Consider e = 1 + |x| on [−2, 1].
Visiting x < 0 first establishes [1, 3] for the output bias. On x > 0
the output bias is already covered, but the first-layer unit for
max(0, x) has just become active. Its bias gradient ranges over [1, 2]
on the closure of this leaf. Together with zero on the other side,
the tight result is [0, 2]. Scaling the global incumbent would widen
it to [0, 3].

### Proof and execution

* [`biasScale_spec`](GradientSubtree.lean) proves the identities
  in integer units. With S = 2¹⁰⁷⁴, the affine residual has scale S⁴.
  The multipliers include the remaining powers of S needed to match
  the ordinary search's S⁷ gradient scale.
* [`extent_witness`](GradientSubtreeBounds.lean) supplies both residual
  endpoints at listed vertices. `solve_scaled` proves agreement with
  exact product search. Every segment value stays in the scaled interval,
  and the constant segments at the two witnesses attain both endpoints.
* After screening and optional direct zeros, `recordLeaf` counts the
  remaining biases. When that count is positive it computes the residual
  extent once and shares it across all those jobs. Remaining weight
  products keep their ordinary search, including interior extrema.
* `recordLeaf_best` proves equality of the updated table. `reuse_endpoints_eq`
  and `reuse_eq` prove equality of rational extrema and binary64 results
  on ordered boxes for any priority, selector, pruning mode and setting
  of the two zero optimizations. Empty strict domains and overflow
  retain the same unknown result. Stable boxes keep their direct path.

### Running the comparison

Use `--reuse-biases` after other subtree flags and before `--profile`.
For divided boxes the last two fields count bias coordinates evaluated
by scaling and residual scans. The search count excludes these biases.
The number of scans can be smaller than the number of feasible leaves
when all biases on a leaf have already been handled.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --subtree --active-first --reuse-biases --profile
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --retire-inactive --zero-leaves --reuse-biases --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

### Results on 192 networks

The [seeded comparison](experiments/activation_boundaries/compare_pruning.py)
used active children first and descending neuron order. Every configuration
matched the independent oracle on 4,149 optimal endpoint pairs and one
empty strict domain. The comparison checks that each scaled bias replaces
one ordinary search and that the traversal counters stay the same for
each fixed schedule.

| Pruning | Searches off | Searches on | Scaled biases | Residual scans | Fewer searches |
| --- | ---: | ---: | ---: | ---: | ---: |
| Whole subtree | 25,036 | 17,727 | 7,309 | 1,078 | 29.2% |
| Affine | 8,990 | 6,074 | 2,916 | 639 | 32.4% |
| Whole subtree + direct zeros | 10,108 | 6,231 | 3,877 | 1,058 | 38.4% |
| Affine + direct zeros | 6,842 | 4,589 | 2,253 | 565 | 32.9% |

Enabling early retirement as well gave the same counts in the last
two rows. With affine pruning and both zero optimizations, 187 networks
needed fewer searches and five tied. Counting each residual scan as
one additional pass gives 5,154 passes in place of 6,842. The costs
of these passes differ, and this count excludes screening and scaling.

In paired runs of the arm64 Lean interpreter, whole-subtree time fell
from 15.48 s to 13.88 s (10.3%). With both zero optimizations it fell
from 13.63 s to 12.63 s (7.4%). With affine pruning and both zero
optimizations, times were 14.11 s and 14.16 s. Each time sums the
per-network median of three timed runs after one warm-up, alternating
which configuration ran first. Parsing and formatting are included,
startup is excluded, and other checks ran concurrently. Compare only
within a pair.

Repeating the affine pair under lighter load gave 8.33 s and 8.06 s
(3.3% less time). The search savings were reproducible but the timing
benefit with affine pruning was small and sensitive to load. Reuse
remains opt-in.

## Shared quadratic extrema for weights

On one feasible leaf, let e be the residual, g and h the fixed masks
and a the first-layer activations. Each weight gradient in a hidden
matrix is a signed row coefficient times a product shared by its column.

| Coordinate | Row coefficient | Shared product |
| --- | --- | --- |
| First weight Wⱼᵢ | gⱼ ∑ₗ Uₗⱼ hₗ vₗ | e xᵢ |
| Second weight Uₗⱼ | hₗ vₗ | e aⱼ |

[`first_product` and `second_product`](GradientSubtree.lean) prove
these identities with the integer scales used by the evaluator. For
the first matrix, the residual and input product has scale S⁵ and the
coefficient has scale S². For the second, the product has scale S⁶
and the coefficient has scale S. Both give the required S⁷.

`solve_product` proves that multiplying the two exact endpoints by
the signed coefficient and sorting them gives the same interval as
a separate search. Every segment value is covered and every extremum
has a witness on a segment. This keeps interior stationary points,
including when a negative coefficient exchanges minimum and maximum.
The [XOR example](XOR_NETWORKS.md) exhibits both directions at the
same input.

The evaluator counts jobs after pruning and optional direct zeros.
Only columns with at least two remaining jobs get a shared search.
It materializes the results once per leaf. A singleton still takes its
ordinary search, an empty column does no product search, and each
readout weight keeps its own product. Sharing is by column, with no
attempt to identify equivalent products in different columns or leaves.

`weight_endpoints_eq` and `weight_reuse_eq` prove that exact endpoints
and binary64 words are unchanged on ordered boxes, including unknown
results, for every pruning mode, selector, sibling order and combination
of early retirement, direct zeros and bias reuse. Stable boxes retain
the direct sweep.

### Running the comparison

Append `--reuse-weights` after the other subtree flags and before
`--profile`. The two extra fields for divided boxes count scaled weights
and shared column searches. The reported total search count already
includes those column searches.

```sh
lake env lean --run experiments/activation_boundaries/Main.lean -- --subtree --active-first --reuse-weights --profile
lake env lean --run experiments/activation_boundaries/Main.lean -- --affine --active-first --retire-inactive --zero-leaves --reuse-biases --reuse-weights --profile
python3 experiments/activation_boundaries/check.py
python3 experiments/activation_boundaries/compare_pruning.py
```

### Results on 192 networks

All [seeded configurations](experiments/activation_boundaries/compare_pruning.py)
matched the independent oracle on 4,149 optimal endpoint pairs and one
empty strict domain. With active children first and descending neuron
order, enabling reuse preserved the traversal counters in each pair.

| Pruning and other options | Searches off | Searches on | Scaled weights | Shared searches | Reduction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Whole subtree | 25,036 | 15,389 | 14,638 | 4,991 | 38.5% |
| Affine | 8,990 | 6,462 | 4,107 | 1,579 | 28.1% |
| Whole + bias reuse | 17,727 | 8,080 | 14,638 | 4,991 | 54.4% |
| Affine + bias reuse | 6,074 | 3,546 | 4,107 | 1,579 | 41.6% |
| Whole + both zero optimizations + bias reuse | 6,231 | 4,337 | 3,326 | 1,432 | 30.4% |
| Affine + both zero optimizations + bias reuse | 4,589 | 3,118 | 2,569 | 1,098 | 32.1% |

For the last row, 157 networks needed fewer searches and 35 tied. The
1,098 searches replace 2,569 independent ones, saving 1,471. Direct
zeros already remove many inexpensive products, so the remaining
searches can be more expensive on average.

In paired arm64 Lean interpreter runs, whole-subtree times fell from
9.66 s to 8.58 s (11.2%). With both zero optimizations and bias reuse
they fell from 7.96 s to 7.66 s (3.8%) for whole-subtree pruning and
from 8.72 s to 8.45 s (3.1%) for affine pruning. Times sum per-network
medians after one warm-up and three timed runs per configuration,
alternating order. Parsing and formatting are included, startup is
excluded, and other checks ran concurrently. Compare only within a
pair. The smaller changes may be sensitive to load. Weight reuse
remains opt-in.
