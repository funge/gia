# When rounding changes the behavior of stored XOR training

Let `p_n` be the seven binary64 parameters after n simultaneous updates
starting from the rounded Figure 3 values. Evaluate the **exact** sum of
the four half-squared errors at those words. Write `L_n` for this loss,
`S_n = n L_n` for the real score and `P = S_19558`. Step zero is the
initial model. An unchanged update from n means that a word at n+1
equals its value at n.

## Results

The external interval check gives the following inclusive bounds. Only
the reversal is located to an individual update. The other rows give
windows for the first occurrence of the indicated event.

| Event | Earliest n | Latest n |
|---|---:|---:|
| First rise after the old peak, from n to n+1 | 32,654,634,628 | 32,654,634,628 |
| First unchanged parameter, both hidden weights w | 146,485,686,895,489 | 146,485,687,042,739 |
| First unchanged hidden bias b | 155,617,311,376,499 | 155,617,311,967,779 |
| First n after 19,558 with Sₙ > P | 199,525,817,822,239 | 199,525,817,949,919 |
| First unchanged output bias c | 237,279,532,747,019 | 237,279,533,146,398 |
| First unchanged direct weights d | 419,917,916,565,839 | 419,917,917,529,518 |
| First fixed state, all seven words unchanged | 484,879,742,938,159 | 484,879,744,195,107 |
| First n with Sₖ > P for every k ≥ n | 541,138,020,907,580 | 541,138,021,781,244 |

The readout weight v changes on every update starting strictly before
the lower bound for the first fixed state. The loss at the fixed point
is between
3.2044050040 × 10⁻¹⁴ and 3.2044050093 × 10⁻¹⁴. This puts the score at
the first fixed state between 15.53751074 and 15.53751082.

The first increase is tiny. At the reversal the direct weights each move
8,605 spacings in magnitude, down from 8,606 on the previous step.
The other five displacements in spacings are unchanged. The loss still
falls, but by too little to offset the increase of the multiplier from
n to n+1. The [90-digit check](../../tests/test_xor_rounding.py) finds
the raw direct update moving from about 8,605.500000218 to 8,605.499999954
spacings. Repeating the old displacement would have dropped the score
by about 1.38 × 10⁻¹⁴. The actual score increases by about 3.43 × 10⁻¹⁶.
Much later, a hidden weight can miss an update altogether.
One missed update need not mean that the weight has stopped for good.

The first crossing of P is temporary. By the time training stops moving,
the score is below P again. From the first fixed state onward, the exact
loss is a positive constant, so the score grows linearly. The last row
gives the first index from which the score stays strictly above P forever.

## What was checked

* [The existing Lean proof](../../XorStoredPeak.lean) gives
  `17.340253848763 < P < 17.340253848766` and the unique winner through
  100,000 updates.
* [XorBlockReplay.lean](../../XorBlockReplay.lean) continues the stored
  parameters to 100,002 and checks [three later windows](#lean-constant-displacement-blocks)
  from supplied starting words.
* [XorShortRuns.lean](../../XorShortRuns.lean) extends the continuous
  proof to 100,128 and checks [runs with changing displacements](#lean-replay-with-changing-displacements)
  from supplied words at one, ten and thirty million updates.
* [XorQuadraticRuns.lean](../../XorQuadraticRuns.lean) uses
  [second-order gradient bounds](#second-order-gradient-bounds) to reach
  step 101,024 from initialization and to check 128 updates from the
  supplied state at one million.
* [XorRounding.lean](../../XorRounding.lean) checks both updates on the
  three supplied word vectors around the reversal, including all seven
  rounded gradients and subtractions. It proves both score comparisons
  and both strict decreases in ordinary loss. Lean also verifies a fixed
  point at the upper corner of the coarser terminal box. The actual orbit
  can finish elsewhere in the box. The general switching and finite-rank
  lemmas below are proved in Lean.
* [XorTerminal.lean](../../XorTerminal.lean) proves permanent stationarity
  for the entire fine terminal box, conditional only on entry for the
  historical run. See [the proof after entry](#lean-proof-after-entry).
* [rounding.cpp](rounding.cpp) checks the link from the printed values to
  these three vectors, absence of earlier reversals after 19,558, and the
  long-range enclosures including entry into the box. These conclusions
  rely on **external interval arithmetic**. The C++ program, its
  interval bounds and the long orbit
  have not been verified by the Lean kernel. The independent Decimal
  tests check individual points only.

The protocol rounds the exact batch gradient once to binary64, halves it
exactly and rounds each subtraction to nearest with ties to even. The
external argument allows a gradient halfway case and does not prove
`StrictNearest` at every step. The two local witnesses in `XorRounding`
prove strict gradient rounding. The block checker allows gradient ties.
A training program rounding intermediate sigmoid values, accumulating
rounded gradients, or reporting a rounded score can behave differently.

## Reproduce

From the repository root, with a C++20 compiler, MPFR and GMP installed,
run the following. On Apple Silicon with Homebrew, add
`-I/opt/homebrew/include -L/opt/homebrew/lib` to the compiler command.

```sh
lake build XorTerminal
lake env lean tests/XorRounding.lean
lake env lean tests/XorTerminal.lean
clang++ -std=c++20 -O3 -Wall -ffp-contract=off experiments/sigmoid_xor/rounding.cpp \
  -o /tmp/xor-rounding -lmpfr -lgmp
/tmp/xor-rounding > /tmp/xor-rounding.log
cat /tmp/xor-rounding.log
python3 -B tests/test_xor_rounding.py /tmp/xor-rounding.log
```

On the Apple Silicon run, the default check took about six minutes.
It used 79,841,661 blocks from 100,000 to eight trillion and 26,371,787
blocks for the remaining trajectory up to the terminal box.

The optional `--coarse` argument allows more widening per block. Both
settings check each proposed block. The Python command compares the printed
word vectors with the Lean inputs, compares the seed at 100,000 and
checks all 32 corners of the final rectangle at 90 decimal digits.
For the default run it also matches the ten printed endpoints, after
restoring the parameter signs, against the raw words in Lean.
For routine tests it can also run without the long log.

## Lean constant-displacement blocks

A proposal gives a length and five positive integer increments in raw
word order (d, w, b, v, c). Both direct weights use d and both hidden
weights use w. [The checker](../../XorBlocks.lean) derives the path
`word(j) = word(0) + j * increment` from the supplied starting words.
For negative parameters increasing the raw word increases the magnitude.
`Block.replay` proves equality for every index through the endpoint.
`Block.trace` gives the same result for any sequence with nearest-even
witnesses at each update. `verify_sound` chains blocks and individually
checked updates, checking both the total length and final words.

| Start | End | Lean result | Source of starting words |
|---:|---:|---|---|
| 100,000 | 100,002 | Two updates linked to the initial model | Lean prefix |
| 383,935 | 383,936 | Output bias crosses 16 in a single update | External replay |
| 32,654,624,628 | 32,654,644,628 | Two blocks of 10,000 and the local score reversal | External replay |
| 7,999,000,000,000 | 8,000,000,000,000 | One block of a billion updates | External replay |

[The rounding proof](../../XorBlockRound.lean) checks each parameter
stays in a single normal binade with fixed sign and spacing u. Its
decoded value then changes by a signed stride s. For a block of length
m, enclose the exact summed gradient g for all 0 ≤ j < m. Check
nearest-even rounding at both ends of this enclosure. Monotonicity
bounds the rounded gradient even when its value changes. The test

    −u < 2s + RN(g) < u

puts the result of subtracting half the rounded gradient strictly
within half a spacing of the proposed next word. A subtraction tie or
a change of binade needs a separate check. The single-update fallback
accepts subtraction ties when the existing checker proves the even choice.

[The gradient proof](../../XorBlockSlope.lean) keeps the same index j
through the batch. It encloses each intermediate as c + j r, where
c is its starting value and the secant coefficient r can vary with j.
Products use the exact identity
`xy = cₓcᵧ + j (cₓrᵧ + y rₓ)`. Sigmoid uses the mean value theorem
and an interval bound on its derivative. A [Lean regression](../../tests/XorBlocks.lean)
shows why this matters. Independent parameter intervals reject both
10,000-step blocks. Tracking j certifies both, with the direct increment
changing from 8,606 to 8,605 at their join.

To regenerate the proposals, compile the C++ program as above and run

```sh
lake build XorBlockReplay
lake env lean tests/XorBlocks.lean
/tmp/xor-rounding --blocks > /tmp/xor-blocks.log
python3 -B experiments/sigmoid_xor/emit_blocks.py < /tmp/xor-blocks.log > /tmp/XorExport.lean
lake env lean /tmp/XorExport.lean
python3 -B tests/test_xor_blocks.py
```

The exporter stops at eight trillion and prints only the four windows.
It splits proposals at window boundaries. On Apple Silicon this run used
45,850,004 single updates and 33,991,658 longer blocks after 100,000.
These counts depend on the proposal strategy. The Python script merges
adjacent equal increments within each window. Lean checks the proposals
again from the named starting words using kernel reduction. Neither
program is trusted for these checks. Proving entry into the later
windows and excluding earlier score reversals remain open in Lean.

## Lean replay with changing displacements

At step 30 million, the first two updates each increase the magnitude
of a direct weight by 18,733,615 binary64 spacings. The third increases
it by 18,733,614. Over 512 steps the vector of increments changes 489
times in the independent Decimal replay. Lean checks this path in six
32-step and five 64-step windows.

[The checker](../../XorShort.lean) takes a length and five pairs of
positive bounds on raw word increments. Each parameter stays in one
normal binade. If increments are in [l, h], the total after j steps
is in [jl, jh]. For j > 0 divide by j to get an average in [l, h].
This gives the same form c + j r as [the constant-increment
proof](#lean-constant-displacement-blocks), now with an interval for r.
All parameters share j. The batch evaluation produces an affine upper
and lower bound for each gradient across the window.

[XorShortRound](../../XorShortRound.lean) encloses the gradient in
a single binade and widens both bounds by one gradient spacing to
cover nearest-even rounding. Use the sign convention that a positive
increment increases the parameter magnitude. If u is the parameter
spacing and [L, H] bounds the signed update direction before halving,
the checker chooses k from the lower bound and verifies

    (2k − 1)u < L ≤ H < (2k + 1)u.

It also checks l ≤ k ≤ h. These are integer operations on the
144-bit fractional grid. The strict tests put every possible rounded
gradient in the same subtraction cell. There is no assumption that
the trajectory follows the proposed bounds. The checks first define
a path by summing these k values. The bounds then hold for that path,
and the gradient proof shows that the training rule follows it.
`Window.replay` covers every intermediate word vector.

[Proposal generation](../../XorShortReplay.lean) samples the stored
updates, tries constant displacements when possible, then tries the
varying bounds. It bisects inconclusive windows and uses individual
checks below four steps. Sampling still costs work per step. The
savings come from sharing the expensive gradient proof across steps.
Lean checks the generated data by kernel reduction. It threads every
output into the next check and verifies the total length and final
words. Long sequences of individual checks use groups of 16 with
shared endpoints to limit the cost of a single reduction.

Only the sample beginning at 100,000 is linked to initialization.
The three later results require their starting words. None certifies
score monotonicity in the gaps or entry into the terminal box.

Each timing below is one fresh Lean process on Apple Silicon, in CPU
seconds, including imports and proposal generation. Imports alone took
2.16 seconds. Other project checks ran concurrently. Both methods prove
the same endpoints with `decide +kernel`. The baseline uses individual
checks in groups of 16. The adaptive method uses the same grouping in
the two earlier samples and attempts the full run in the two later ones.

| Start | Updates | Varying windows | Individual checks left | Individual only (s) | Adaptive (s) |
|---:|---:|---:|---:|---:|---:|
| 100,000 | 128 | 0 | 128 | 19.66 | 20.27 |
| 1,000,000 | 128 | 1 | 124 | 19.94 | 20.30 |
| 10,000,000 | 128 | 12 | 0 | 23.42 | 10.68 |
| 30,000,000 | 512 | 11 | 0 | 92.61 | 12.13 |

The extra planning cost outweighed the savings in the first two
samples. The later checks were about 2.2 and 7.6 times faster. These
measurements cover only these samples. They give no overall speedup
estimate for the eight-trillion-step replay.

```sh
lake build XorShortRuns
lake env lean tests/XorShort.lean
python3 -B tests/test_xor_blocks.py
python3 -B experiments/sigmoid_xor/benchmark_short.py
```

## Second-order gradient bounds

The first three updates after step 100,000 need individual checks with
the current proposal settings. A single quadratic window then covers
the next twelve. A [Lean regression](../../tests/XorQuadratic.lean)
checks that the first-order method rejects those twelve updates and
the second-order method accepts them. Changing an intermediate word
by one spacing while keeping the endpoint fixed fails the check.

For a window of length n, use the signed index j = i − ⌊n/2⌋ for
input i. A [proposal](../../XorQuadraticReplay.lean) supplies the
stored words and a quadratic for each of the five independent
parameters. It estimates the linear and quadratic coefficients from
the endpoints and center, then bounds the residual over the inputs.
The resulting form is

    x = c + j (d + j e).

The interval for c absorbs the residual, including small changes caused
by rounding. Lean checks the residual at every proposed input using
exact integer operations on the 144-bit fractional grid. The proof
does not require a smooth path through the rounded parameters.

[XorCurvature](../../XorCurvature.lean) propagates all three coefficient
intervals. For two forms x and y, the quadratic coefficient of the
product encloses

    cₓ eᵧ + cᵧ eₓ + (dₓ + j eₓ)(dᵧ + j eᵧ).

This includes the cubic and quartic terms. For sigmoid, Lean proves
Taylor's formula with a second derivative evaluated between c and x.
Writing y = σ(z), that derivative is y(1 − y)(1 − 2y). The proof
encloses it over the whole argument range. Both orders share the
[four-example batch gradient proof](../../XorFormBatch.lean).

At each signed index the checker evaluates the gradient enclosure,
widens by one gradient spacing for nearest-even rounding and checks
the strict subtraction cell of the proposed next word. Each parameter
must increase in magnitude within one normal binade, and each gradient
range must fit in its own checked binade. `XorQuadratic.replay` proves
the endpoint and every intermediate word vector. The [planner](../../XorQuadraticPlan.lean)
tries shorter lengths after a failed proposal and falls back to the
existing single-update proof. Only the kernel checks establish a link.

Eight groups of 128 updates link the 100,000-step checkpoint to
101,024. Trying lengths 16, 14, 12, 10, 8 and 6 gave 102 quadratic
windows covering 972 updates plus 52 individual checks. The other
benchmark samples require their starting words. The score comparisons
and terminal-box entry claims have the same scope as before.

### Cost of second-order replay

The paired timings are CPU seconds on Apple Silicon for two trials.
Each case starts a fresh Lean process, generates proposals and proves
the same endpoint using `decide +kernel`. Imports alone took 1.66 and
2.16 seconds. Other builds ran concurrently, including the full test
suite in the second trial. Compare the two methods within each trial.

| Starting step | Updates | Individual checks, first → second order | First order (s) | Second order (s) |
|---:|---:|---:|---:|---:|
| 100,000 | 128 | 128 → 4 | 17.14 / 23.71 | 12.68 / 18.46 |
| 1,000,000 | 128 | 124 → 0 | 17.16 / 24.13 | 5.64 / 8.57 |
| 10,000,000 | 128 | 0 → 0 | 6.72 / 9.73 | 5.53 / 8.90 |
| 30,000,000 | 512 | 0 → 0 | 8.72 / 12.19 | 15.54 / 19.65 |

The first-order baseline uses the same proposal strategy as the
previous section. Second-order replay uses groups of 128 and tries
lengths 128, 64, 32, 16 and 8 for the three later samples. At one
million it certifies all 128 updates in one window and runs 2.8–3.0
times faster. At 30 million, checking the supplied path and quadratic
residuals costs more than the first-order method, even though four
quadratic windows suffice. These results favor keeping both methods.

```sh
lake build XorQuadraticRuns
lake env lean tests/XorQuadratic.lean
python3 -B tests/test_xor_blocks.py
python3 -B experiments/sigmoid_xor/benchmark_quadratic.py
```

## Arithmetic assumptions

The program requires IEEE binary64 with gradual underflow, round to
nearest, correctly rounded basic operations, no excess precision,
reassociation or contraction, and MPFR's directed operations. It widens
each arithmetic endpoint by one neighboring word. None of the results
uses a system libm approximation to the sigmoid.

For the exponential, write x as k/256 + t with 0 ≤ t < 1/256. The
subtraction is exact by Sterbenz's lemma (or k is zero). MPFR bounds
exp(k/256) using the downward 128-bit result and its successor.
The degree-five Taylor polynomial for exp(t) has remainder below
6 × 10⁻¹⁸. Each Horner stage has absolute local error at most
3 × 2⁻⁵³, including the coefficient, product and sum, since all
intermediates are below 2 in magnitude. Earlier errors are attenuated by
t at each stage. The geometric sum plus the remainder is below 4 × 2⁻⁵³,
covered by two spacings at the final value in [1,2). At a computed value
of 1 the lower bound is automatic. The table product is rounded outward.

## Following the stored updates

The five positive magnitudes in [XorOrbit](../../XorOrbit.lean) represent
the seven parameters as `(-d,-d,-w,-w,b,-v,c)`. Equal coordinates receive
identical gradients and rounding. In order `(v,c,d,b,w)`, let D be the
exact increment in the magnitude coordinates before rounding. For
multiplicities `r = (1,1,2,1,2)` the loss derivative is `∂ᵢ L = -2 rᵢ Dᵢ`.
In the normal range checked here, scaling by 1/2 and sign reversal
commute with rounding. The magnitude update is `RN(p + RN(D))`.

### Exact stored words through eight trillion updates

Point evaluation first tries binary64 interval endpoints for D.
The rounded D stays between the representable endpoints. When both
endpoint additions give the same word, monotonicity decides the update.
Otherwise a 160-bit MPFR enclosure must give the same nearest word at
both ends for each increment. The difference m between successive stored
parameters is exact by Sterbenz's lemma.

After the initial replay, propose T successive displacements equal to m.
For T > 1 the checker requires that each coordinate stay in one binade
with spacing u. Then all intermediate points `p + j m` and the total
displacements are exactly representable integer multiples of u. Interval
differentiation along m and the mean value theorem enclose D at every
start in this block by

```
D(p) + [0,T-1] (D′(box) m).
```

Each component must be strictly between `mᵢ - uᵢ/2` and `mᵢ + uᵢ/2`.
The outward binary64 endpoints ensure that rounding D cannot reach a
midpoint. Failed proposals are shortened, down to one checked update if
necessary. The step estimate affects only the amount of work.

For a step from k, the mean value theorem also gives

```
S_(k+1) - S_k = L(p_k) - (k+1) Σᵢ 2 rᵢ Dᵢ(ξ) mᵢ
```

for a point ξ on that step. Evaluating this expression over the entire
block avoids cancellation between nearly equal scores. The checker
requires a negative upper bound until it isolates one positive step.
It checks the prefix through 100,000 directly. From there through
eight trillion every block also has score below 17.34.

### Keeping uncertain increments correlated with the state

For the remaining orbit, enclose the current magnitudes between binary64
vectors lo and hi. For each proposed block of T steps, verify a rectangle
large enough for T moves of a proposed maximum size per coordinate.
Check the maximum on that rectangle so induction keeps every step inside.
Each coordinate stays in one binade. In units of its spacing uᵢ, the
raw increment lies between 0 and 64 even after padding it by 2⁻⁴⁵ for
rounding D (64 × 2⁻⁵³ suffices). The final addition can then move by
either an integer qᵢ or qᵢ+1, allowing either decision at a midpoint.
Reject wider possibilities. All integer displacements fit exactly.

Remove the guaranteed motion. In spacing units write

```
yᵢ(j) = (pᵢ(j) - loᵢ) / uᵢ - qᵢ j,     0 ≤ yᵢ(0) ≤ wᵢ = (hiᵢ - loᵢ) / uᵢ.
```

Each y stays put or gains one. Start with bounds `y(j) ∈ a + b j`
from the initial widths and these two possibilities. For an ambiguous
coordinate use the interval Jacobian `Jᵢₖ = (uₖ/uᵢ) ∂ₖ Dᵢ` over the
rectangle. The mean value theorem from lo bounds the signed distance
to the switching threshold by the following expression, retaining the
dependence on yᵢ itself.

```
Dᵢ(lo)/uᵢ + rounding error - qᵢ - 1/2
  + Σₖ Jᵢₖ qₖ j + Σₖ≠ᵢ Jᵢₖ (aₖ + bₖ j) + Jᵢᵢ yᵢ(j)
```

Check `Jᵢᵢ < 0`. Divide the part before the last term by `-Jᵢᵢ` to
get interval coefficients A + B j. An extra unit requires
`yᵢ(j) ≤ A.hi + B.hi j`. Missing the unit requires
`yᵢ(j) ≥ A.lo + B.lo j`. Put `l = min(1,B.lo)`, `h = max(0,B.hi)`.
The Lean lemma `switching` proves the two inner bounds below. Intersect
with the trivial range and round inward to integers.

```
max(0, min(T, A.lo + l (T-1))) ≤ yᵢ(T) ≤ min(wᵢ + T, max(wᵢ, A.hi + 1 + h (T-1)))
```

For all j including zero we can therefore use the affine lower and upper
bounds `min(0,A.lo-l) + l j` and `max(wᵢ,A.hi+1-h) + h j`. Replacing
one valid bound at a time helps other coordinates. Every pass is sound
independently of convergence. When qᵢ is zero, an upper endpoint for
yᵢ(T) below T proves that at least one update was missed.

### First crossing and permanent stationarity

D is positive on every accepted rectangle, so L decreases in each
magnitude. The score at any index in a block starting at n is bounded
above by `(n+T) L(lo)`. At the endpoint it is bounded below by
`(n+T) L(new_hi)`. Use the first block whose upper bound can reach P
and the first endpoint whose lower bound exceeds P. This avoids assuming
that the scaled score is monotone.

At least one coordinate is guaranteed to move at every step before
the terminal box. The checker expands its upper corner until all moves
are zero or one spacing and each upper face forces zero motion in its
own coordinate. This box is invariant. The two hidden coordinates stay
fixed throughout. The sum of the three remaining integer displacements
from the lower corner is bounded by the sum of those widths. Each
changing update increases this rank. The Lean lemma `settle` gives the
deadline for a deterministic orbit under these conditions.

The two opposite corners bound the final loss F. The checker verifies
that even the deadline is strictly below P/F. On the fixed tail the
first strict crossing is exactly `floor(P/F) + 1`.

## Lean proof after entry

The entry condition `XorTerminal.InBox` requires the seven words to have
the form `(d,d,w,w,b,v,c)` with the signs already encoded. The constants
`D,W,B,V,C` in [XorTerminal.lean](../../XorTerminal.lean) specify inclusive
raw-word endpoints. In each interval the sign and exponent are fixed.
An increase of one in the word increases the **magnitude** by one
spacing, including for negative parameters.

| Parameter | Spacing | Width in spacings | Maximum advances |
|---|---:|---:|---:|
| Direct weights d, moving together | 2⁻⁴⁸ | 471,010 | 471,010 |
| Hidden weights w, moving together | 2⁻⁴⁹ | 72,045 | 0 |
| Hidden bias b | 2⁻⁵⁰ | 496,856 | 0 |
| Readout v | 2⁻⁴⁷ | 430,920 | 430,920 |
| Output bias c | 2⁻⁴⁷ | 355,018 | 355,018 |

[The rounding lemmas](../../XorTerminalRound.lean) construct a mathematical
nearest finite word and prove the tie rule using adjacent binary64 keys.
Nearest-even words agree in value, and agree in bits for nonzero values.
The rule describes the real-valued objective and exact half of the
rounded gradient used here. It makes no claim about overflow behavior
of a native program.

For a spacing u, the proof compares the exact gradient magnitude with
two representable bounds. The whole-box check uses 2u, so the rounded
gradient followed by exact halving gives at most one spacing of motion.
The stricter check uses the predecessor of u. This keeps the half-step
strictly below u/2 even after gradient rounding. A rounded gradient of magnitude u
would put the subtraction exactly at a midpoint, where freezing would
depend on parity. The Lean fixture checks both possibilities at adjacent
direct-weight words.

Lean uses `XorFast.batch` to check the gradient signs and magnitudes
over the whole box and the three moving upper faces. The hidden coordinates meet the strict bound everywhere. The
other three meet it on their respective faces. The proof of `seven_step`
uses the exact gradient symmetry to justify counting each shared pair
once. No assumption about equality of the *new* words is needed.

The sum of raw displacements of d, v and c from their lower endpoints
increases on every changing step. It cannot exceed
471,010 + 430,920 + 355,018 = **1,256,948**. One unchanged state then
implies permanent stationarity. The [Lean fixture](../../tests/XorTerminal.lean)
checks that the lower corner moves in all three magnitudes and the upper
corner is already fixed.

* `stationary` applies to any initial state in the box.
* `trace_stationary` allows independently chosen nearest-even witnesses
  at each update. `of_trace` accepts the existing `Binary64Step.ValidEven`
  arithmetic contract.
* `historical` uses the rounded initial parameters and assumes only
  membership at step 484,879,742,938,159. This gives an upper deadline
  of 484,879,744,195,107. The path to entry and the lower bound on the
  first fixed state still rely on the external replay.
