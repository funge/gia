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
`StrictNearest` at every step. The local Lean witnesses do prove it.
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
