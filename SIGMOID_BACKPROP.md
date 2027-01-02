# Certified sigmoid backpropagation on the 1986 XOR network

[Rumelhart, Hinton and Williams, *Learning Internal Representations by
Error Propagation* (1986), Figure 3, p. 331](https://stanford.edu/~jlmcc/papers/PDP/Volume%201/Chap8_PDP86.pdf#page=14)
shows a trained network with one hidden sigmoid and two connections that
go directly from the inputs to the output sigmoid. With s = x₁ + x₂,
the seven printed parameters give

    a = σ(2.2 − 6.4 s)
    y = σ(6.3 − 4.2 s − 9.4 a)
    σ(z) = exp(z) / (1 + exp(z))

[SigmoidXor.lean](SigmoidXor.lean) treats each printed decimal as an exact
rational. The two hidden weights and the two direct weights agree in
pairs, but each weight can vary independently in the derivative. The
claim concerns this published snapshot. The original training run and
any unpublished digits are outside the specification. The chapter's
[Figure 2 threshold circuit](XOR_NETWORKS.md) has a separate specification.

## What Lean proves

For each Boolean input, fix the target to its XOR label and take the loss
to be (y − target)²/2. The following numbers are rounded for display.

| Input | Target | Prediction | Hidden bias derivative | Output bias derivative |
| --- | ---: | ---: | ---: | ---: |
| 00 | 0 | 0.103183214 | −0.0080598622 | +0.0095482072 |
| 01 | 1 | 0.876654555 | +0.0018248932 | −0.0133375091 |
| 10 | 1 | 0.876654555 | +0.0018248932 | −0.0133375091 |
| 11 | 0 | 0.109074060 | −0.0000024824 | +0.0105994800 |

* **Exact inputs.** `SigmoidXor.tightest` proves the tightest finite
  binary64 interval for each prediction and each of the seven loss
  derivatives, covering all 32 cases. The certificate contains the
  endpoint words. `eval%` generates candidate numerals during elaboration.
  A separate `decide +kernel` proof checks each pair against the rational
  enclosure, including the cases where the exact derivative is zero.
* **Perturbed inputs.** In `SigmoidXor.certified` each input can move
  independently by up to 1/32, even beyond [0,1]. For every real point
  in each closed box, the prediction is below 1/4 for equal bits and
  above 3/4 for unequal bits. Both bias derivatives keep the strict
  signs in the table. The theorem also encloses the entire derivative.
  The box bounds may overestimate the range because the direct and
  hidden paths share inputs. The radius is a sufficient choice.

## From the derivative to binary64

[SigmoidBackprop.hasFDerivAt_loss](SigmoidBackprop.lean) proves the joint
Fréchet derivative in all parameters, with the input and target fixed.
It covers any finite input and hidden widths, including zero. Write d
for the direct weights, W and b for the hidden parameters, v for the
readout weights and c for the output bias.

    aⱼ = σ(Wⱼ · x + bⱼ)
    y  = σ(d · x + v · a + c)
    δ  = (y − target) y (1 − y)
    hⱼ = δ vⱼ aⱼ (1 − aⱼ)

| Parameter | Coefficient in the total derivative |
| --- | --- |
| dᵢ | δ xᵢ |
| Wⱼᵢ | hⱼ xᵢ |
| bⱼ | hⱼ |
| vⱼ | δ aⱼ |
| c | δ |

[SigmoidBounds](SigmoidBounds.lean) bounds exp(z/16) with a rational
Taylor polynomial and the remainder from Mathlib's `Real.exp_bound`
when |z| ≤ 16. It clips negative exponential estimates to zero, takes
the sixteenth power and applies t/(1+t). Beyond ±16 it uses monotonicity
and the range [0,1]. That fallback can stay coarse even as precision
increases. The activation bounds are rounded outward on a dyadic grid.

[SigmoidGradient.run_sound](SigmoidGradient.lean) propagates these bounds
through both passes for rational parameters and target and arbitrary
real inputs in a rational box. It bounds the sigmoid slope using
1/4 − |a − 1/2|², preserving the upper bound 1/4 even across the maximum.
The box certificate uses degree 5 with 24 fractional bits. The Boolean
certificate uses degree 17 with 80 bits.

[SigmoidBinary64.table_sound](SigmoidBinary64.lean) applies the existing
rational rounding checker separately to each result. A successful
coordinate encloses the corresponding exact real value. In strict mode
the endpoints must coincide or moving either endpoint one binary64 step
inward must exclude every value in the rational interval. This proves
pointwise optimality. Inconclusive checks and finite-range failures
return `none` for that coordinate. This path uses exact rational arithmetic
and binary64 endpoint words. It requires no native exponential contract
and makes no claim about intermediate rounding in a hardware training loop.

## The complete XOR batch

The batch uses (00, 0), (01, 1), (10, 1) and (11, 0) once each. The
parameters stay fixed across the four forward and backward passes.
The sum objective is the sum of the four half-squared errors. The mean
divides this sum and its derivative by four.

[SigmoidXorBatch.tightest](SigmoidXorBatch.lean) proves the tightest
binary64 enclosure for **all 16 entries** in the first six rows below,
counting each of the two direct and two hidden weights separately.
The values shown are rounded for readability.

| Quantity | Sum | Mean |
| --- | ---: | ---: |
| Batch loss | 0.026486062016 | 0.006621515504 |
| Each direct weight derivative | −0.002738029081 | −0.000684507270 |
| Each hidden weight derivative | +0.001822410840 | +0.000455602710 |
| Hidden bias derivative | −0.004412558092 | −0.001103139523 |
| Readout weight derivative | +0.008201935348 | +0.002050483837 |
| Output bias derivative | −0.006527331024 | −0.001631832756 |
| Euclidean gradient length | 0.012287572246 | 0.003071893061 |

The length has a separate certificate. `gradient_length` proves
0.012287572 < ‖∇L‖₂ < 0.012287573 for the sum and divides both bounds
by four for the mean. It computes the sum of the seven squared
coefficients, with the two equal pairs counted twice. The theorems
`nonstationary` and `descent` prove that the total derivative is nonzero
and its value in the negative gradient direction is strictly negative.
These conclusions apply to the printed parameters under the stated
loss and targets. A separate proof below checks the finite step
at learning rate 1/2.

### Why accumulate before rounding?

At the output bias, the two positive contributions from equal inputs
partly cancel the two negative contributions from unequal inputs.
Even adding the four individual binary64 endpoint pairs **exactly**
produces an interval eight times as wide as the optimal batch interval.
The [cancellation regression](tests/SigmoidBatch.lean) checks this
identity in the kernel for both direct weights and the output bias.

[SigmoidBatch](SigmoidBatch.lean) supports arbitrary finite batch sizes
and widths. `hasFDerivAt_objective` proves the total derivative for
shared parameters. An empty batch has zero sum and gradient. The mean
requires a nonzero count. `run_sound` encloses the reduced loss and
derivative for every choice of real inputs in the specified boxes.
The evaluator caches each example, adds rational bounds, applies the
reduction factor and only then converts endpoints to binary64.
`table_sound` proves coverage and optional pointwise tightness for each
successful entry. An overflowing loss can coexist with an exactly
representable batch gradient. The concrete Boolean certificates use
degree 19 and 88 fractional bits.

## One certified gradient step

Use the sum L of the four half-squared errors and a learning rate of 1/2.
All seven gradients are evaluated at the same initial parameters.

    θ′ = θ − (1/2) ∇L(θ)

The choice of rate follows the [Figure 3 discussion on p. 331](https://stanford.edu/~jlmcc/papers/PDP/Volume%201/Chap8_PDP86.pdf#page=14).
This is a new full-batch step from the published snapshot. No training
history or momentum state is assumed. A step using the mean gradient
at the same rate would be four times smaller.

[SigmoidXorStep](SigmoidXorStep.lean) proves strict decrease on two
paths. The numbers below are rounded for display. Each row compares
losses at its own initial and updated parameters.

| Parameters and update | Initial loss | Updated loss | Decrease |
| --- | ---: | ---: | ---: |
| Printed rationals, exact step | 0.026486062016063373 | 0.026411364301378191 | 0.00007469771468518197 |
| Binary64 storage and update | 0.026486062016063370 | 0.026411364301378186 | 0.00007469771468518474 |

The decrease is about **0.282%** in each case. The
[individual example proof](tests/SigmoidStep.lean) shows why checking
the whole batch matters. Both updates lower the losses for 00, 01 and
10, but raise the loss for 11.

* **Exact path.** [SigmoidStep.step_sound](SigmoidStep.lean) encloses
  the new parameters for arbitrary finite widths and batches. It rounds
  the interval endpoints outward on a dyadic grid. The mathematical
  update itself remains exact. A second forward pass accepts interval
  weights, biases and inputs. If the resulting loss upper bound lies
  strictly below the old lower bound, `decreases` certifies the step.
  `SigmoidXorStep.exact_decrease` proves this for XOR.
* **Binary64 path.** First round the printed decimals to nearest
  binary64. At those stored parameters, enclose the exact batch gradient
  and round each component to nearest once. Halve that word exactly and
  round the subtraction to nearest. `binary_arithmetic` checks every
  coordinate against this specification. `binary_decrease` compares
  the exact real losses at the two stored models. The proof uses
  rational sigmoid enclosures. A library that rounds intermediate
  activations or sums in floating point can produce other gradients.
* **Rounding evidence.** [Binary64Step](Binary64Step.lean) uses the
  two adjacent finite values to prove strict nearest rounding for the
  entire rational enclosure. The checker rejects midpoint ties, missing
  finite neighbors and inexact halving. All seven traces pass here.
  `exact_tightest` and `binary_tightest` certify the six tightest
  binary64 intervals for the table entries. The decrease uses the
  difference of the high-precision enclosures before binary64 conversion.

## Ten certified training steps

Keep the four training examples, the summed half-squared error and the
learning rate 1/2 fixed. Recompute the whole batch gradient at each new
model before updating the seven parameters simultaneously.

**Lean proves strict loss reduction at every step on both paths.**
The table shows selected losses rounded for display. On each path,
the kernel checks the tightest finite binary64 enclosures of all eleven
losses, all ten individual decreases and the cumulative decrease.

| Completed updates | Exact-real loss | Loss at binary64 parameters |
| ---: | ---: | ---: |
| 0 | 0.026486062016063373 | 0.026486062016063370 |
| 1 | 0.026411364301378191 | 0.026411364301378186 |
| 2 | 0.026339695543453476 | 0.026339695543453468 |
| 5 | 0.026140242766519329 | 0.026140242766519329 |
| 10 | 0.025847772954355497 | 0.025847772954355468 |
| Total decrease | 0.00063828906170787639 | 0.00063828906170790271 |

Both runs reduce the loss by about **2.41%**. On the binary64 path the
prediction for 11 rises from 0.109074060 to 0.113741837, moving away
from its target of zero. The other three predictions move closer to
their targets. The [individual example check](tests/SigmoidStep.lean)
tracks the direction of each loss change across the ten updates.

### How the two proofs work

* [SigmoidIteration](SigmoidIteration.lean) starts at the printed
  rationals. `enclose_sound` propagates parameter boxes through an
  arbitrary number of exact-real updates for any finite widths and
  batch. It stores the interval coordinates in vectors between steps.
  `view_store` proves that this preserves the bounds. The ten-step
  XOR proof uses degree 19 and 88 fractional bits. The mathematical
  weights undergo no intermediate rounding.
* [SigmoidXorTraining](SigmoidXorTraining.lean) starts with the
  certified binary64 words from the single update. Each record contains
  the rounded gradients, exact halves, new parameters, precision and
  loss certificates. The old words come directly from the preceding
  state. Each gradient is evaluated at that stored model and rounded
  once. The proof covers the exact objective at the stored parameters.
  Rounding every intermediate sigmoid and sum would require a separate
  analysis.
* `train_sound` proves that any successful run of the binary64 XOR loop
  has the requested length and satisfies the arithmetic and descent
  conditions at every link. A failed check retries the same old state
  at the next precision. Exhaustion returns `none`. All ten steps here
  pass at degree 17 and 72 fractional bits. The fallback settings are
  (19, 88) and (24, 112). A regression starts at (3, 10) to exercise
  the retry path.
* Both `certified_ten` theorems use candidate numerals and independent
  kernel checks. The ten-step results do not establish convergence or
  guarantee that the same rate or precision will suffice indefinitely.

## One hundred certified training steps

Continue from the same published parameters with the same four examples,
summed half-squared error and learning rate 1/2. The first ten updates
agree with the shorter run. On each path Lean proves **strict descent at
every step** and a total reduction strictly between **13.8745% and
13.8746%**. Each loss, each individual decrease and the cumulative
decrease have the tightest possible finite binary64 enclosures.

| Completed updates | Exact-real loss | Loss at binary64 parameters |
| ---: | ---: | ---: |
| 0 | 0.026486062016063373 | 0.026486062016063370 |
| 10 | 0.025847772954355497 | 0.025847772954355468 |
| 50 | 0.024235886082794884 | 0.024235886082794848 |
| 100 | 0.022811248230694102 | 0.022811248230694085 |

The displayed values are rounded. [XorHundred](XorHundred.lean)
proves that the absolute loss difference is below **5 × 10⁻¹⁷**
at all 101 states. At step 100 the loss at the stored parameters is
strictly lower by between **1 × 10⁻¹⁷ and 3 × 10⁻¹⁷**. These bounds
include the initial conversion of the printed parameters and all
subsequent updates. They make no prediction about which path will
have lower loss at later steps.

### What limited the longer run

[XorHundredReal](XorHundredReal.lean) continues to use degree 19 and
88 fractional bits. It generates candidate parameter boxes and checks
that every box is exactly the result of updating its predecessor,
starting with the original rational parameters. Induction identifies
these boxes with the ones from `SigmoidIteration.enclose`. Checking
ten steps at a time limits the memory used by kernel reduction.

The driver measures the rational widths **before** the final outward
conversion to binary64. The independent 100-digit calculation estimates
the last column by comparing the two parameter vectors.

| Step | Loss width | Widest parameter interval | Largest absolute parameter difference |
| ---: | ---: | ---: | ---: |
| 10 | 5.05 × 10⁻²⁶ | 3.10 × 10⁻²⁵ | 2.78 × 10⁻¹⁵ |
| 50 | 7.27 × 10⁻²⁵ | 8.97 × 10⁻²⁴ | 4.37 × 10⁻¹⁵ |
| 100 | 1.41 × 10⁻²³ | 1.93 × 10⁻²² | 2.93 × 10⁻¹⁵ |

The intervals widen as the arithmetic propagates uncertainty. At step
100 the loss width is still less than a millionth of the observed loss
gap of about 1.76 × 10⁻¹⁷. The existing interval evaluation suffices
without iterative GIA refinement.

[XorHundredBinary](XorHundredBinary.lean) replays ten linked blocks.
The search succeeds at degree 17 and 72 bits for 93 updates. Steps
12, 23, 25, 32, 83, 91 and 94 need the second attempt at (19, 88).
Each step evaluates the exact batch derivative at the stored parameters,
rounds each coordinate once to its unique nearest binary64 value,
halves it exactly, then rounds the subtraction to nearest, ties to even.

At step 77 the readout subtraction lands **exactly at a midpoint**.
More precision cannot make either neighbor uniquely closest.
[Binary64Even](Binary64Even.lean) checks the exact rational subtraction
against both adjacent midpoints, admitting equality only for an even
significand. The [regression](tests/XorHundred.lean) proves that
`0xc0235499ae4386f2` passes and `0xc0235499ae4386f1` fails.
The gradient still requires strict nearest rounding. The checker
identifies signed zeros and requires finite neighbors.

The [Lean regression](tests/XorHundred.lean) also proves that on the
binary64 path the loss on input 11 increases through step 71, then
decreases at every step from 72 through 100. It finishes above its
starting value. The corresponding predictions are about 0.119569682
at the end and 0.109074060 at the start, with target zero.
The independent calculation finds the same pattern on the exact-real
path and checks that the other three errors decline throughout on both
paths. Convergence and the rounding of intermediate operations in a
native sigmoid implementation remain open.

## One thousand certified training steps

Start from the same seven published parameters and keep the four XOR
examples, the summed half-squared loss and learning rate 1/2 fixed.
[Lean proves](XorThousand.lean) that **every one of the 1,000 updates
lowers the loss** on each path. Both reductions lie strictly between
**57.0616% and 57.0617%** of the respective starting losses.

| Completed updates | Exact-real loss | Loss at binary64 parameters |
| ---: | ---: | ---: |
| 0 | 0.026486062016063373 | 0.026486062016063370 |
| 100 | 0.022811248230694102 | 0.022811248230694085 |
| 500 | 0.015854092082608584 | 0.015854092082608589 |
| 1,000 | 0.011372676741130049 | 0.011372676741130065 |

These are rounded display values. The proofs give optimal finite
binary64 enclosures for the 1,001 losses, the 1,000 individual decreases
and the cumulative decrease on each path. They also give an absolute
loss difference below 5 × 10⁻¹⁷ at every state. The ordering reverses
between the two milestones. At step 100 the stored model has the lower
loss. At step 1,000 its loss is higher by between 10⁻¹⁷ and 3 × 10⁻¹⁷.

[Each of the four examples](XorThousandExamples.lean) has lower loss
at step 1,000 than at the start, on both paths. For input 11, the loss
is still above its starting value at step 345 and below it at step 346.
The final predictions for 00, 01, 10 and 11 are about 0.052953346,
0.921376037, 0.921376037 and 0.087050799 respectively.

### How much precision is needed?

The driver can run the same exact-real interval iteration at different
precisions. Each trial starts from the printed rational parameters.
A miss means the old loss, new loss or their difference could not be
certified tight by the word checker. All three trials still established
strict descent by interval comparison at every step.

| Taylor degree | Fractional bits | First miss | Steps with a miss | Final rational loss width |
| ---: | ---: | ---: | ---: | ---: |
| 19 | 88 | 138 | 834 | 1.15 × 10⁻⁶ |
| 28 | 144 | 804 | 102 | 5.67 × 10⁻²¹ |
| 32 | 160 | None | 0 | 1.17 × 10⁻²⁷ |

These measurements separate the uncertainty of propagating boxes
from the actual difference between the two models. Increasing precision
shrinks the former. [The exact-real proof](XorThousandReal.lean)
certifies a final rational loss width below 2 × 10⁻²⁷ at (32, 160),
before conversion to binary64. The lower bound on the final loss
difference is over five billion times that width. The 1,000-step
run needs no iterative GIA refinement. Increasing precision only
after a wide box has been propagated would retain the uncertainty
already in that box.

At step 1,000 the independent 100-digit check measured a largest
absolute parameter difference of 5.19 × 10⁻¹⁵. The widest exact-real
parameter interval was 3.03 × 10⁻²⁶. The largest observed absolute
loss difference was 3.95 × 10⁻¹⁷ at step 16.

### What is checked?

* [SigmoidBounds](SigmoidBounds.lean) evaluates the Taylor numerator
  using a common denominator and rounds the restored fraction by integer
  division. For every degree, precision and input interval, `bounds_eq`
  proves equality with the original rational endpoints.
* [SigmoidXorTrajectory](SigmoidXorTrajectory.lean) checks that each
  proposed box equals the update of the preceding one. Induction
  identifies every checkpoint with uninterrupted interval iteration.
  [XorThousandBinary](XorThousandBinary.lean) joins checked prefixes
  from the rounded starting words. All seven derivatives use the same
  stored model at each step.
* [Each block](XorThousandBlock.lean) checks five updates on both paths.
  The [ten groups of 100](XorThousandBlocks.lean) can build independently
  in Lake. A group includes the link from its preceding state. All 200
  blocks are required. [The comparison](XorThousandAgreement.lean)
  checks the paired length and traverses both lists together.
* The binary64 search used (17, 72) on 806 steps and retried at
  (19, 88) on 194. The two exact subtraction ties occur in the readout
  at step 77 and the output bias at step 380. The [regression](tests/XorThousand.lean)
  checks the second midpoint, the shared prefix and rejection of
  corrupted checkpoints.

The binary64 theorem concerns exact batch gradients rounded once,
exact halving and nearest-even subtraction. The host multiplication
and subtraction tests are separate. Rounding inside a native sigmoid
or a floating-point gradient accumulation would need its own model.
This finite result gives no guarantee of convergence.

### Build cost

On the development Mac, building the exact-real proposals and the ten
proof groups took about 8½ minutes with the binary64 trace and shared
libraries already built. All ten groups ran concurrently. Each Lean
process reported about 4–5 GB resident during replay, including shared
pages. On a memory-constrained machine the groups can be built one
at a time before the full build.

```sh
for end in 100 200 300 400 500 600 700 800 900 1000; do
  lake build "XorThousandTo${end}" || break
done
```

## Ten thousand certified training steps

Starting at the printed Figure 3 weights, [Lean proves](XorTenThousand.lean)
strict descent at **all 10,000 updates** of both models. The reduction
in summed loss lies strictly between **93.5034% and 93.5035%** on each
path. At the end, each of the four examples has improved from its own
starting loss and every prediction is within 0.034 of its target.

| Completed updates | Exact-real loss | Loss at binary64 parameters |
| ---: | ---: | ---: |
| 0 | 0.026486062016063373 | 0.026486062016063370 |
| 1,000 | 0.011372676741130049 | 0.011372676741130065 |
| 5,000 | 0.003315905260404357 | 0.003315905260404351 |
| 10,000 | 0.001720693195766565 | 0.001720693195766562 |

These display values are rounded. For each path, `certified` and
`cumulative` give the tightest finite binary64 intervals for every
loss, every single-step decrease and the total decrease. The two losses
differ by less than 5 × 10⁻¹⁷ at every state. At update 10,000 the
stored model has the **lower** loss by between 2 × 10⁻¹⁸ and 4 × 10⁻¹⁸.
The final exact-real loss interval has width below 10⁻³⁰ before
conversion to binary64. This separates the effect of storing and
updating rounded parameters from the uncertainty of the calculation.
The result concerns this finite run at learning rate 1/2.

The independent computation gives final predictions of 0.020526616,
0.969388897, 0.969388897 and 0.033852107 for 00, 01, 10 and 11 on
both paths to nine decimal places. The largest measured loss gap
was 3.9491 × 10⁻¹⁷ at step 16. The largest final parameter difference
was 4.67 × 10⁻¹⁵, versus a maximum final parameter interval width
of 1.15 × 10⁻²⁸ on the exact-real path.

### Precision and cost survey

The [driver](experiments/sigmoid_xor/Main.lean) restarts the exact-real
path at each precision. A miss means that at least one of the two
losses or their difference failed the adjacent-word test. The driver
stops at the first inconclusive descent comparison. Times below are
elapsed seconds for individual survey processes launched concurrently
on the development Mac, including Lean startup. They measure proposal
and comparison costs for one path. Kernel replay is timed separately.

| Fractional bits | Degree | First tightness miss | Misses | Final loss width | Seconds |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 160 | 12 | 1,017 | Stopped at 2,501 | — | 5.7 |
| 320 | 21 | 8,077 | 1,016 | 3.06 × 10⁻²¹ | 28.3 |
| 328 | 22 | 9,320 | 151 | 1.16 × 10⁻²³ | 29.8 |
| 332 | 22 | 9,687 | 7 | 7.35 × 10⁻²⁵ | 29.7 |
| 334 | 22 | 9,738 | 1 | 1.70 × 10⁻²⁵ | 29.6 |
| 335 | 22 | 9,738 | 1 | 8.55 × 10⁻²⁶ | 29.5 |
| 336 | 22 | None | 0 | 4.56 × 10⁻²⁶ | 29.7 |
| 351 | 22 | None | 0 | 1.51 × 10⁻³⁰ | 29.7 |
| 352 | 22 | None | 0 | 7.05 × 10⁻³¹ | 30.0 |
| 384 | 24 | None | 0 | 1.54 × 10⁻⁴⁰ | 33.1 |

At step 9,738 both losses passed at 335 bits. Subtracting the two
intervals left the much smaller decrease straddling a binary64 value.
One more fractional bit resolved it. The 352-bit interval places the
decrease only about 0.000609 of a binary64 spacing above that value.
This is an observed threshold for
these trials. We used 352 bits to leave margin and certify the 10⁻³⁰
width bound. Ordinary outward rounding sufficed without GIA refinement.

### What the kernel checks

* [Grid arithmetic](XorGridBounds.lean) stores integer endpoints in
  units of 2⁻ᵖ. [The sigmoid proof](XorGridSigmoid.lean) uses the
  existing exponential remainder theorem at argument z/65536, then
  restores scale by four sixteenth powers. The last power is combined
  with the sigmoid division. The grid rounds outwards throughout.
* [Batch evaluation](XorGridBatch.lean) uses one interval for the two
  direct weights and one for the two hidden weights. Each interval must
  cover both coordinates independently. Inputs 01 and 10 share the
  same interval evaluation and both contributions count in the sum.
  The proof relates this calculation to the original seven derivatives.
* The stored path uses 128 fractional bits and degree 12 to enclose
  gradients at the decoded parameters. [Word checks](XorGridWords.lean)
  verify exact grid membership, unique nearest rounding of each exact
  batch derivative, exact halving and nearest-even subtraction. The
  [transition theorem](XorGridStep.lean) covers all seven coordinates.
  The independent check found subtraction ties at updates 77, 380,
  1,450 and 2,836, with two coordinates tied at the last one.
* [Checkpoint generation](XorGridBlocks.lean) proposes states every
  ten steps. [Twenty groups](XorGridReplay.lean) check 50 blocks each
  with `decide +kernel`. Each block checks all ten updates and compares
  both resulting states to the next checkpoint. The induction starts
  from the original model and the rounded initial words. No checkpoint
  is accepted on the strength of the generator alone.

The proof covers a single rounding of each batch derivative. A native
sigmoid or accumulation with internal binary64 rounding would need
separate guarantees. The host arithmetic tests exercise only the
multiplication by 1/2 and the subtraction.

### Replay cost

With shared dependencies built, generating checkpoints took about
46 seconds. Building the twenty groups and joining them in
`lake build XorGridReplay` took 16 minutes 32 seconds elapsed and
about 2.95 hours of aggregate CPU time on an 18-core Apple Silicon Mac.
Lake ran 18 groups concurrently followed by the last two. With the
replay and supporting lemmas built, `lake build XorTenThousand` took
another 3.5 seconds.
During parallel replay each worker reported about 3.4 GB resident
including shared pages. To limit concurrent memory use, build the
groups sequentially before building the theorem.

```sh
for end in $(seq 500 500 10000); do
  lake build "XorRunTo${end}" || break
done
lake build XorTenThousand
```

## One hundred thousand certified training steps

[The theorem](XorHundredThousand.lean) starts from the same Figure 3
decimals and the same four training examples. Both models use simultaneous
updates at learning rate 1/2 on the summed half-squared loss. On each path,
**all 100,000 steps strictly decrease the loss**. The total reduction lies
between **99.3553% and 99.3554%** of that path's initial loss.

| Completed updates | Exact-real loss | Loss at binary64 parameters |
| ---: | ---: | ---: |
| 0 | 0.026486062016063373 | 0.026486062016063370 |
| 10,000 | 0.001720693195766565 | 0.001720693195766562 |
| 50,000 | 0.000344402956071683 | 0.000344402956071696 |
| 100,000 | 0.000170752524005560 | 0.000170752524005569 |

The table rounds for display. Lean proves that the reported binary64
intervals for every loss and every decrease, including the cumulative
decrease, are the tightest possible. The loss gap stays below 5 × 10⁻¹⁷
in absolute value at all 100,001 states. After 100,000 updates the
stored model's loss exceeds the exact-real loss by between 9 × 10⁻¹⁸
and 10⁻¹⁷. The sign has changed again since step 10,000.

On both paths the final loss on each example is below its own starting
loss. Each output is within **0.011** of the target. The numerical
predictions for 00, 01, 10 and 11 are approximately 0.006462583,
0.990354072, 0.990354072 and 0.010660779 on both paths.

### Precision limits

With the previous 352-bit grid and degree 22, the first tightness miss
occurred at step 12,214. The descent comparison became inconclusive at
23,794. These are limits of that interval calculation. The higher
precision proof establishes descent at both steps.

The following [Lean survey](experiments/sigmoid_xor/Main.lean) restarts
from the printed decimals for each trial using the new sigmoid bounds
at degree 23. All three runs established descent by interval comparison
at every step. A miss counts any step where a loss or the decrease
failed the adjacent-word test. The width is measured before reducing
the loss to the reporting grid.

| Fractional bits | First miss | Misses | Final loss width | CPU seconds |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 55,857 | 36,168 | 1.10 × 10⁻¹³ | 181 |
| 544 | 82,872 | 9,099 | 2.53 × 10⁻²³ | 192 |
| 576 | None | 0 | 6.66 × 10⁻³³ | 201 |

CPU times include startup for one exact-real survey process. The runs
took roughly five minutes each while sharing the machine with the proof.
The 576-bit choice gives a **proved final width below 10⁻³²**. It leaves
a margin without requiring a minimal-precision claim or GIA refinement.
Only loss reporting uses the coarser 144-bit grid. The next exact-real
parameter box always comes from the full 576-bit calculation. The stored
path starts each step at the decoded parameters and uses 144 fractional
bits with degree 5.

### Accelerating kernel replay

* [The grid](XorLongGrid.lean) evaluates the exponential of the absolute
  argument divided by 2³². Eight sixteenth powers restore the scale.
  [The proof](XorLongSigmoid.lean) uses the previous Taylor remainder
  bound and the identity σ(−x) = 1 − σ(x), reversing rounding direction
  for the complement. This lets natural-number arithmetic handle the
  large powers. [The batch argument](XorGridBatch.lean) now applies to
  either sigmoid enclosure.
* [The decoder proof](XorLongBatch.lean) verifies that computing the
  unsigned magnitude in natural numbers before applying the sign
  agrees with the existing word decoder. It also proves equivalence
  of the optimized rounding and tightness checks. The [step proof](XorLongStep.lean)
  still requires exact grid membership, unique nearest rounding of each
  exact derivative, exact scaling by 1/2 and nearest-even subtraction.
* Each ten-step block passes its state directly into the next check.
  The previous verifier expressed each state as a walk from the start
  of the block. The [benchmark](experiments/sigmoid_xor/benchmark.py)
  checks the same first 30 updates with each implementation, including
  the links between blocks.

| Kernel benchmark | CPU seconds |
| --- | ---: |
| Common imports and proposal generation alone | 2.88 |
| Previous verifier, 352 and 128 bits | 41.32 |
| Carry state, same arithmetic and precision | 23.08 |
| Carry state and optimized arithmetic, 576 and 144 bits | 13.39 |

Each total includes the common costs. This sample measured about a
threefold speedup even at higher precision. The final comparison changes
both the arithmetic and the precision, so it cannot establish a speedup
for any single arithmetic operation.

### Linking the full run

The [saved states](XorLongSeeds.lean) let Lake start 18 verification
jobs independently. Seventeen cover 5,600 updates each and the last
covers 4,800. Within each job, `eval%` proposes intermediate checkpoints
and `decide +kernel` checks ten steps per block. A block must end at the
next checkpoint in **both** the exact parameter intervals and all stored
words. [The linking proof](XorLongReplay.lean) joins all 10,000 blocks,
starting at the original parameters. The theorem `uninterrupted` would
fail if a proposed restart did not agree with its predecessor.

On the 18-core development Mac, building the 18 segments from the
saved proposals with shared dependencies already built took 38 minutes
5 seconds elapsed and 9.11 aggregate CPU hours. This includes generating
the intermediate tables. Joining the proofs and building the final
theorem took another 8.5 seconds. The segment object files occupied
about 388 MiB. Workers sampled during replay reported roughly 2.7 GB
resident apiece, including shared pages.

The measured cost was about 0.328 CPU seconds per paired update, versus
1.06 for the earlier 10,000-step replay. The machines were also running
other checks, so elapsed times depend on contention. Regenerating the
saved proposals separately took 261 CPU seconds and reproduced the
checked-in declarations byte for byte.

The [independent 200-digit check](experiments/sigmoid_xor/check_long.py)
runs both reference models from step zero without restarting. It checks
the loss intervals, the real parameter boxes and all 700,000 coordinate
updates. The largest observed loss gap was 3.95 × 10⁻¹⁷ at update 16.
The largest final parameter difference was 2.02 × 10⁻¹³, while the
widest final exact-real parameter interval measured 1.07 × 10⁻²⁹.
The five exact subtraction ties occurred at steps 77, 380, 1,450
and 2,836, with two at the last step. The [regression](tests/XorHundredThousand.lean)
also compares the shared 10,000-step result and rejects a change to
either half of a checkpoint.

The [exact-real convergence proof](#exact-real-convergence) uses the final
enclosure as its starting point.
The stored path rounds each exact batch derivative once. Host tests cover
multiplication and subtraction. Native sigmoid and gradient accumulation
with internal rounding would need separate arithmetic contracts.

### Reproducing the longer experiment

```sh
lake build XorHundredThousand
lake env lean tests/XorHundredThousand.lean
for bits in 512 544 576; do
  lake env lean --run experiments/sigmoid_xor/Main.lean survey100000 "$bits"
done
python3 -B experiments/sigmoid_xor/benchmark.py
python3 -B experiments/sigmoid_xor/check_long.py
```

The driver accepts `train 100000` for a full trace or `train 100000 j`
for segment j in 0 through 17. The `grid 576` rows contain integer
endpoint pairs with common denominator 2⁵⁷⁶, in loss and parameter order.
`seeds100000` regenerates the 18 proposed state declarations directly
from the initial state. The segments can also be built one at a time
to reduce concurrent memory use.

```sh
for j in $(seq 1 18); do
  lake build "XorLongPart${j}" || break
done
```

## Exact-real convergence

[Lean proves](XorConvergence.lean) that every exact-real update strictly
decreases the summed loss, starting from the seven printed Figure 3
parameters. Training uses all four Boolean examples, simultaneous gradient
descent and the fixed learning rate 1/2 throughout. **The loss tends to
zero**, and the predictions on 00, 01, 10 and 11 tend to 0, 1, 1 and 0.
Each finite step still has positive loss. The strict comparison concerns
the sum over the batch.

| Theorem in `XorConvergence` | Conclusion |
| --- | --- |
| `descent`, `strict` | Every later iterate has lower loss than every earlier one. |
| `entry`, `invariant` | The certified state at step 100,000 enters a region preserved by every subsequent update. |
| `cubic` | For n ≥ 100,000, Lₙ₊₁ + Lₙ³ ≤ Lₙ. |
| `loss_zero`, `prediction` | The limiting loss is zero and each prediction tends to its label. |
| `readout_unbounded` | The absolute hidden-to-output weight tends to infinity. |
| `stored_limit` | Any infinite sequence of seven 64-bit words has steps with equal or higher loss arbitrarily late. |

### Why a fixed step keeps working

Let d₀ and d₁ be the direct input weights, v the hidden-to-output weight,
c the output bias and L the sum of four half-squared errors. Define

```text
S = 100 + d₀² + d₁² + v² + c².
```

The [one-step theorem](XorDescent.lean) takes any seven real parameters
with L ≤ 1/5000 and LS ≤ 1/5. It proves both inequalities again after
the update. This allows the output weights to grow as the errors shrink.
At the end of the interval replay, the checked bounds |dᵢ| ≤ 10,
|v| ≤ 20 and |c| ≤ 14 give S ≤ 896. The certified loss is below 1/5000,
so both conditions hold. No further interval replay is needed.

Write E for the squared length of the seven-parameter update and T for
the dot product of the four output coefficients with their increments.

1. The [sigmoid estimates](XorDescentBounds.lean) bound both the actual
   change t of each output logit and its linear approximation u.
   They give t² ≤ SE/3, u² ≤ SE and |t − u| ≤ SE/12. Pairing the
   gradient with the update gives E ≤ L√(SE), so the logit changes
   are small enough to use a local exponential bound.
2. Summing the four loss estimates gives L′ ≤ L − 2E + (3/2)LSE ≤ L − E.
   The error factor in the remainder lets the same estimate work even
   when v grows.
3. Each error has magnitude at most 1/50, so each logit has the correct
   sign and magnitude at least 3. Pairing the update with the output
   coefficients gives T ≥ (5/2)L. Cauchy–Schwarz gives T² ≤ SE.
   Thus the growth S′ ≤ S + 2T + E is small enough that L′S′ ≤ LS.
   Also L² ≤ SE and LS ≤ 1/5 imply E ≥ L³.

The decreasing loss has a nonnegative limit. The cubic inequality forces
that limit to satisfy ℓ + ℓ³ ≤ ℓ, hence ℓ = 0. Each squared error is at
most twice the loss. As the predictions approach their labels, the two
positive-class logits tend to positive infinity and the other two to
negative infinity. Subtracting the latter pair from the former cancels
the direct weights and output bias. The result is at most 4|v|, proving
that the parameter vector cannot approach a finite point.

### What changes with stored parameters

A strictly decreasing loss would require a different seven-word state
at every step. There are only finitely many such states. This argument
applies to any infinite continuation with 64-bit words, including one
starting after the 100,000 certified updates. It neither locates the
first failure of strict decrease nor distinguishes a plateau from an
increase. The exact-real argument makes no assumption about rounding
or native execution. For the scaled loss, a [stronger result](#does-binary64-storage-preserve-the-peak)
follows from strict positivity over the finite set of stored models.

The [regression](tests/XorConvergence.lean) checks the transition between
proofs, specializes descent at step 10¹² and checks the four limiting
labels and the finite-storage result.

```sh
lake build XorConvergence
lake env lean tests/XorConvergence.lean
```

## Certified convergence rate

For the same exact-real trajectory, [`XorRate.loss_bound`](XorRate.lean)
and `prediction_bound` hold after **every n ≥ 100,000 total updates**.
Write Lₙ for the summed half-squared loss and eₙ for the largest absolute
prediction error on the four Boolean inputs.

```text
Lₙ ≤ 50 / (n + 190000)
eₙ ≤ √(100 / (n + 190000))
```

The table gives sufficient counts. Training may reach the target earlier.
The guarantee persists through every later step, even without assuming
that the individual errors decrease monotonically.

| Target | Total updates | Additional updates after 100,000 |
| --- | ---: | ---: |
| Lₙ ≤ 10⁻⁴ | 310,000 | 210,000 |
| Lₙ ≤ 10⁻⁶ | 49,810,000 | 49,710,000 |
| eₙ ≤ 0.01 | 810,000 | 710,000 |
| eₙ ≤ 0.001 | 99,810,000 | 99,710,000 |
| eₙ ≤ 0.0001 | 9,999,810,000 | 9,999,710,000 |

For comparison, at n = 100,000 the uniform error bound is about
0.01857. The direct interval evaluation puts each individual error
below 0.011 at that particular step. The uniform estimate trades some
precision for a guarantee covering all subsequent steps.

The [calculator](experiments/sigmoid_xor/Rate.lean) accepts a positive
integer numerator and denominator. For example, to request 1/1000
for each metric, run

```sh
lake build XorRate
lake env lean --run experiments/sigmoid_xor/Rate.lean 1 1000
lake env lean tests/XorRate.lean
```

For positive rational ε, `lossSteps ε` rounds 50/ε − 190,000 up to
the next integer, with a minimum of 100,000. The theorem
`lossSteps_le_iff` proves this is the first step covered by the displayed
loss bound for that tolerance. Since each squared error is at most twice
the loss, `predictionSteps ε` applies the same calculator to ε²/2.
Theorems `loss_after` and `prediction_after` justify both results.
The [fixture](tests/XorRate.lean) checks both sides of a nonintegral
threshold and the minimum count.

These are upper bounds for the published parameters and fixed learning
rate. The [lower bound](#matching-lower-bound) establishes the asymptotic
order. The binary64 replay still ends after 100,000 updates.

### From logit margins to a reciprocal bound

The original cubic decrement alone gives an inverse square-root bound on
loss. The stronger estimate uses the fact that the output logits must
move farther from zero as the predictions approach their labels.
Using S, E and T from the [descent proof](#why-a-fixed-step-keeps-working),
define

```text
m(L) = 13/4 − log(5800 L)/2.
```

At step 100,000 the interval certificate gives L ≤ 1/5800 and S ≤ 896,
so S ≤ 85 m(L)². The [margin estimate](XorRateBounds.lean) gives
T ≥ (m(L) + 1/2)L. The extra half unit allows for the change in the
weights during a discrete step. In detail, the proof uses
2L(m(L′) − m(L)) ≥ L − L′ and (3/4)LS(m(L) + 1/2) ≤ 9/20 to show
2T + E ≤ 85(m(L′)² − m(L)²). This preserves the bound on S.

Combining T² ≤ SE with the margin and readout bounds gives E ≥ L²/85.
Since LS ≤ 1/5, the [one-step estimate](XorDescent.lean) yields

```text
L − L′ ≥ (2 − (3/2)LS) E ≥ (17/10) E ≥ L²/50.
```

Thus 50/L increases by at least one per step. It starts at or above
290,000 at step 100,000, giving the stated rate by induction. The
calculator evaluates rational expressions without simulating the
remaining updates.

## Matching lower bound

**The reciprocal loss rate is asymptotically tight.** For the exact-real
Figure 3 trajectory, [`XorTightRate.loss_theta`](XorTightRate.lean) proves
Lₙ = Θ(1/n) in Lean. The result uses the printed initialization, summed
half-squared loss and simultaneous updates with learning rate 1/2.
For every n ≥ 100,000, set t = n + 190,000. Then

```text
200 exp(−14000) / t ≤ Lₙ ≤ 50 / t.
```

For each of the four Boolean inputs, let e be its absolute prediction
error at step n. The proof gives the following bounds on that same step.

```text
100 exp(−14000) / t ≤ e² ≤ 100 / t.
```

So **every** input has error Θ(1/√n), including both positive examples.
The lower constants are deliberately conservative. They give a positive
floor for the scaled loss and errors but little numerical information
about their actual sizes. For comparison, the 100,000-step replay gives
nLₙ ≈ 17.0753 at that step. The [limit proof](#the-limit-of-the-scaled-loss)
determines the leading coefficient for exact-real training. There is
no asymptotic claim here about stored binary64 parameters.

### Why the loss cannot fall faster

1. [Symmetry](XorOrbit.lean) reduces the seven parameters to five real
   coordinates. Write −d for both direct weights, −w for both hidden
   weights, b for the hidden bias, −v for the readout weight and c for
   the output bias. Lean proves equality with the full update at every
   step. The two positive rows contribute separately to the gradient.
2. [Separation](XorSeparation.lean) controls the effect of the unbounded
   readout. Let a, f, g be the hidden activations on inputs with zero,
   one and two set bits. Starting from the replay endpoint, v and w
   stay positive and exp(w) ≥ c²/2. The sigmoid odds identities and
   signed output margins then give v²(1 − a)f ≤ 25 and v²g ≤ 25.
3. [The comparison argument](XorPotential.lean) uses a reference margin
   m = log(t/400)/2. The upper loss bound puts every signed logit at
   least at m. To bound the logits from above, track the quantity

   ```text
   P = (v − 4m)² + (c − 3m)² + 2(d − 2m)² + v(1 − a + f).
   ```

   The last term controls changes of the hidden activations. The two
   mixed product bounds from separation keep the cross terms bounded.
   With G = 4(v − 4m) + 3(c − 3m) + 4(d − 2m), the resulting inequality
   is t(Pₙ₊₁ − Pₙ) ≤ 10000 − G/2. If G ≥ 20000 the quantity cannot
   increase. Otherwise the three deviations and the one-step increase
   are bounded explicitly. Induction gives P ≤ 49,000,000.
4. [The final comparison](XorTightRate.lean) puts each signed logit
   between m and m + 7000. At signed logit u the absolute error is
   1/(1 + exp(u)). Substitution gives the lower bounds. Mathlib's
   `IsTheta` then removes the fixed shift in t.

The [regression](tests/XorTightRate.lean) checks the original optimization
problem, the boundary at 100,000 updates and the four literal XOR labels.

```sh
lake build XorTightRate
lake env lean tests/XorTightRate.lean
```

## The limit of the scaled loss

**Lean proves that nLₙ tends to 33/2 = 16.5.** Here n counts all updates
from the printed Figure 3 initialization. Training uses exact reals,
learning rate 1/2 and the sum of four half-squared errors. Equivalently,
Lₙ is asymptotic to 16.5/n.

[`XorLimit.row`](XorLimit.lean) gives a limit for each input separately.
For a prediction with absolute error e, its contribution to nLₙ is ne²/2.
The middle column below is illustrative, rounded from the exact-real
replay endpoint. The last column gives the proved limits.

| Input | ne²/2 at n = 100,000 | Limit of ne²/2 |
| --- | ---: | ---: |
| 00 | 2.088249 | 2 |
| 01 | 4.652196 | 9/2 |
| 10 | 4.652196 | 9/2 |
| 11 | 5.682610 | 11/2 |
| **Sum** | **17.075252** | **33/2** |

The sum counts both mixed inputs. Reporting the mean loss on this
same trajectory divides the limit by four, giving 33/8. Changing
the training objective to the mean would change the update rule.

### How the constant is determined

Keep the comparison variables t = n + 190,000 and m = log(t/400)/2
from the lower bound. Write x, y and z for the signed logits on 00,
either mixed input and 11. Each is positive when its classification is
correct. The [scaled update proof](XorScaled.lean) tracks five bounded
quantities

```text
r₀ = x − m,    r₁ = y − m,    r₂ = z − m,    U = v(1 − a),    V = vf.
```

For any subsequence along which these five quantities converge, denote
their limits by the same letters. A row with offset r contributes
200 exp(−2r) in the limit of t times its half-squared error. Call the
three resulting values A, B and C. The scaled gradient factors have
the same limits. In particular the limits of t times the changes in
v, c and d are A, −A + 2B − C and C − B, respectively.

[The balance calculation](XorBalance.lean) uses the auxiliary quantity

```text
F = tL + 4(v − 4m) + 3(c − 3m) + 4(d − 2m).
```

The one-step estimate bounds t times the change in F from above. Along
the subsequence that upper bound tends to

```text
−2 [(A − 2)² + (−A + 2B − C − 3/2)² + 2(C − B − 1)²
    + (UA − 2VB)² + 2(VB)²].
```

The final two squares retain the hidden bias and both hidden weights.
The expression vanishes only when A = 2, B = 9/2, C = 11/2 and U = V = 0.
This balance also minimizes the limiting value of F. The proof uses the
tangent inequality for the exponential at each of the three offsets.

### Why the full sequence converges

[The last step](XorLimit.lean) rules out repeated excursions above the
minimum. Compactness gives a uniform negative upper bound on t times
the change in F whenever F stays a fixed amount above the minimum and
n is sufficiently large. If F stayed there forever, the accumulated
decrease would contradict its lower bound. Once F falls below a smaller
threshold, the eventual upper bound 1/t on a single increase prevents
it from crossing the larger threshold again.

Consequently every limiting set of five coordinates gives the same
three row contributions. Replacing t with n preserves the limits
because each unscaled row loss tends to zero. Summing the four rows
proves [`XorLimit.scaled_loss`](XorLimit.lean). The theorem gives no
explicit step count for closeness to 16.5 and does not require nLₙ
to approach the limit monotonically.

The [regression](tests/XorLimit.lean) fixes the historical objective and
step size, verifies the squared error constants 4, 9, 9, 11 and checks
the mean on the same trajectory.

```sh
lake build XorLimit
lake env lean tests/XorLimit.lean
```

## Asymptotics of all seven parameters

**All seven parameters diverge even as the loss tends to zero.** The
four parameters feeding the output grow in magnitude like log n. The
three feeding the hidden sigmoid grow more slowly, like log log n.
Here n counts exact-real updates from the printed Figure 3 parameters
and all logarithms are natural.

For each coordinate, [`XorParameters.centered`](XorParameters.lean)
proves that **parameter − leading term → offset**.
[`XorParameters.rate`](XorParameters.lean) gives the corresponding
limit after division by log n or log log n. Equal pairs occupy distinct
slots in the original network.

| Parameter | Slots | Leading term | Offset | Parameter − leading term at 100,000 | Offset rounded |
| --- | --- | ---: | ---: | ---: | ---: |
| Direct input weights | 0, 1 | −log n | (log 9 + log 11)/2 | 2.265283 | 2.297560 |
| Hidden input weights | 2, 3 | −4 log log n | log(10/9) | 0.687463 | 0.105361 |
| Hidden bias | 4 | 2 log log n | log(2/5) | −1.223242 | −0.916291 |
| Hidden-to-output weight | 5 | −2 log n | (log 4)/2 + log 9 + (log 11)/2 | 3.538664 | 4.089319 |
| Output bias | 6 | (3/2) log n | −log 9 − (log 11)/2 | −3.304559 | −3.396172 |

The last two columns are numerical illustrations. The finite values use
the [certified endpoint](XorLongSeeds.lean) `seed18`, with each real
endpoint divided by 2⁵⁷⁶ before subtracting the leading term. Both ends
give the same displayed decimals. At 100,000 steps the hidden weight
offset still differs from its limit by about 0.58. The limit theorem
gives no step count for a specified offset accuracy. It concerns only
the exact-real trajectory.

### Why two logarithmic scales appear

Use −d, −w, b, −v and c as in the [symmetry reduction](XorOrbit.lean).
[The readout proof](XorReadout.lean) first recovers the unique limiting
profile from the scaled loss proof. Subtracting (log t)/2 from each of
x, y, z leaves limits −(log 4)/2, −(log 9)/2 and −(log 11)/2.
The corrections v(1−a), vf and vg vanish. Solving the three logit
equations then gives the offsets of −d, −v and c.

For the hidden parameters set E = exp(b), F = exp(w−b) and
R = (log t)², with t = n + 190,000. Write Δ for a one-step difference
and r′ for E/F at the **next** step. [The discrete update](XorHidden.lean)
has the exact form

```text
ΔE / ΔR = Aₙ − Bₙ r′       Aₙ → 2,      Bₙ → 9
ΔF / ΔR = Cₙ − Dₙ / r′     Cₙ → 27/2,   Dₙ → 2.
```

These coefficients include the exponential difference quotient
(exp(u)−1)/u, extended by 1 for a zero increment. The limits follow
from the scaled row gradients, sigmoid odds and v/log t → 2.

[The comparison proof](XorGrowth.lean) tests E − kF. When r′ ≥ k,
the slope of E − kF relative to R is eventually bounded above by
Aₙ + Dₙ − k(Bₙ + Cₙ). This bound tends to 4 − 45k/2. For k > 8/45
it becomes strictly negative and stays bounded away from zero.
Since R grows without bound, E − kF must fall below zero. Testing
the next iterate also prevents a return to zero or above. The reverse
comparison for k < 8/45 proves E/F → 8/45.

Substitution gives ΔE/ΔR → 2/5. The same comparison with kR gives
E/R → 2/5, hence EF/R² → 9/10. Taking logs recovers b and w because
EF = exp(w). Replacing t by n leaves both logarithmic offsets unchanged.

The [regression](tests/XorParameters.lean) projects the weights and
biases directly from the original training definition and checks all
seven rates in certificate order.

```sh
lake build XorParameters
lake env lean tests/XorParameters.lean
```

## The next term in the XOR loss

For the same exact-real training run, [`XorCorrection.next_order`](XorCorrection.lean)
proves the limit

```text
(log n)⁴ / log log n · (nLₙ − 33/2)  →  9208/81.
```

Equivalently, the summed half-squared loss has the expansion

```text
Lₙ = 33/(2n) + (9208/81) · log log n / (n (log n)⁴)
             + o(log log n / (n (log n)⁴)).
```

Here n counts updates from the printed parameters, the learning rate
is 1/2 and the logarithms are natural. The positive coefficient implies
that **nLₙ eventually stays above 16.5**, as proved by
[`XorCorrection.above`](XorCorrection.lean). The [one-step analysis](#eventual-decrease-of-the-scaled-xor-loss)
also proves eventual strict decrease.

The correction can be a poor estimate at finite n. At the
[100,000-step endpoint](#one-hundred-thousand-certified-training-steps)
the gap nLₙ − 16.5 is about **0.575252**. The leading correction evaluated
there is about **0.015810**. These rounded values illustrate the gap
between the finite replay and the asymptotic regime. The theorem gives
no threshold for a specified relative accuracy. The binary64 replay
guarantee still ends at 100,000 updates.

### Why the larger corrections cancel

Let Lᵢ,ₙ be the half-squared error on one example. For each row,
[`XorCorrection.row`](XorCorrection.lean) proves
(log n)² · (nLᵢ,ₙ − cᵢ) → kᵢ.

| Input | Leading coefficient cᵢ | Correction kᵢ |
| --- | ---: | ---: |
| 00 | 2 | 20/9 |
| 01 | 9/2 | −4/9 |
| 10 | 9/2 | −4/9 |
| 11 | 11/2 | −4/3 |
| **Sum** | **33/2** | **0** |

Each row has a nonzero correction of order 1/(log n)². The two mixed
examples contribute separately, and the four coefficients cancel
exactly. The [regression](tests/XorCorrection.lean) checks this by
summing the individual limits against the original batch objective.

### How the surviving coefficient is determined

Use t = n + 190,000, ℓ = log log t and v equal to the negative of the
hidden-to-output weight. Write Dq = t(qₙ₊₁ − qₙ) for a scaled one-step
difference. The proof works with the discrete updates throughout.

1. [The margin equations](XorMargins.lean) separate the hidden sigmoid
   terms from the output updates. [The row proof](XorRows.lean) rescales
   each row deviation by v². For 00, a mixed input and 11, the limiting
   deviations are 80/9, −16/9 and −16/3. Dividing by four gives the
   table because v/log n → 2. [The stability argument](XorTracking.lean)
   controls the three deviations together. It divides by one plus the
   sum of their absolute errors before taking subsequences, so it needs
   no prior bound on the rescaled errors.
2. [The hidden-layer calculation](XorLag.lean) tracks how far E = exp(b)
   and F = exp(w−b) are from their leading terms in v. First it shows
   E − (8/45)F → −940/729. Comparing the remaining drift to the growth
   of ℓ gives

   ```text
   (E − v²/10) / ℓ     → 2302/3645
   (F − 9v²/16) / ℓ    → 1151/324.
   ```

3. For h = tLₙ − 33/2, [combining the rows](XorForcing.lean) yields
   (v⁴/ℓ)(Dh + h) → 147328/81. The two hidden terms above determine
   the surviving coefficient. The remaining errors vanish at this
   scale. [The discrete comparison](XorDrift.lean) transfers the limit
   to (v⁴/ℓ)h because the relative change of v⁴/ℓ under D tends to zero.
4. [The final proof](XorCorrection.lean) removes the shift in t. Replacing
   v⁴ by (log n)⁴ divides the coefficient by 16, giving 9208/81.

```sh
lake build XorCorrection
lake env lean tests/XorCorrection.lean
```

## Eventual decrease of the scaled XOR loss

Write Sₙ = nLₙ for the exact-real Figure 3 run with learning rate 1/2
and summed half-squared loss. **Lean proves that Sₙ eventually decreases
strictly to 16.5.** In particular, there is an N such that whenever
N ≤ i < j,

```text
16.5 < Sⱼ < Sᵢ.
```

[`XorScaledDescent.strict_tail`](XorScaledDescent.lean) gives the
ordering. The [regression](tests/XorScaledDescent.lean) combines it
with the lower bound from the preceding section and checks the
historical training definition.
[`XorScaledDescent.decrement`](XorScaledDescent.lean) also establishes
the asymptotic size of the one-step drop.

```text
n (log n)⁵ / log log n · (Sₙ − Sₙ₊₁)  →  36832/81.
```

### Why a separate proof is needed

A sequence can approach its limit from above while rising infinitely
often. The remainder in the expansion of Sₙ could be much larger than
a single decrease. The proof therefore returns to the discrete updates.

1. [The row estimates](XorRows.lean) control the sigmoid and step
   errors after multiplication by v⁶. [A second stability argument](XorRowChange.lean)
   applies an extra factor v/ℓ to the row deviations from the previous
   proof. Here v is the magnitude of the readout weight on the tail,
   t = n + 190,000, ℓ = log log t and Dq = t(qₙ₊₁ − qₙ).
2. Put h = tLₙ − 33/2, V = v², R = v³/ℓ and C = 147328/81.
   [The response calculation](XorResponse.lean) constructs a sequence g
   with R(V(Dh + h) − g) → 0 and R Dg → −4C. This separates the
   approximation error from the difference that needs a sign.
3. [Tracking Vh − g](XorScaledDescent.lean) gives R(Vh − g) → 8C.
   The change of V and the change of g each contribute 4C. Subtracting
   gives R V Dh → −8C. Removing the time shift and using v/log n → 2
   gives the positive decrement coefficient 8C/2⁵ = 36832/81.

### When does the decrease start?

**The unique maximum occurs after 19,558 updates.** For this exact-real
run, Sₙ increases strictly through that point and decreases strictly from
there on. [`XorBridge.global_peak`](XorBridge.lean) proves both strict
inequalities and uniqueness over all natural numbers without any
hypotheses. The earlier asymptotic result gives no explicit starting step.

[Lean verifies](XorPeakFinite.lean) every consecutive comparison from
step 0 through step 100,000. In particular, `XorPeak.rising`,
`XorPeak.falling` and `XorPeak.unique_finite` establish both sides and
uniqueness on that prefix. The [regression](tests/XorPeak.lean) uses the
original seven parameters and training rule. For scale, the independent
[Decimal replay](experiments/sigmoid_xor/check_scaled.py) gives a peak
near 17.34025384876419 and neighboring changes of about
+8.41 × 10⁻¹⁰ and −2.77 × 10⁻¹⁰.

Starting with `XorPeak.restart`, Lean covers the rest of the run by
2,344 overlapping enclosures in the readout coordinate and a single
[invariant region](XorTailInvariant.lean) for large readouts. Every
update strictly decreases S and stays in the covered set. This supplies
the premise of `XorPeak.global_of_afterReplay`, including the first
update after the replay. The [proof guide](experiments/sigmoid_xor/PEAK.md)
explains the exact differences and how to regenerate the enclosures.
The [global regression](tests/XorBridge.lean) states the result directly
for the seven-parameter training rule. The binary64-stored trajectory
remains outside this theorem.

```sh
lake build XorBridge
lake env lean tests/XorScaledDescent.lean
lake env lean tests/XorPeak.lean
lake env lean tests/XorTail.lean
lake env lean tests/XorBridge.lean
python3 -B experiments/sigmoid_xor/check_scaled.py
```

### Does binary64 storage preserve the peak?

**Yes through 100,000 updates. No over an infinite run.**
[Lean proves](XorStoredPeak.lean) that 19,558 is the unique maximizer
of nLₙ among all 100,001 certified stored states. Step 19,559 is the
unique runner-up. Their gap is strictly between 2.7 × 10⁻¹⁰ and
2.8 × 10⁻¹⁰. The stored peak lies strictly between 17.340253848763
and 17.340253848766.

Here Lₙ is the exact sum of the four half-squared errors at the decoded
parameters. The step index and multiplication are exact. The stored
run rounds each exact batch derivative once to binary64, halves it
exactly, and rounds each subtraction to nearest with ties to even.
Rounding intermediate sigmoid calculations or the reported loss would
change the question.

**Finite comparison.** The [existing replay](XorHundredThousand.lean)
bounds the difference between the two losses by 5 × 10⁻¹⁷ at every
certified index. Multiplying by n costs at most 5 × 10⁻¹² in the
scaled comparison. To separate the two leaders, [a short replay](XorStoredGrid.lean)
starts at the certified exact-real box at 16,800 and checks ten-step
blocks on a grid with 144 fractional bits. Lean bounds the exact scores
at 19,557 through 19,560. Strict monotonicity on each side of the
exact-real peak bounds every other score by one of the two outer values.
The error allowance leaves both places unchanged.

The [independent numerical replay](experiments/sigmoid_xor/check_scaled.py)
gives about 17.340253848763864 at the stored peak and finds a single
turn through 100,000. The stored Lean proof certifies the top two places
and their separation. It does not assert monotonicity of every stored
pair on this interval.

**Infinite continuation.** Every finite real logit has sigmoid output
strictly between zero and one. The Boolean targets therefore give
strictly positive exact loss at every stored model. Seven binary64 words
have only finitely many configurations, so their losses share a positive
lower bound c. Consequently nLₙ ≥ nc tends to infinity, even if training
never reaches a fixed point. This proves that no index is a global
maximizer on an infinite stored run.

`XorStoredPeak.overtaken` proves that beyond some common index every
seven-word model exceeds the stored score at 19,558. This gives no
practical estimate of the first crossing. The score comparison
ends at 100,000. The argument applies to any infinite continuation
with finite binary64 parameters, regardless of the update rule.

```sh
lake build XorStoredPeak
lake env lean tests/XorStoredPeak.lean
python3 -B experiments/sigmoid_xor/check_scaled.py
```

## When does rounding change the stored trajectory?

Storage affects the initial values. The first violation of the
exact-real score's post-peak decline comes much later. The
[interval replay](experiments/sigmoid_xor/ROUNDING.md) finds
a rise from step 32,654,634,628 to 32,654,634,629 of about
3.43 × 10⁻¹⁶ in nLₙ. The ordinary loss still falls.
The first unchanged pair of hidden weights occurs around 146.486
trillion updates. A single unchanged coordinate can move again.

The score first exceeds its value at 19,558 around 199.526 trillion
updates. At about 484.880 trillion updates, **all seven stored
parameters become permanently constant**. The remaining loss is about
3.204405 × 10⁻¹⁴. The score has fallen back below the old peak by
then. The final crossing follows by dividing that peak by the fixed loss
and taking the next larger integer.

[XorRounding](XorRounding.lean) proves the two local transitions and
the score reversal on supplied binary64 words. It verifies one fixed
point and proves general bounds for rounding decisions and time to
stationarity. The [external interval replay](experiments/sigmoid_xor/ROUNDING.md)
connects the supplied states to the initial values and bounds the crossings.

## Checking long runs of identical word displacements

[XorBlocks](XorBlocks.lean) proves that a successful block check
determines all seven stored words at **every** step of the block.
The gradient can change while the rounded parameter displacement
stays fixed. Keeping a shared step index through the batch gradient
lets Lean certify two consecutive 10,000-step blocks around the
reversal. Using independent parameter intervals fails both checks.

[XorBlockReplay](XorBlockReplay.lean) links the 100,000-step proof
to the stored update rule and continues it through step 100,002.
[XorShortRuns](XorShortRuns.lean) extends the continuous proof to
100,128 with individually checked updates. [XorQuadraticRuns](XorQuadraticRuns.lean)
extends it to 101,024 using second-order gradient bounds.
The reversal window and a separate billion-step block ending at
eight trillion still require their starting words. The
[block certificates](experiments/sigmoid_xor/ROUNDING.md#lean-constant-displacement-blocks)
leave the gaps between windows open, including the question of
whether the reversal is the first one after the peak.

## When the rounded increment changes

[XorShort](XorShort.lean) allows each coordinate's increment to vary
within integer limits. In any prefix of the proposed path the average
increment stays within those same limits. This lets one enclosure of
the four-example gradient serve all steps of a short run. Lean derives
the actual integer increment at each index and checks the two rounding
operations before accepting the path.

From the supplied words at step 30 million, Lean checks 512 updates
in eleven windows. At step 100,000 the same approach falls back to
checking every update. The [measurements and replay instructions](experiments/sigmoid_xor/ROUNDING.md#lean-replay-with-changing-displacements)
cover both cases and two intermediate examples.

## Second-order bounds for earlier training

At step 100,000 the rounded increments change so quickly that the
first-order bounds lose track of the next rounding cell. Fitting a
quadratic to the stored parameters lets Lean enclose the gradient
more tightly. Each proposed word must fit the polynomial with its
residual interval, and each update must round to the next word.

Starting at the verified 100,000-step checkpoint, Lean checks 972
updates in 102 quadratic windows and 52 individually. The resulting
theorem `XorQuadratic.continued` gives the seven stored words at
step 101,024. The score comparison still ends at 100,000.
From a supplied state at one million, the checker verifies 128 updates
in one window. The [timings](experiments/sigmoid_xor/ROUNDING.md#second-order-gradient-bounds)
show where the extra work of checking a quadratic pays off.

## Permanent stationarity after box entry

[Lean proves](XorTerminal.lean) that **every symmetric stored model in
the fine terminal box becomes permanently constant within 1,256,948
updates**. The theorem concerns all seven words. The two direct
weights start equal, as do the two hidden weights. The full batch
update preserves both equalities.

The hidden weights and bias stay fixed. Each other magnitude can
advance by at most one binary64 spacing, and cannot advance at its
upper endpoint. The number of possible advances of the direct pair,
readout and output bias adds up to the deadline. The
[proof and box dimensions](experiments/sigmoid_xor/ROUNDING.md#lean-proof-after-entry)
also explain how ties are handled.

For the run starting at the rounded printed values,
`XorTerminal.historical` has one hypothesis. The state at step
484,879,742,938,159 must belong to this box. The external replay
provides that evidence. With it, Lean gives stationarity by step
484,879,744,195,107. The kernel proof does not establish entry, exclude
an earlier stop or identify the final words.

## Reproduce the checks

```sh
lake build
lake env lean tests/SigmoidBackprop.lean
lake env lean tests/XorTerminal.lean
lake env lean tests/SigmoidBatch.lean
lake env lean tests/SigmoidStep.lean
lake env lean tests/SigmoidTraining.lean
lake env lean tests/XorHundred.lean
lake env lean tests/XorThousand.lean
lake env lean tests/XorTenThousand.lean
lake env lean --run experiments/sigmoid_xor/Main.lean batch
lake env lean --run experiments/sigmoid_xor/Main.lean step
lake env lean --run experiments/sigmoid_xor/Main.lean train
lake env lean --run experiments/sigmoid_xor/Main.lean train 100
lake env lean --run experiments/sigmoid_xor/Main.lean train 1000
lake env lean --run experiments/sigmoid_xor/Main.lean train 10000
lake env lean --run experiments/sigmoid_xor/Main.lean survey
for bits in 160 320 328 332 334 335 336 351 352 384; do
  lake env lean --run experiments/sigmoid_xor/Main.lean survey10000 "$bits"
done
python3 -B experiments/sigmoid_xor/check.py
```

The [Lean fixture](tests/SigmoidBackprop.lean) compares a higher precision
run with the kernel-checked words and exercises saturation, the slope
maximum, empty widths, underflow, overflow and inconclusive tightness.
The [driver](experiments/sigmoid_xor/Main.lean) uses degree 24 and 112
bits for both the printed rationals and the exact values of the nearest
binary64 parameters. The [independent check](experiments/sigmoid_xor/check.py)
uses 100-digit Decimal arithmetic, 56 central differences, 64 point
intervals and nine samples in each of eight boxes. These are executable
regressions. Rounding the parameters changes 22 of the 32 point intervals
even though the displayed predictions agree to nine decimal places.

The batch driver emits loss, both direct derivatives, both hidden weight
derivatives, hidden bias, readout and output bias in that order. For
both parameter interpretations the independent batch checks cover
32 tight point intervals, 28 central differences and 32 box intervals.
Each box check visits all 256 corners obtained by perturbing the eight
input coordinates independently by ±1/32. The proof of enclosure for
the full continuous boxes comes from `run_sound` and `table_sound`.

The step driver emits each parameter index followed by the four words
for its initial value, gradient, half-gradient and updated value, in
the batch gradient order above. It compares the scaled and updated
words with Lean `Float` operations on the host. The last two rows give
the lower and upper words for the initial loss, updated loss and
decrease. The independent Decimal check also recomputes the updates
and the direction of change for each example. These runtime checks
are separate from the kernel proofs.

The training driver recomputes the ten binary64 records and compares
them with the certified sequence. Each step prints its number, degree
and fractional bits followed by the same rows as the single-step
driver. The final two rows compare step zero with step ten. The
independent 100-digit calculation starts both runs from the published
values, checks continuity and all 70 binary64 updates, then checks
the tight intervals and the individual error changes.

`train 100` runs the longer sequence and adds a `bounds` row after each
step. Its eight pairs of rational endpoints give the new loss followed
by the seven updated parameter intervals on the exact-real path.
The independent check verifies all 700 updates, the ten-step prefix,
the rational bounds, the loss certificates and the retry schedule.

`train 1000` uses the same output format. It checks every recomputed
parameter box against the proposal used by Lean. The 100-digit Python
check compares the common prefix, all 7,000 binary64 updates, the
rational boxes and the loss words. `survey` reruns the three exact-real
precision trials and prints the final widths as rational numbers.

`train 10000` checks each ten-step checkpoint and prints the loss and
parameter intervals as fractions with denominator 2³⁵². The header
reports the degree and precision of the stored path. The independent
Python check uses 130 decimal digits here because the first enclosures
can be narrower than 100-digit reference error. It compares all
70,000 coordinate updates and both paths' loss words, checks the
1,000-step prefix and verifies the exact-real parameter and loss boxes.
