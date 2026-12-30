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

## Reproduce the checks

```sh
lake build
lake env lean tests/SigmoidBackprop.lean
lake env lean tests/SigmoidBatch.lean
lake env lean tests/SigmoidStep.lean
lake env lean tests/SigmoidTraining.lean
lake env lean tests/XorHundred.lean
lake env lean --run experiments/sigmoid_xor/Main.lean batch
lake env lean --run experiments/sigmoid_xor/Main.lean step
lake env lean --run experiments/sigmoid_xor/Main.lean train
lake env lean --run experiments/sigmoid_xor/Main.lean train 100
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
