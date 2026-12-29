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

## Reproduce the checks

```sh
lake build
lake env lean tests/SigmoidBackprop.lean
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
