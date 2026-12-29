# How far can an XOR input move?

Two small networks can give the right answer on all four Boolean inputs
and still behave differently near them. For each bit pair (u, v), allow
each coordinate to move independently by at most r in either direction,
even outside [0, 1]. Predict true exactly when the score exceeds 1/2.

The [Lean specification](tests/XorNetworks.lean) proves the following
**necessary and sufficient** conditions for correct classification on
all four closed boxes, for r ≥ 0.

| Network | Radii that preserve XOR | First obstruction |
| --- | --- | --- |
| Historical threshold circuit | r < 1/4 | At (−1/4, 3/4) the output ties the threshold and predicts false for the (0, 1) box. |
| Two-hidden-layer ReLU example | r ≤ 1/16 | At (15/16, 15/16) a tie still gives the correct false answer for (1, 1). A slightly larger inward movement flips it. |

## Two specifications

Write s = x₁ + x₂. The threshold circuit in [Rumelhart, Hinton and
Williams, *Learning Internal Representations by Error Propagation*
(1986), Figure 2](https://stanford.edu/~jlmcc/papers/PDP/Volume%201/Chap8_PDP86.pdf)
uses one hidden unit and direct input-to-output connections. The hidden
unit switches on when s > 3/2 and subtracts 2 from the output score s.
We extended the circuit to real input boxes and proved `threshold_radius`.
This is a classification example. We do not differentiate the step.

The same chapter's Figure 3 uses smooth sigmoid units. The separate
[sigmoid case study](SIGMOID_BACKPROP.md) proves a margin and gradient
bounds at radius 1/32. Its maximum safe radius remains open.

The second network is a new ReLU example chosen to exercise GIA's
two-hidden-layer gradient evaluator. Its parameters are exactly
representable in binary64.

* The first layer computes a₁ = ReLU(s − 1/2) and a₂ = ReLU(s − 3/2).
* The second computes b₁ = ReLU(1 + a₁ + a₂) and b₂ = ReLU(1 + a₂).
* The output is 2b₁ − 8b₂ + 6, which simplifies to 2a₁ − 6a₂.

`xor_predict` proves the simplification and `relu_radius` proves the
sharp radius. On boxes of radius 1/32, `xor_margin` also gives a margin
of at least 1/4 on the correct side of the threshold. These proofs are
about the real networks. They hold independently of the search strategy.

## A gradient that corner sampling misses

For a separate gradient experiment, fix target 1 on the entire unit square
and use half the squared error. The two boundaries s = 1/2 and s = 3/2
divide the square into three strict activation regions. On the last
region write t = s − 3/2. Then a₂ = t and the error e = 1 − 4t.

The two weights multiplying a₂ in the second layer have derivatives
2et and −8et. Their shared quadratic t(1 − 4t) reaches its maximum
at t = 1/8. At x = (13/16, 13/16), `xor_interior` proves the total
derivative exists and these entries equal **1/8 and −1/2**. Neither
extremum occurs at a corner of the input box.

The [binary64 check](experiments/activation_boundaries/check.py) compares
all 15 gradient intervals with an independent rational edge calculation
on the four smaller boxes using their XOR targets and on the full square
using target 1. The full-square intervals for those two weights are
[−1, 1/8] and [−1/2, 4]. Five [shared product searches](GRADIENT_WIDTH.md#shared-quadratic-extrema-for-weights)
supply ten weight ranges across the three leaves. These ranges cover
strict inputs and their limiting gradients. They assign no derivative
at a ReLU kink.

Run from the repository root with the pinned Lean toolchain.

```sh
lake build GradientSubtree
lake env lean tests/XorNetworks.lean
(cd experiments/activation_boundaries && python3 -B -c 'from check import check_xor; check_xor()')
```
