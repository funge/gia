# One-hidden-layer ReLU inference

This milestone encloses a fixed network with `n` input features, `h` hidden ReLU
neurons, and one scalar affine output:

`aⱼ(x) = max(0, Σᵢ Wⱼᵢ xᵢ + bⱼ)`

`prediction(x) = Σⱼ vⱼ aⱼ(x) + c`.

All weights and biases are fixed rationals. Features are real values in finite
nonempty closed rational intervals. Both dimensions are arbitrary finite natural
numbers, including zero. This is inference, not training or a statistical claim.

## Reused proofs and shared inputs

[ReluNetworkInference.lean](ReluNetworkInference.lean) imports the
[linear-model proof](LINEAR_MODEL_INFERENCE.md), without a dependency on the
logistic proof. `relu_monotone` and `relu_sound` justify clipping each affine
neuron's bounds at zero. `hidden_sound` proves the vector of actual activations
belongs to the resulting box. `sound` then applies the existing affine enclosure
proof to the output layer.

Every neuron in `activations` uses the **same input vector**. The final soundness
theorem does not assume hidden activations are independent. It needs only their
individual containments. Independent feature boxes are the input model; further
restrictions on inputs do not invalidate soundness.

`bounds` is an executable exact-rational reference enclosure algorithm. The
prediction itself has real semantics. This slice adds no directed hardware path,
ReLU comparison contract, C/FFI code, or floating-point premise. Input uncertainty
and loss of correlation are separate from roundoff; the latter is not introduced
by this reference algorithm.

## Why output tightness generally fails

The [fixtures](tests/ReluNetworkInference.lean) give both hidden neurons weight 1
and bias 0, on `x ∈ [-1,1]`. Their marginal bounds are each `[0,1]`, and each
neuron attains both endpoints. Output weights `[1,-1]` with zero bias yield:

- layerwise output bounds `[-1,1]`;
- exact network output `ReLU(x) - ReLU(x) = 0` for every input;
- neither output bound is attained;
- the independent hidden box contains `(0,1)`, but no shared input produces it.

Thus the enclosure width is 2 while the actual range has width 0. This is a
checked correlation example, not a runtime measurement or a claim that the
algorithm is unsound. In particular, membership in an output bound is not proof
that the network attains that value.

`extrema_of_joint_reachability` provides a sufficient condition for endpoint
attainment: every vector in the hidden box is produced by some admitted input.
That condition is stronger than necessary and is not asserted for arbitrary
networks. Individual neuron endpoint attainment cannot replace it. The theorem
reuses the affine output's endpoint witnesses rather than assuming the desired
output equality.

## Positive and boundary controls

A second example is `3 * ReLU(2x - 1) + 1` on `[0,1]`. The public `bounds` API
returns `[1,4]`; the fixtures prove all outputs are positive and that inputs 0
and 1 attain those bounds. Other controls cover a negative preactivation interval,
a zero boundary, a crossing-zero interval, and zero hidden neurons (output equals
the bias). The examples are kernel checked and the rational bounds are evaluated
through the same API used by the soundness theorem.

## Verify and scope the next step

```sh
lake build ReluNetworkInference
lake env lean tests/ReluNetworkInference.lean
./check.sh
```

This is a small composition proof, not an architecture framework. A later step
could preserve selected activation relations to improve precision, or connect a
separately justified directed backend. Neither is required by this theorem;
native inference, training, and general network-range optimization remain outside
this milestone.

The [directed binary64 forward enclosure](BINARY64_RELU_FORWARD.md) composes
this reference model with the existing native dot-product arithmetic.

## Exact backpropagation for one example

[ReluBackprop.lean](ReluBackprop.lean) varies the four parameter blocks
`(W, b, v, c)` over the reals. `predict_of_rat` identifies its prediction with
the fixed rational model above. For fixed input `x` and target `t`, write
`zⱼ = Wⱼ · x + bⱼ`, `aⱼ = ReLU(zⱼ)`, `gⱼ = 1` when `zⱼ > 0` and `0` otherwise,
and `e = prediction(x) - t`.

If every exact `zⱼ ≠ 0`, `hasFDerivAt_loss` proves that the total Fréchet
derivative of `e² / 2` pairs a simultaneous perturbation of the parameters
with these coefficients, summing over every coordinate.

| Block | Coefficient |
| --- | --- |
| Wⱼᵢ | e vⱼ gⱼ xᵢ |
| bⱼ | e vⱼ gⱼ |
| vⱼ | e aⱼ |
| c | e |

Continuity keeps each preactivation on its strict side of zero locally.
The theorem makes no derivative claim at zero and uses no rounding premise.
The [fixture](tests/ReluBackprop.lean) checks both signs, the prediction,
all four blocks and the derivative on an arbitrary perturbation.

```sh
lake build ReluBackprop
lake env lean tests/ReluBackprop.lean
```

## Exact mini-batch gradients

[ReluBatch.lean](ReluBatch.lean) fixes a finite family of inputs and targets.
All examples use one parameter vector. Repeated examples count separately.
For example index a, let Lₐ be its half-squared loss and Gₐ its four
coefficient blocks from the table above. Assume every hidden preactivation
is nonzero for every example. The signs may differ across examples.

| Theorem | Loss | Coefficients of the total derivative |
| --- | --- | --- |
| `hasFDerivAt_sumLoss` | ∑ₐ Lₐ | ∑ₐ Gₐ |
| `hasFDerivAt_meanLoss` | (∑ₐ Lₐ) / k | (∑ₐ Gₐ) / k |

The sum over zero examples is the constant zero function. The mean requires
`NeZero k`. Both proofs use linearity of the pairing with an arbitrary joint
parameter perturbation.

The [two-example fixture](tests/ReluBatch.lean) adds input `(-6, 1)` and
target `8` to the example above. The first example activates only row one,
the second only row two. The prediction errors are −5 and 3. The summed
loss is 17 and the mean loss is 17/2. The summed coefficients are

```
dW = ((20, -30), (-90, 15))
db = (10, 15)
dv = (-10, 6)
dc = -2
```

The mean halves all four blocks. See [directed batch evaluation](BINARY64_RELU_BACKPROP.md#mini-batches)
for the binary64 implementation and its contracts.
