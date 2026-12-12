# Directed binary64 ReLU forward enclosure

The compiled forward pass accepts finite binary64 weights and biases, a closed
binary64 input box, any finite input width and hidden width, and one scalar
output. It returns either an interval or unknown. Every hidden row reads the
same input box. Each affine layer computes a fixed-order interval dot product
with separate multiply and add, then adds the bias outward. ReLU selects the
maximum of zero and each endpoint, without additional arithmetic rounding.

`DirectedRelu.run_encloses` proves containment of the exact-real forward
prediction for every input in the box when the directed add, multiply,
finite max selection and input decoding satisfy the stated contracts. The
proof uses the existing affine enclosure theorem for both layers. It adds
no axiom, does not require either tightness or successful execution, and does
not assert that the compiled FFI or hardware satisfies its contracts. A failed
operation is not evidence about the exact prediction. Layerwise bounds can
still lose shared-input correlation; see the two-identical-neuron example in
[the rational reference](RELU_NETWORK_INFERENCE.md).

`hardware/Main.lean` runs the same traversal with the existing directed
binary64 adapters. `hardware/check_relu.py` independently checks native result
words and compares each successful result with the exact rational layerwise
reference. Fixtures cover bias order, signed zero, subnormals, empty layers,
nonfinite inputs and parameters, reversed bounds, and overflow in either
layer. The caller environment check keeps the existing native suite's separate
reporting of any nonstandard denormal-operand sticky flag.

Run `./check.sh` and `./hardware/check.sh` using the pinned Lean toolchain.
This is a forward enclosure, not a proof of bit-for-bit agreement with a
different inference implementation. Backpropagation is not part of this slice.

The [backpropagation follow-up](BINARY64_RELU_BACKPROP.md) reuses the stored
preactivation bounds while preserving the forward-only entry point.
