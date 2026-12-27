#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake build GradientRationalProgram:static GradientOptimalProgram:static GradientWitnessProgram:static GradientLowRankProgram:static GradientQuadraticProgram:static GradientJointProgram:static GradientAffineProgram:static GradientInteriorProgram:static GradientBoxProgram:static CertifiedGradientProgram:static AdaptiveGradientProgram:static DirectedGradientProgram:static DirectedRefinementProgram:static GradientCoord:static DirectedTwoHiddenProgram:static DirectedBatchProgram:static Binary64Units:static ExactSignProgram:static DirectedBackpropProgram:static DirectedReluProgram:static DirectedDotProductProgram:static HardwareQuotientProgram:static HardwareEvaluatorProgram:static HardwareAffineProductProgram:static HardwareAffineProgram:static TrigHalvingProgram:static SplitReductionProgram:static DyadicReductionProgram:static HardwareAddition HardwareSubtraction HardwareMultiplication HardwareDivision HardwareSquareRoot SineProgram:static SineReductionProgram:static CosineProgram:static QuadrantProgram:static HardwareBounds:static
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lake env lean -c "$out/Main.c" hardware/Main.lean
bash hardware/build_core.sh "$out"
"${CC:-cc}" -O2 -frounding-math -fno-fast-math -ffp-contract=off -fno-math-errno \
  -I "$(lean --print-prefix)/include" -c hardware/adapter.c -o "$out/adapter.o"
leanc "$out/Main.c" .lake/build/lib/libGradientRationalProgram.a .lake/build/lib/libGradientOptimalProgram.a .lake/build/lib/libGradientWitnessProgram.a .lake/build/lib/libGradientLowRankProgram.a .lake/build/lib/libGradientQuadraticProgram.a .lake/build/lib/libGradientJointProgram.a .lake/build/lib/libGradientAffineProgram.a .lake/build/lib/libGradientInteriorProgram.a .lake/build/lib/libGradientBoxProgram.a .lake/build/lib/libCertifiedGradientProgram.a .lake/build/lib/libAdaptiveGradientProgram.a .lake/build/lib/libDirectedGradientProgram.a .lake/build/lib/libDirectedRefinementProgram.a .lake/build/lib/libGradientCoord.a .lake/build/lib/libDirectedTwoHiddenProgram.a .lake/build/lib/libDirectedBatchProgram.a .lake/build/lib/libExactSignProgram.a .lake/build/lib/libBinary64Units.a .lake/build/lib/libDirectedBackpropProgram.a .lake/build/lib/libDirectedReluProgram.a .lake/build/lib/libDirectedDotProductProgram.a "$out/adapter.o" "$out/directed_core.o" .lake/build/lib/libHardwareQuotientProgram.a .lake/build/lib/libHardwareEvaluatorProgram.a .lake/build/lib/libHardwareAffineProductProgram.a .lake/build/lib/libHardwareAffineProgram.a .lake/build/lib/libHardwareBounds.a .lake/build/lib/libSineProgram.a .lake/build/lib/libSineReductionProgram.a .lake/build/lib/libCosineProgram.a .lake/build/lib/libQuadrantProgram.a .lake/build/lib/libDyadicReductionProgram.a .lake/build/lib/libSplitReductionProgram.a .lake/build/lib/libTrigHalvingProgram.a \
  -lm -o "$out/hardware-add"
"$out/hardware-add" | tee "$out/native-output.txt"
python3 hardware/check_sine.py "$out/native-output.txt"
python3 hardware/check_reduction.py "$out/native-output.txt"
python3 hardware/check_quadrants.py "$out/native-output.txt"
python3 hardware/check_global.py "$out/native-output.txt"
python3 hardware/check_dyadic.py "$out/native-output.txt"
python3 hardware/check_split.py "$out/native-output.txt"
python3 hardware/check_halving.py "$out/native-output.txt"
python3 hardware/check_affine.py "$out/native-output.txt"
python3 hardware/check_affine_product.py "$out/native-output.txt"
python3 hardware/check_evaluator.py "$out/native-output.txt"
python3 hardware/check_quotient.py "$out/native-output.txt"

python3 hardware/check_dot.py "$out/hardware-add"

python3 hardware/check_relu.py "$out/hardware-add"
python3 hardware/check_backprop.py "$out/hardware-add"
python3 hardware/check_batch.py "$out/hardware-add"
python3 hardware/check_two_hidden.py "$out/hardware-add"
python3 hardware/check_refinement.py "$out/hardware-add"
python3 hardware/check_adaptive.py "$out/hardware-add"
python3 hardware/check_certified.py "$out/hardware-add"
python3 hardware/check_box.py "$out/hardware-add"
python3 hardware/check_optimal.py "$out/hardware-add"
python3 hardware/check_complete.py "$out/hardware-add"
