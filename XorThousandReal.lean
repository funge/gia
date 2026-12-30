import XorThousandBlocks

namespace GeneralizedIntervalArithmetic.XorThousandReal
open SigmoidXorStep SigmoidIteration

private theorem checked (i : ℕ) (hi : i < 1000) :
    SigmoidXorTrajectory.link degree bits data i = true := by
  have part := (Bool.and_eq_true _ _ |>.mp (XorThousand.blocks (i/5) (by omega))).1
  have h := List.all_eq_true.mp part (i%5) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using h

theorem enclosed (i : ℕ) (hi : i ≤ 1000) :
    SigmoidGradient.Contains (XorThousandReal.box i).view (model i) :=
  SigmoidXorTrajectory.enclosed checked i hi

theorem certified (i : ℕ) (hi : i < 1000) :
    L (model (i+1)) < L (model i) ∧ Tight (row i) (L (model i)) (L (model (i+1))) :=
  SigmoidXorTrajectory.certified checked i hi

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2000000 in
theorem cumulative :
    L (model 1000) < L (model 0) ∧ Tight (row 1000) (L (model 0)) (L (model 1000)) :=
  SigmoidXorTrajectory.test_sound checked (i := 0) (j := 1000) (index := 1000)
    (by decide) le_rfl (by decide +kernel)

def finalLoss := SigmoidXorTrajectory.objective degree bits (XorThousandReal.box 1000)

-- Width before the conversion of either endpoint to binary64.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 2000000 in
theorem narrow : finalLoss.Contains (L (model 1000)) ∧
    finalLoss.hi - finalLoss.lo < 2/10^27 :=
  ⟨SigmoidStep.evaluate_sound degree bits .sum (enclosed 1000 le_rfl)
    SigmoidXorBatch.inBox SigmoidXorBatch.targets, by decide +kernel⟩

end GeneralizedIntervalArithmetic.XorThousandReal
