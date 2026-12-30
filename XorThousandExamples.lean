import XorThousandBinary
import XorThousandReal

namespace GeneralizedIntervalArithmetic.XorThousand
open SigmoidXorBatch SigmoidGradient SigmoidXorTraining

inductive Path where
  | exactReal
  | binary64

noncomputable def network (path : Path) (k : ℕ) :=
  match path with
  | .exactReal => SigmoidIteration.model k
  | .binary64 => real (params (XorThousandBinary.state k))

private def parameters (path : Path) (k : ℕ) :=
  match path with
  | .exactReal => (XorThousandReal.box k).view
  | .binary64 => singleton (params (XorThousandBinary.state k))

noncomputable def exampleLoss (path : Path) (k : ℕ) (i : Fin 4) :=
  SigmoidBackprop.loss (X i) (Y i) (network path k)

private def interval (path : Path) (k : ℕ) (i : Fin 4) :=
  SigmoidBatch.lossBounds (SigmoidStep.prediction 10 40 (parameters path k) (inputs i)) (targets i)

private theorem covered (path : Path) (k : ℕ) (hk : k ≤ 1000) (i : Fin 4) :
    (interval path k i).Contains (exampleLoss path k i) := by
  have hp : Contains (parameters path k) (network path k) := by
    cases path with
    | exactReal => exact XorThousandReal.enclosed k hk
    | binary64 => exact singleton_sound _
  exact SigmoidBatch.loss_sound
    (SigmoidStep.prediction_sound 10 40 hp (SigmoidXorBatch.inBox i)) (targets i)

private theorem smaller {path : Path} {i : Fin 4} {j k : ℕ} (hj : j ≤ 1000) (hk : k ≤ 1000)
    (h : (interval path j i).hi < (interval path k i).lo) :
    exampleLoss path j i < exampleLoss path k i :=
  (covered path j hj i).2.trans_lt ((Rat.cast_lt.mpr h).trans_le (covered path k hk i).1)

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

/-- Even the example with target zero at input
11 has improved over the initial model by step 1000. -/
theorem all_improved (path : Path) (i : Fin 4) :
    exampleLoss path 1000 i < exampleLoss path 0 i := by
  apply smaller le_rfl (by decide)
  cases path <;> fin_cases i <;> decide +kernel

/-- Input 11 crosses its starting loss between these consecutive states. -/
theorem recovery (path : Path) :
    exampleLoss path 346 3 < exampleLoss path 0 3 ∧
    exampleLoss path 0 3 < exampleLoss path 345 3 := by
  constructor <;> apply smaller (by decide) (by decide) <;> cases path <;> decide +kernel

end GeneralizedIntervalArithmetic.XorThousand
