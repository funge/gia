import XorThousandAgreement
import XorThousandBinary
import XorThousandReal

namespace GeneralizedIntervalArithmetic.XorThousand
open SigmoidXorStep SigmoidXorTraining XorLossComparison

/-- Absolute loss discrepancy, including both initial storage and
subsequent rounding, at both ends of every step. -/
theorem loss_gap (i : ℕ) (hi : i < 1000) :
    |L (SigmoidIteration.model i) - loss (XorThousandBinary.state i)| < 5/10^17 ∧
    |L (SigmoidIteration.model (i+1)) - loss (XorThousandBinary.state (i+1))| < 5/10^17 := by
  obtain ⟨valid,eq⟩ := XorThousandBinary.transition i hi
  rw [eq]
  exact differences (XorThousandReal.certified i hi).2 valid.2.2.2
    (agreement i hi)

/-- The final binary64 loss is strictly higher, even allowing for
the full widths of both binary64 enclosures. -/
theorem final_gap :
    let d := loss (finish start XorThousandBinary.records) - L (SigmoidIteration.model 1000)
    1/10^17 < d ∧ d < 3/10^17 := by
  have h := within_sound (b := (XorThousandReal.row 1000).2.1) (a := XorThousandBinary.total.2.1)
    (l := 1/10^17) (u := 3/10^17) XorThousandBinary.tightest.2.1
    XorThousandReal.cumulative.2.2.1 (by decide +kernel)
  simpa using h

/-- Both reductions are strictly between 57.0616% and 57.0617%. -/
theorem relative_decrease :
    let fraction := fun x y : ℝ => (x-y)/x
    let exactRun := fraction (L (SigmoidIteration.model 0)) (L (SigmoidIteration.model 1000))
    let storedRun := fraction (loss start) (loss (finish start XorThousandBinary.records))
    (570616/1000000 < exactRun ∧ exactRun < 570617/1000000) ∧
    (570616/1000000 < storedRun ∧ storedRun < 570617/1000000) :=
  ⟨relative 570616 570617 XorThousandReal.cumulative.2 (by decide +kernel),
    relative 570616 570617 XorThousandBinary.tightest (by decide +kernel)⟩

end GeneralizedIntervalArithmetic.XorThousand
