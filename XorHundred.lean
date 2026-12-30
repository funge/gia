import XorLossComparison
import XorHundredBinary
import XorHundredReal

namespace GeneralizedIntervalArithmetic.XorHundred
open SigmoidXorStep SigmoidXorTraining XorLossComparison

/-- The old model of step i is the result of the first i updates. -/
theorem transition (i : ℕ) (hi : i < 100) :
    let h : i < XorHundredBinary.records.length := by rwa [XorHundredBinary.certified.1]
    Valid (XorHundredBinary.state i) XorHundredBinary.records[i] ∧
      XorHundredBinary.state (i+1) = advance XorHundredBinary.records[i] :=
  transition_at XorHundredBinary.certified.2 i (by rwa [XorHundredBinary.certified.1])

private def aligned (i : Fin 100) : Bool :=
  let h : i.val < XorHundredBinary.records.length := by rw [XorHundredBinary.certified.1]; exact i.isLt
  let a := XorHundredReal.row i.val
  let b := XorHundredBinary.records[i.val].2.2
  close a.1 b.1 && close a.2.1 b.2.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem aligned_all : (List.finRange 100).all aligned = true := by
  decide +kernel

/-- Absolute loss discrepancy, including both initial storage and
subsequent rounding, at both ends of every step. -/
theorem loss_gap (i : ℕ) (hi : i < 100) :
    |L (SigmoidIteration.model i) - loss (XorHundredBinary.state i)| < 5/10^17 ∧
    |L (SigmoidIteration.model (i+1)) - loss (XorHundredBinary.state (i+1))| < 5/10^17 := by
  obtain ⟨valid,eq⟩ := transition i hi
  rw [eq]
  exact differences (XorHundredReal.certified i hi).2 valid.2.2.2
    (List.all_eq_true.mp aligned_all ⟨i,hi⟩ (List.mem_finRange _))

/-- The gap at the last step is strictly positive, even allowing for
the full widths of both binary64 enclosures. -/
theorem final_gap :
    let d := L (SigmoidIteration.model 100) - loss (finish start XorHundredBinary.records)
    1/10^17 < d ∧ d < 3/10^17 := by
  have h := within_sound (a := (XorHundredReal.row 100).2.1) (b := XorHundredBinary.total.2.1)
    (l := 1/10^17) (u := 3/10^17) XorHundredReal.cumulative.2.2.1
    XorHundredBinary.tightest.2.1 (by decide +kernel)
  simpa using h

/-- Both reductions are strictly between 13.8745% and 13.8746%. -/
theorem relative_decrease :
    let fraction := fun x y : ℝ => (x-y)/x
    let exactRun := fraction (L (SigmoidIteration.model 0)) (L (SigmoidIteration.model 100))
    let storedRun := fraction (loss start) (loss (finish start XorHundredBinary.records))
    (138745/1000000 < exactRun ∧ exactRun < 138746/1000000) ∧
    (138745/1000000 < storedRun ∧ storedRun < 138746/1000000) :=
  ⟨relative 138745 138746 XorHundredReal.cumulative.2 (by decide +kernel),
    relative 138745 138746 XorHundredBinary.tightest (by decide +kernel)⟩

end GeneralizedIntervalArithmetic.XorHundred
