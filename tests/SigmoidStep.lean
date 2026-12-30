import SigmoidIteration
import SigmoidXorTraining
import SigmoidXorStep
import AuditPolicy

namespace GeneralizedIntervalArithmetic.SigmoidStepChecks
open Binary64Step SigmoidXorStep

-- The strict checker declines a midpoint, even if one neighbor is even.
theorem midpoint :
    check (.point (1 + 1/2^53)) 0x3ff0000000000000 = false ∧
    check (.point (1 + 1/2^53)) 0x3ff0000000000001 = false := by
  decide +kernel

#guard !check (.point 0) 0x7ff0000000000000
#guard !check (.point 0) 0x7ff8000000000001
#guard check (.point 0) 0 && check (.point 0) (2^63)
#guard !check ⟨1,1+1/2^52,by norm_num⟩ 0x3ff0000000000000

-- A rounded zero cannot stand in for exact halving of a minimum subnormal.
#guard !verify 0 (.point (1/2^1074)) ⟨0,1,0,0⟩

-- Exercise the higher-precision proposal generator independently of
-- the kernel-checked numerals, and reject a one-word perturbation.
#guard
  let f := SigmoidXorStep.propose 24 112
  (List.finRange 7).all fun i =>
    let t := trace i
    let q := read SigmoidXor.parameters i
    let g := binaryReport (entry i)
    (f i == t) && verify q g t &&
      !verify q g {t with initial := t.initial+1} &&
      !verify q g {t with gradient := t.gradient+1} &&
      !verify q g {t with scaled := t.scaled+1} &&
      !verify q g {t with updated := t.updated+1}

-- A nonzero gradient at a point alone does not certify a finite step.
-- An unchanged loss cannot pass the strict interval comparison.
#guard
  let b := SigmoidStep.stepBounds 8 32 0 .sum SigmoidXor.parameters
    SigmoidXorBatch.inputs SigmoidXorBatch.targets
  let y := SigmoidStep.evaluate 8 32 .sum b SigmoidXorBatch.inputs SigmoidXorBatch.targets
  y.hi ≥ (SigmoidXorBatch.report .sum .objective).lo

open SigmoidXorBatch SigmoidGradient SigmoidBackprop

private def predicted (p : Params ℚ 2 1) (i : Fin 4) :=
  (run 8 32 p (inputs i) (targets i)).prediction

private def exactNew (i : Fin 4) :=
  SigmoidStep.prediction 8 32 exactBox (inputs i)

private theorem predicted_sound (p : Params ℚ 2 1) (i : Fin 4) :
    (predicted p i).Contains (predict (real p) (X i)) :=
  (run_sound 8 32 p (SigmoidXorBatch.inBox i) (targets i)).1

-- A smaller batch loss can coexist with a worse individual example.
-- Example 11 is the only one whose prediction moves away from its label.
private def errorBound (i : Fin 4) (b : QInterval) := SigmoidBatch.lossBounds b (targets i)

private def moved (i : Fin 4) (a b : QInterval) : Prop :=
  if i = 3 then (errorBound i a).hi < (errorBound i b).lo
  else (errorBound i b).hi < (errorBound i a).lo

private theorem movement {i : Fin 4} {p q : Params ℝ 2 1} {a b : QInterval}
    (ha : a.Contains (predict p (X i))) (hb : b.Contains (predict q (X i)))
    (h : moved i a b) :
    if i = 3 then loss (X i) (Y i) p < loss (X i) (Y i) q
    else loss (X i) (Y i) q < loss (X i) (Y i) p := by
  have h₁ := SigmoidBatch.loss_sound ha (targets i)
  have h₂ := SigmoidBatch.loss_sound hb (targets i)
  unfold moved at h
  split at h <;> rename_i he
  · rw [if_pos he]
    exact h₁.2.trans_lt ((Rat.cast_lt.mpr h).trans_le h₂.1)
  · rw [if_neg he]
    exact h₂.2.trans_lt ((Rat.cast_lt.mpr h).trans_le h₁.1)

set_option maxHeartbeats 1200000 in
theorem individual (i : Fin 4) :
    let worse := fun p q => if i = 3 then loss (X i) (Y i) p < loss (X i) (Y i) q
      else loss (X i) (Y i) q < loss (X i) (Y i) p
    worse θ nextExact ∧ worse (real initial) (real updatedParams) := by
  have h : moved i (predicted SigmoidXor.parameters i) (exactNew i) ∧
      moved i (predicted initial i) (predicted updatedParams i) := by
    unfold moved
    fin_cases i <;> norm_num only [Fin.isValue, Fin.reduceFinMk, Fin.mk.injEq, ite_true, ite_false, if_pos, if_neg] <;> decide +kernel
  exact ⟨movement (predicted_sound _ i)
    (SigmoidStep.prediction_sound 8 32 exact_parameters (SigmoidXorBatch.inBox i)) h.1,
    movement (predicted_sound _ i) (predicted_sound _ i) h.2⟩

-- Use the actual state after the first k records. The other path
-- encloses the exact weights after k unrounded mathematical steps.
private def stored (k : ℕ) :=
  SigmoidXorTraining.finish SigmoidXorTraining.start (SigmoidXorTraining.ten.take k)

private def forecast (k : ℕ) (i : Fin 4) :=
  SigmoidStep.prediction 8 32 (SigmoidIteration.box k).view (inputs i)

private def direction (i : Fin 4) (a b : QInterval) : Bool :=
  if i = 3 then decide ((errorBound i a).hi < (errorBound i b).lo)
  else decide ((errorBound i b).hi < (errorBound i a).lo)

private theorem direction_sound {i : Fin 4} {a b : QInterval} (h : direction i a b = true) :
    moved i a b := by
  by_cases hi : i = 3 <;> simpa [moved,direction,hi] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem all_steps :
    (List.range 10).all (fun k => (List.finRange 4).all fun i =>
      direction i (forecast k i) (forecast (k+1) i) &&
      direction i (predicted (SigmoidXorTraining.params (stored k)) i)
        (predicted (SigmoidXorTraining.params (stored (k+1))) i)) = true := by
  decide +kernel

theorem individual_ten (k : ℕ) (hk : k < 10) (i : Fin 4) :
    let change := fun p q => if i = 3 then loss (X i) (Y i) p < loss (X i) (Y i) q
      else loss (X i) (Y i) q < loss (X i) (Y i) p
    let binary := fun j => real (SigmoidXorTraining.params (stored j))
    change (SigmoidIteration.model k) (SigmoidIteration.model (k+1)) ∧
      change (binary k) (binary (k+1)) := by
  have pair := List.all_eq_true.mp (List.all_eq_true.mp all_steps k (List.mem_range.mpr hk))
    i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at pair
  obtain ⟨ha,hb⟩ := pair
  have hf := fun j => SigmoidStep.prediction_sound 8 32 (SigmoidIteration.model_enclosed j)
    (SigmoidXorBatch.inBox i)
  exact ⟨movement (hf k) (hf (k+1)) (direction_sound ha),
    movement (predicted_sound _ i) (predicted_sound _ i) (direction_sound hb)⟩

end GeneralizedIntervalArithmetic.SigmoidStepChecks

#audit_namespace GeneralizedIntervalArithmetic.SigmoidStepChecks
