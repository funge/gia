import XorHundred
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorHundredChecks
open SigmoidXorTraining Binary64Step

-- Midpoints on opposite sides of a binade and at zero. The previous
-- strict checker remains available when a proof requires uniqueness.
theorem boundaries :
    checkEven (1 + 1/2^53) 0x3ff0000000000000 = true ∧
    checkEven (1 + 1/2^53) 0x3ff0000000000001 = false ∧
    checkEven (1 - 1/2^54) 0x3ff0000000000000 = true ∧
    checkEven (1 - 1/2^54) 0x3fefffffffffffff = false ∧
    checkEven (-1/2^1075) (2^63) = true ∧
    checkEven (-1/2^1075) (2^63+1) = false := by
  decide +kernel

#guard !checkEven 0 0x7ff0000000000000
#guard !checkEven 0 0x7ff8000000000000
#guard !checkEven (1 + 1/2^53 + 1/2^80) 0x3ff0000000000000
#guard !verifyEven 0 (.point (1/2^1074)) ⟨0,1,0,0⟩

def readout77 : Trace :=
  let a := XorHundredBinary.records[76]'(by rw [XorHundredBinary.certified.1]; decide)
  coordinate (XorHundredBinary.state 76) a 5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem midpoint77 :
    let t := readout77
    let x := value t.initial - value t.scaled
    t.initial = 0xc023531d515dbb1a ∧ t.gradient = 0x3f77c5ce5cbd7800 ∧
    t.updated = 0xc0235499ae4386f2 ∧
    2*x = value 0xc0235499ae4386f1 + value t.updated ∧
    Binary64Step.check (.point x) t.updated = false ∧
    checkEven x t.updated = true ∧ checkEven x 0xc0235499ae4386f1 = false := by
  decide +kernel

#guard XorHundredBinary.records.take 10 == ten
#guard (XorHundredReal.certificates.take 10) == (SigmoidIteration.certificates.take 10)
#guard
  let rows := XorHundredBinary.records.zipIdx
  let retries := rows.filter fun (a,_) => a.1 != (17,72)
  retries.all (fun (a,_) => a.1 == (19,88)) &&
    retries.map (fun (_,i) => i+1) == [12,23,25,32,83,91,94]

-- On input 11 the target is zero. Its individual loss peaks at step 71
-- even though the full batch improves at every step.
open SigmoidXorBatch SigmoidGradient

private def error11 (k : ℕ) :=
  let p := params (XorHundredBinary.state k)
  SigmoidBatch.lossBounds (SigmoidStep.prediction 10 40 (singleton p) (inputs 3)) (targets 3)

noncomputable def loss11 (k : ℕ) :=
  SigmoidBackprop.loss (X 3) (Y 3) (real (params (XorHundredBinary.state k)))

private theorem covered (k : ℕ) : (error11 k).Contains (loss11 k) :=
  SigmoidBatch.loss_sound
    (SigmoidStep.prediction_sound 10 40 (singleton_sound _) (SigmoidXorBatch.inBox 3)) (targets 3)

private theorem smaller {i j : ℕ} (h : (error11 i).hi < (error11 j).lo) : loss11 i < loss11 j :=
  (covered i).2.trans_lt ((Rat.cast_lt.mpr h).trans_le (covered j).1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem directions :
    (List.range 100).all (fun i =>
      if i < 71 then decide ((error11 i).hi < (error11 (i+1)).lo)
      else decide ((error11 (i+1)).hi < (error11 i).lo)) = true ∧
    (error11 0).hi < (error11 100).lo := by
  decide +kernel

theorem turning_point (i : ℕ) (hi : i < 100) :
    if i < 71 then loss11 i < loss11 (i+1) else loss11 (i+1) < loss11 i := by
  have h := List.all_eq_true.mp directions.1 i (List.mem_range.mpr hi)
  split <;> rename_i e <;> apply smaller <;> simpa [e] using h

theorem still_worse : loss11 0 < loss11 100 := smaller directions.2

end GeneralizedIntervalArithmetic.XorHundredChecks

#audit_namespace GeneralizedIntervalArithmetic.XorHundredChecks
