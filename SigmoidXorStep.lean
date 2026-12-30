import SigmoidStep
import Binary64Step
import SigmoidXorBatch

namespace GeneralizedIntervalArithmetic.SigmoidXorStep
open SigmoidBackprop SigmoidBatch SigmoidStep SigmoidXorBatch
open SigmoidGradient (real)
open Binary64Step (Trace value)
open SigmoidXor (parameters)

/-- One simultaneous update on the summed half-squared errors. -/
noncomputable def L := objective (h := 1) .sum X Y
noncomputable def nextExact := step (1/2) .sum X Y θ

@[inline]
def exactBox := stepBounds 19 88 (1/2) .sum parameters inputs targets
def exactLoss := evaluate 19 88 .sum exactBox inputs targets

theorem exact_parameters : SigmoidGradient.Contains exactBox nextExact := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    step_sound 19 88 (1/2) .sum parameters SigmoidXorBatch.inBox targets

theorem exact_enclosed : exactLoss.Contains (L nextExact) :=
  evaluate_sound 19 88 .sum exact_parameters SigmoidXorBatch.inBox targets

/-- One index for each independent parameter, in gradient table order. -/
def entry : Fin 7 → Entry 2 1 :=
  ![.direct 0,.direct 1,.weight 0 0,.weight 0 1,.bias 0,.readout 0,.offset]

@[inline]
def read {α : Type} [Zero α] (p : Params α 2 1) (i : Fin 7) : α := select 0 p (entry i)

@[inline]
def assemble (f : Fin 7 → ℚ) : Params ℚ 2 1 :=
  (![f 0,f 1],![![f 2,f 3]],![f 4],![f 5],f 6)

/-- All seven rounded input weights and biases are fixed before computing
the batch gradient. The proposal stage is independent of verification. -/
def propose (degree bits : ℕ) : Fin 7 → Trace :=
  let w := fun i => Binary64Step.propose (read parameters i)
  let p := assemble fun i => value (w i)
  let g := run degree bits .sum p inputs targets
  fun i => Binary64Step.suggest (w i) (g (entry i))

private def words : List (ℕ × ℕ × ℕ × ℕ) :=
  let f := propose 19 88
  (List.finRange 7).map fun i =>
    let t := f i
    (t.initial,t.gradient,t.scaled,t.updated)

/-- Extract numerals only. The kernel checks every proposed operation. -/
def trace (i : Fin 7) : Trace :=
  let row : List (ℕ × ℕ × ℕ × ℕ) := eval% words
  let (a,b,c,d) := row.getD i.val (2^64,2^64,2^64,2^64)
  ⟨a,b,c,d⟩

@[inline]
def initial := assemble fun i => value (trace i).initial
@[inline]
def updatedParams := assemble fun i => value (trace i).updated

def binaryReport := run 19 88 .sum initial inputs targets
def binaryLoss := run 19 88 .sum updatedParams inputs targets .objective

set_option maxHeartbeats 1200000 in
private theorem verified (i : Fin 7) :
    Binary64Step.verify (read parameters i) (binaryReport (entry i)) (trace i) = true ∧
    value (trace i).initial = read initial i ∧
    value (trace i).updated = read updatedParams i := by
  fin_cases i <;> decide +kernel

private theorem cast_read (p : Params ℚ 2 1) (i : Fin 7) :
    ((read p i : ℚ) : ℝ) = read (real p) i := by
  fin_cases i <;> rfl

/-- The gradient is evaluated at the stored binary64 model. Each trace
proves strict nearest rounding of the initial parameter, batch gradient
and subtraction, with exact binary64 scaling by one half. -/
theorem binary_arithmetic (i : Fin 7) :
    let t := trace i
    Binary64Step.Valid (read θ i) (read (grad .sum X Y (real initial)) i) t ∧
    Binary64.real t.initial = some (read (real initial) i) ∧
    Binary64.real t.updated = some (read (real updatedParams) i) := by
  obtain ⟨hv,hp,hq⟩ := verified i
  have hg : (binaryReport (entry i)).Contains (read (grad .sum X Y (real initial)) i) := by
    have h := run_sound 19 88 .sum initial SigmoidXorBatch.inBox targets (entry i)
    fin_cases i <;> exact h
  have ht := Binary64Step.verify_sound _ hg hv
  rw [cast_read] at ht
  exact ⟨ht,by rw [← cast_read,← hp]; exact ht.1.1,
    by rw [← cast_read,← hq]; exact ht.2.2.2.1⟩

theorem binary_enclosed : binaryLoss.Contains (L (real updatedParams)) :=
  run_sound 19 88 .sum updatedParams SigmoidXorBatch.inBox targets .objective

set_option maxHeartbeats 1600000 in
private theorem gaps :
    exactLoss.hi < (report .sum .objective).lo ∧
    binaryLoss.hi < (binaryReport .objective).lo := by
  decide +kernel

theorem exact_decrease : L nextExact < L θ :=
  exact_enclosed.2.trans_lt ((Rat.cast_lt.mpr gaps.1).trans_le ((certified .sum).2 .objective).1)

theorem binary_decrease : L (real updatedParams) < L (real initial) :=
  binary_enclosed.2.trans_lt ((Rat.cast_lt.mpr gaps.2).trans_le
    (run_sound 19 88 .sum initial SigmoidXorBatch.inBox targets .objective).1)


/-- Candidate endpoints for the old loss, new loss and reduction.
Check the difference before rounding either of its operands. -/
private def proposeLoss (b : QInterval) : ℕ × ℕ :=
  match SigmoidBinary64.finish true b with
  | some w => (w.lo,w.hi)
  | none => (2^64,2^64)

abbrev LossWords := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def proposals (a b : QInterval) : LossWords :=
  (proposeLoss a,proposeLoss b,proposeLoss (a.sub b))

def exactWords : LossWords := eval% (proposals (report .sum .objective) exactLoss)
def binaryWords : LossWords := eval% (proposals (binaryReport .objective) binaryLoss)

private def pair (w : ℕ × ℕ) : HardwareAddition.Bounds Binary64.Word := ⟨w.1,w.2⟩

private def checkLoss (a b : QInterval) (w : LossWords) : Bool :=
  SigmoidBinary64.verify a (pair w.1) &&
    SigmoidBinary64.verify b (pair w.2.1) &&
    SigmoidBinary64.verify (a.sub b) (pair w.2.2)

def Tight (w : LossWords) (a b : ℝ) : Prop :=
  GradientOptimal.Tightest (pair w.1) {a} ∧
  GradientOptimal.Tightest (pair w.2.1) {b} ∧
  GradientOptimal.Tightest (pair w.2.2) {a-b}

private theorem tight {A B : QInterval} {a b : ℝ} (ha : A.Contains a)
    (hb : B.Contains b) {w : LossWords} (h : checkLoss A B w = true) : Tight w a b := by
  simp only [checkLoss,Bool.and_eq_true] at h
  exact ⟨SigmoidBinary64.verify_sound ha h.1.1,SigmoidBinary64.verify_sound hb h.1.2,
    SigmoidBinary64.verify_sound (sub_encloses ha hb) h.2⟩

set_option maxHeartbeats 1800000 in
theorem exact_tightest : Tight exactWords (L θ) (L nextExact) :=
  tight ((certified .sum).2 .objective) exact_enclosed (by decide +kernel)

set_option maxHeartbeats 1800000 in
theorem binary_tightest : Tight binaryWords (L (real initial)) (L (real updatedParams)) :=
  tight (run_sound 19 88 .sum initial SigmoidXorBatch.inBox targets .objective)
    binary_enclosed (by decide +kernel)

end GeneralizedIntervalArithmetic.SigmoidXorStep
