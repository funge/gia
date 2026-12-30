import Binary64Even
import SigmoidXorStep

namespace GeneralizedIntervalArithmetic.SigmoidXorTraining
open SigmoidXorBatch SigmoidXorStep SigmoidBatch
open SigmoidGradient (real)
open Binary64Step (Trace value)
open Binary64 (Word)

abbrev State := Fin 7 → Word
abbrev Precision := ℕ × ℕ
/-- Precision, then seven triples (gradient, half-gradient, new parameter)
and the loss certificates. The old words always come from the prior state. -/
abbrev Record := Precision × List (Word × Word × Word) × LossWords

def start (i : Fin 7) : Word := (trace i).initial

@[inline]
def params (s : State) := assemble fun i => value (s i)

noncomputable def loss (s : State) := L (real (params s))

def coordinate (s : State) (a : Record) (i : Fin 7) : Trace :=
  let (g,h,u) := a.2.1.getD i.val (2^64,2^64,2^64)
  ⟨s i,g,h,u⟩

def advance (a : Record) (i : Fin 7) : Word :=
  (a.2.1.getD i.val (2^64,2^64,2^64)).2.2

def bounds (p : Precision) (s : State) := run p.1 p.2 .sum (params s) inputs targets

def check (s : State) (a : Record) : Bool :=
  let b := bounds a.1 s
  let c := bounds a.1 (advance a) .objective
  a.2.1.length == 7 &&
    (List.finRange 7).all (fun i =>
      Binary64Step.verifyEven (value (s i)) (b (entry i)) (coordinate s a i)) &&
    decide (c.hi < (b .objective).lo) && checkLoss (b .objective) c a.2.2

/-- The arithmetic is simultaneous, and the reported losses and decrease
are tight for this pair of stored networks. -/
def Valid (s : State) (a : Record) : Prop :=
  let p := real (params s)
  let q := real (params (advance a))
  let g := grad .sum X Y p
  HasFDerivAt L (SigmoidBackprop.pairing g) p ∧
  (∀ i, Binary64Step.ValidEven (read p i) (read g i) (coordinate s a i) ∧
    Binary64.real (s i) = some (read p i) ∧
    Binary64.real (advance a i) = some (read q i)) ∧
  loss (advance a) < loss s ∧ Tight a.2.2 (loss s) (loss (advance a))

theorem read_value (s : State) (i : Fin 7) :
    (value (s i) : ℝ) = read (real (params s)) i := by
  fin_cases i <;> rfl

theorem loss_sound (p : Precision) (s : State) :
    (bounds p s .objective).Contains (loss s) :=
  run_sound p.1 p.2 .sum (params s) SigmoidXorBatch.inBox targets .objective

theorem check_sound {s : State} {a : Record} (hc : check s a = true) : Valid s a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨_,ok⟩,gap⟩,ht⟩ := hc
  have ha := loss_sound a.1 s
  have hb := loss_sound a.1 (advance a)
  refine ⟨hasFDerivAt_objective _ _ _ _,?_,
    hb.2.trans_lt ((Rat.cast_lt.mpr gap).trans_le ha.1),tight ha hb ht⟩
  intro i
  have hg : (bounds a.1 s (entry i)).Contains (read (grad .sum X Y (real (params s))) i) := by
    have h := run_sound a.1.1 a.1.2 .sum (params s) SigmoidXorBatch.inBox targets (entry i)
    fin_cases i <;> exact h
  have hv := Binary64Step.verifyEven_sound _ hg (ok i (List.mem_finRange i))
  rw [read_value] at hv
  exact ⟨hv,by rw [← read_value]; exact hv.1.1,by rw [← read_value]; exact hv.2.2.2.1⟩

def candidate (s : State) (p : Precision) : Record :=
  let b := bounds p s
  let rows := (List.finRange 7).map fun i =>
    let t := Binary64Step.suggest (s i) (b (entry i))
    (t.gradient,t.scaled,t.updated)
  let next := fun i : Fin 7 => (rows.getD i.val (2^64,2^64,2^64)).2.2
  (p,rows,proposals (b .objective) (bounds p next .objective))

/-- Retry from the unchanged state. Never accept an unchecked fallback. -/
def attempt (s : State) : List Precision → Option Record
  | [] => none
  | p :: ps =>
    let a := candidate s p
    if check s a then some a else attempt s ps

def train (ps : List Precision) : ℕ → State → Option (List Record)
  | 0, _ => some []
  | k+1, s => do
    let a ← attempt s ps
    let rest ← train ps k (advance a)
    return a :: rest

def finish : State → List Record → State
  | s, [] => s
  | _, a :: rest => finish (advance a) rest

def replay : State → List Record → Bool
  | _, [] => true
  | s, a :: rest => check s a && replay (advance a) rest

def Chain : State → List Record → Prop
  | _, [] => True
  | s, a :: rest => Valid s a ∧ Chain (advance a) rest

theorem replay_sound {s : State} {xs : List Record} (h : replay s xs = true) :
    Chain s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a rest ih =>
    rw [replay,Bool.and_eq_true] at h
    exact ⟨check_sound h.1,ih h.2⟩

private theorem accepted {ps : List Precision} {s : State} {a : Record}
    (h : attempt s ps = some a) : check s a = true := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    simp only [attempt] at h
    split at h
    · cases Option.some.inj h
      assumption
    exact ih h

theorem train_sound {ps : List Precision} {n : ℕ} {s : State} {xs : List Record}
    (h : train ps n s = some xs) : xs.length = n ∧ Chain s xs := by
  induction n generalizing s xs with
  | zero =>
    simp [train] at h
    subst xs
    exact ⟨rfl,True.intro⟩
  | succ k ih =>
    cases ha : attempt s ps with
    | none => simp [train,ha] at h
    | some a =>
      cases hr : train ps k (advance a) with
      | none => simp [train,ha,hr] at h
      | some rest =>
        simp [train,ha,hr] at h
        subst xs
        obtain ⟨len,hc⟩ := ih hr
        exact ⟨by simp [len],check_sound (accepted ha),hc⟩

theorem decrease {s : State} {xs : List Record} (hc : Chain s xs) (hne : xs ≠ []) :
    loss (finish s xs) < loss s := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a rest ih =>
    rw [Chain] at hc
    have h := hc.1.2.2.1
    cases rest with
    | nil => exact h
    | cons b bs => exact lt_trans (ih hc.2 (by simp)) h

def schedule : List Precision := [(17,72),(19,88),(24,112)]

/-- The evaluator only supplies candidate numerals. A failed search
cannot satisfy the length check, and the kernel rechecks every step. -/
def ten : List Record := eval% ((train schedule 10 start).getD [])

set_option maxHeartbeats 6000000 in
theorem certified_ten : ten.length = 10 ∧ Chain start ten := by
  exact ⟨by decide +kernel,replay_sound (by decide +kernel)⟩

theorem initial_rounding (i : Fin 7) :
    Binary64Step.StrictNearest (read θ i) (start i) :=
  (binary_arithmetic i).1.1

theorem ten_decrease : loss (finish start ten) < loss start :=
  decrease certified_ten.2 (by intro h; have := certified_ten.1; simp [h] at this)

def cumulative : LossWords :=
  eval% (proposals (bounds (19,88) start .objective)
    (bounds (19,88) (finish start ten) .objective))

set_option maxHeartbeats 1200000 in
theorem cumulative_tightest : Tight cumulative (loss start) (loss (finish start ten)) :=
  tight (loss_sound (19,88) start) (loss_sound (19,88) (finish start ten)) (by decide +kernel)

end GeneralizedIntervalArithmetic.SigmoidXorTraining
