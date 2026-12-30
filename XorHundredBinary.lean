import SigmoidXorTraining

namespace GeneralizedIntervalArithmetic.XorHundredBinary
open SigmoidXorTraining SigmoidXorStep

/- Proposed words carry no proof authority. The kernel checks the
length and replays the whole chain from the published starting words. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
def records : List Record := eval% ((train schedule 100 start).getD [])

private theorem replay_append (s : State) (a b : List Record) :
    replay s (a ++ b) = (replay s a && replay (finish s a) b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,replay,finish,ih,Bool.and_assoc]

def state (k : ℕ) := finish start (records.take k)

/-- Replay only one block, with the initial state determined by the
preceding records. The proofs below compose by concatenation. -/
private def block (m : ℕ) :=
  replay (state m) ((records.drop m).take 10)

private theorem extend {m : ℕ} (h : replay start (records.take m) = true)
    (next : block m = true) : replay start (records.take (m+10)) = true := by
  rw [List.take_add,replay_append,h]
  exact next

section
-- A separate kernel reduction per block keeps the reduction cache bounded.
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem b0 : block 0 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b80 : block 80 = true := by decide +kernel
private theorem b90 : block 90 = true := by decide +kernel

end

theorem count : records.length = 100 := by decide +kernel

theorem certified : records.length = 100 ∧ Chain start records := by
  have h : replay start (records.take 0) = true := by simp [replay]
  have h₁ := extend (extend (extend (extend (extend h b0) b10) b20) b30) b40
  have h₂ := extend (extend (extend (extend (extend h₁ b50) b60) b70) b80) b90
  change replay start (records.take 100) = true at h₂
  rw [← count,List.take_length] at h₂
  exact ⟨count,replay_sound h₂⟩

theorem decrease : loss (finish start records) < loss start :=
  SigmoidXorTraining.decrease certified.2 (by intro h; have := certified.1; simp [h] at this)

def total : LossWords :=
  eval% (proposals (bounds (19,88) start .objective)
    (bounds (19,88) (finish start records) .objective))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem tightest : Tight total (loss start) (loss (finish start records)) :=
  tight (loss_sound (19,88) start) (loss_sound (19,88) (finish start records)) (by decide +kernel)

end GeneralizedIntervalArithmetic.XorHundredBinary
