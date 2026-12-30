import XorThousandBlocks
import SigmoidXorChain

namespace GeneralizedIntervalArithmetic.XorThousandBinary
open SigmoidXorTraining

theorem certified : records.length = 1000 ∧ Chain start records := by
  have h (k : ℕ) (hk : k ≤ 200) : replay start (records.take (5*k)) = true := by
    induction k with
    | zero => simp [replay]
    | succ k ih =>
      rw [Nat.mul_succ,List.take_add,replay_append,ih (by omega)]
      exact (Bool.and_eq_true _ _ |>.mp (XorThousand.blocks k hk)).2
  have all : replay start (records.take 1000) = true := h 200 le_rfl
  rw [← count,List.take_length] at all
  exact ⟨count,replay_sound all⟩

theorem transition (i : ℕ) (hi : i < 1000) :
    let h : i < records.length := by rwa [count]
    Valid (state i) records[i] ∧ state (i+1) = advance records[i] :=
  transition_at certified.2 i (by rwa [count])

theorem decrease : loss (finish start records) < loss start :=
  SigmoidXorTraining.decrease certified.2 (by intro h; have := count; simp [h] at this)

end GeneralizedIntervalArithmetic.XorThousandBinary
