import SigmoidXorTraining

namespace GeneralizedIntervalArithmetic.SigmoidXorTraining

theorem replay_append (s : State) (a b : List Record) :
    replay s (a ++ b) = (replay s a && replay (finish s a) b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,replay,finish,ih,Bool.and_assoc]

theorem transition_at {s : State} {xs : List Record} (hc : Chain s xs)
    (i : ℕ) (hi : i < xs.length) :
    Valid (finish s (xs.take i)) xs[i] ∧
    finish s (xs.take (i+1)) = advance xs[i] := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [Chain] at hc
    cases i with
    | zero => exact ⟨hc.1,rfl⟩
    | succ i =>
      have h : i < rest.length := by simpa using hi
      simpa only [List.take_succ_cons,finish,List.getElem_cons_succ] using
        ih hc.2 i h

end GeneralizedIntervalArithmetic.SigmoidXorTraining
