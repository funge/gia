import XorTailCertificate

namespace GeneralizedIntervalArithmetic.XorTail
open XorOrbit XorPeak XorScaledDescent
noncomputable section

theorem Frame.Region.step {p : Frame} (hp : p.Region) :
    p.next.S < p.S ∧ p.next.Region := Frame.preserve hp (Frame.certify hp)

def state (n : ℕ) : Frame := ⟨n,orbit n⟩

theorem state_succ (n : ℕ) : state (n+1)=(state n).next := by
  simp only [state,Nat.cast_add_one,orbit,Frame.next]

theorem from_entry {i : ℕ} (entry : (state i).Region) :
    ∀ n : ℕ, i ≤ n → (state n).Region ∧ scaled (n+1) < scaled n := by
  intro n h
  have r : (state n).Region := by
    induction n,h using Nat.le_induction with
    | base => exact entry
    | succ n _ ih => rw [state_succ]; exact ih.step.2
  refine ⟨r,?_⟩
  rw [← Frame.scaled,← Frame.scaled]
  change (state (n+1)).S < (state n).S
  rw [state_succ]
  exact r.step.1

-- A bridge only has to carry states short of entry. There is no need
-- to predict an iteration index, or even prove that a crossing occurs.
theorem after_of_bridge (B : Frame → Prop) (start : B (state 100000))
    (step : ∀ p, B p → p.Region ∨ (p.next.S < p.S ∧ (B p.next ∨ p.next.Region))) :
    AfterReplay := by
  intro n h
  have next (p : Frame) (e : B p ∨ p.Region) :
      p.next.S < p.S ∧ (B p.next ∨ p.next.Region) := by
    rcases e with b|r
    · rcases step p b with r|s
      · exact ⟨r.step.1,.inr r.step.2⟩
      · exact s
    · exact ⟨r.step.1,.inr r.step.2⟩
  have valid : B (state n) ∨ (state n).Region := by
    induction n,h using Nat.le_induction with
    | base => exact .inl start
    | succ n _ ih => rw [state_succ]; exact (next _ ih).2
  rw [← Frame.scaled,← Frame.scaled]
  change (state (n+1)).S < (state n).S
  rw [state_succ]
  exact (next _ valid).1

end
end GeneralizedIntervalArithmetic.XorTail
