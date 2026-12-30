import XorLongPart1
import XorLongPart2
import XorLongPart3
import XorLongPart4
import XorLongPart5
import XorLongPart6
import XorLongPart7
import XorLongPart8
import XorLongPart9
import XorLongPart10
import XorLongPart11
import XorLongPart12
import XorLongPart13
import XorLongPart14
import XorLongPart15
import XorLongPart16
import XorLongPart17
import XorLongPart18

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

variable {s t r : State} {m n : ℕ}

private theorem advance_first (s : State) (n : ℕ) :
    advance s (n+1) = advance (adv s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,ih,advance.eq_2 (adv s) n]

theorem replay_sound (h : replay s t n = true) :
    advance s n = t ∧ ∀ i, i < n → chk (advance s i) = true := by
  induction n generalizing s with
  | zero =>
    simp only [replay,decide_eq_true_eq] at h
    exact ⟨h,fun i hi => by omega⟩
  | succ n ih =>
    rw [replay,Bool.and_eq_true] at h
    obtain ⟨eq,hc⟩ := ih h.2
    refine ⟨(advance_first s n).trans eq,?_⟩
    rintro (_|i) hi
    · exact h.1
    · rw [advance_first]
      exact hc i (by omega)

theorem append (a : replay s t m = true) (b : replay t r n = true) :
    replay s r (m+n) = true := by
  induction m generalizing s with
  | zero =>
    simp only [replay,decide_eq_true_eq] at a
    rw [Nat.zero_add,a]
    exact b
  | succ m ih =>
    rw [replay,Bool.and_eq_true] at a
    rw [Nat.succ_add,replay,Bool.and_eq_true]
    exact ⟨a.1,ih a.2⟩

-- Flatten the two-dimensional checkpoint table. The endpoints are
-- fixed by the statement of Linked, independently of the table contents.
theorem Linked.join {width : ℕ} (h : Linked s t width) (hw : 0 < width) :
    replay s t (8*width*10) = true := by
  obtain ⟨rows,h⟩ := h
  let f := atBlock s t width rows
  have single (k : ℕ) (hk : k < 8*width) : replay (f k) (f (k+1)) 10 = true := by
    have hc := h ⟨k/width,(Nat.div_lt_iff_lt_mul hw).mpr hk⟩ ⟨k%width,Nat.mod_lt _ hw⟩
    dsimp only at hc
    rw [Nat.div_add_mod' k width] at hc
    exact hc
  have accumulation (k : ℕ) (hk : k ≤ 8*width) : replay s (f k) (k*10) = true := by
    induction k with
    | zero => simp [replay,f,atBlock]
    | succ k ih =>
      rw [Nat.succ_mul]
      exact append (ih (by omega)) (single k hk)
  have e : f (8*width) = t := by simp [f,atBlock,hw.ne']
  rw [← e]
  exact accumulation _ le_rfl

theorem uninterrupted : replay init seed18 100000 = true := by
  have h1 := part1.join (by decide)
  have h2 := append h1 (part2.join (by decide))
  have h3 := append h2 (part3.join (by decide))
  have h4 := append h3 (part4.join (by decide))
  have h5 := append h4 (part5.join (by decide))
  have h6 := append h5 (part6.join (by decide))
  have h7 := append h6 (part7.join (by decide))
  have h8 := append h7 (part8.join (by decide))
  have h9 := append h8 (part9.join (by decide))
  have h10 := append h9 (part10.join (by decide))
  have h11 := append h10 (part11.join (by decide))
  have h12 := append h11 (part12.join (by decide))
  have h13 := append h12 (part13.join (by decide))
  have h14 := append h13 (part14.join (by decide))
  have h15 := append h14 (part15.join (by decide))
  have h16 := append h15 (part16.join (by decide))
  have h17 := append h16 (part17.join (by decide))
  have h18 := append h17 (part18.join (by decide))
  exact h18

end GeneralizedIntervalArithmetic.XorFast
