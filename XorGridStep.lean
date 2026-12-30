import XorGridWords
import XorGridBatch

namespace GeneralizedIntervalArithmetic.XorGrid
open SigmoidXorBatch (X Y θ)
open SigmoidXorStep (read L Tight LossWords)
open Binary64Step (value ValidEven)
open SigmoidBatch (grad)
open SigmoidBackprop (Params)

def seven {α : Type} (m : Five α) : Fin 7 → α := ![m.d,m.d,m.w,m.w,m.b,m.v,m.c]

def words (s : State) := seven s.2

noncomputable def stored (s : State) : Params ℝ 2 1 :=
  SigmoidGradient.real (SigmoidXorTraining.params (words s))

def updates (s : State) := seven (zip (trace wordBits) s.2 (wordBatch s).2)

def fits (s : State) := all (map (onGrid wordBits) s.2)

variable {s : State}

theorem initial_rounding (i : Fin 7) : Binary64Step.StrictNearest (read θ i) (words start i) := by
  have eq : words start i = SigmoidXorTraining.start i := by fin_cases i <;> decide +kernel
  rw [eq]
  exact SigmoidXorTraining.initial_rounding i

private theorem old_fits (h : check s = true) : fits s = true := by
  simp only [check,all,zip,valid,Bool.and_eq_true] at h
  simp only [fits,all,map,Bool.and_eq_true]
  obtain ⟨⟨⟨⟨d,w⟩,b⟩,v⟩,c⟩ := h.1.1.1.1.1
  exact ⟨⟨⟨⟨d.1.1.1.1,w.1.1.1.1⟩,b.1.1.1.1⟩,v.1.1.1.1⟩,c.1.1.1.1⟩

theorem storage_at {p : ℕ} (h : all (map (onGrid p) s.2) = true) :
    Covers p (map (fun w => pt (coord p w)) s.2) (stored s) := by
  simp only [map,all,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨d,w⟩,b⟩,v⟩,c⟩ := h
  refine ⟨?_,?_,(grid_sound b).2,(grid_sound v).2,(grid_sound c).2⟩
  · intro i
    fin_cases i <;> exact (grid_sound d).2
  · intro i
    fin_cases i <;> exact (grid_sound w).2

theorem storage (h : fits s = true) :
    Covers wordBits (map (fun w => pt (coord wordBits w)) s.2) (stored s) :=
  storage_at h

-- Every word including the initial and final words is decoded as finite.
theorem arithmetic (h : check s = true) (i : Fin 7) :
    (updates s i).initial = words s i ∧ (updates s i).updated = words (next s) i ∧
    ValidEven (read (stored s) i) (read (grad .sum X Y (stored s)) i) (updates s i) := by
  obtain ⟨d,w,b,v,c⟩ := (batch_sound (storage (old_fits h))).2
  simp only [check,all,zip,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd,hw⟩,hb⟩,hv⟩,hc⟩ := h.1.1.1.1.1
  fin_cases i <;> refine ⟨rfl,rfl,?_⟩
  · exact valid_sound (d 0) hd
  · exact valid_sound (d 1) hd
  · exact valid_sound (w 0) hw
  · exact valid_sound (w 1) hw
  · exact valid_sound b hb
  · exact valid_sound v hv
  · exact valid_sound c hc

def report (p : ℕ) (a b : I) : LossWords := (pair p a,pair p b,pair p (sub a b))

theorem descent {p : ℕ} {a b : I} {x y : ℝ} (ha : Enc p a x) (hb : Enc p b y)
    (h : losses p a b = true) : y < x ∧ Tight (report p a b) x y := by
  simp only [losses,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨lt,l⟩,r⟩,d⟩ := h
  refine ⟨?_,tight_sound ha l,tight_sound hb r,tight_sound (minus ha hb) d⟩
  apply lt_of_mul_lt_mul_right _ (pos p).le
  exact lt_of_le_of_lt hb.2 (lt_of_lt_of_le (by exact_mod_cast lt) ha.1)

private theorem gap {a b : I} {x y : ℝ} (ha : Enc realBits a x) (hb : Enc wordBits b y)
    (h : close a b = true) : |x-y| < 5/10^17 := by
  simp only [close,decide_eq_true_eq] at h
  have h₁ : ((a.2:ℝ)*scale wordBits-b.1*scale realBits)*10^17 <
      5*(scale realBits:ℝ)*scale wordBits := by exact_mod_cast h.1
  have h₂ : ((b.2:ℝ)*scale realBits-a.1*scale wordBits)*10^17 <
      5*(scale realBits:ℝ)*scale wordBits := by exact_mod_cast h.2
  rw [abs_lt]
  have hp := mul_pos (pos realBits) (pos wordBits)
  constructor <;> apply lt_of_mul_lt_mul_right _ hp.le
  · linarith only [h₂,mul_le_mul_of_nonneg_right ha.1 (pos wordBits).le,
      mul_le_mul_of_nonneg_right hb.2 (pos realBits).le]
  · linarith only [h₁,mul_le_mul_of_nonneg_right ha.2 (pos wordBits).le,
      mul_le_mul_of_nonneg_right hb.1 (pos realBits).le]

def realReport (s t : State) := report realBits (realBatch s).1 (realBatch t).1
def wordReport (s t : State) := report wordBits (wordBatch s).1 (wordBatch t).1

theorem stored_loss (h : fits s = true) : Enc wordBits (wordBatch s).1 (L (stored s)) :=
  (batch_sound (storage h)).1

theorem scores {q : Params ℝ 2 1} (hq : Covers realBits s.1 q) (h : check s = true) :
    let r := SigmoidStep.step (1/2) .sum X Y q
    let t := next s
    (L r < L q ∧ Tight (realReport s t) (L q) (L r)) ∧
    (L (stored t) < L (stored s) ∧ Tight (wordReport s t) (L (stored s)) (L (stored t))) ∧
    |L q - L (stored s)| < 5/10^17 ∧ |L r - L (stored t)| < 5/10^17 := by
  have c := stored_loss (old_fits h)
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,ht⟩,hr⟩,hw⟩,h₁⟩,h₂⟩ := h
  have a := (batch_sound hq).1
  have b := (batch_sound (advance_sound hq)).1
  have d := stored_loss (s := next s) ht
  exact ⟨descent a b hr,descent c d hw,gap a c h₁,gap b d h₂⟩

end GeneralizedIntervalArithmetic.XorGrid
