import XorLongBatch

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid
open SigmoidXorBatch (X Y θ)
open SigmoidXorStep (read L Tight)
open Binary64Step (ValidEven)
open SigmoidBatch (grad)
open SigmoidBackprop (Params)

def updates (s : State) := seven (zip (trace Q) s.2 (wb s).2)
def fits (s : State) := all (map (onGrid Q) s.2)

variable {s : State}

theorem initial_rounding (i : Fin 7) : Binary64Step.StrictNearest (read θ i) (words init i) := by
  have eq : words init i = SigmoidXorTraining.start i := by fin_cases i <;> decide +kernel
  rw [eq]
  exact SigmoidXorTraining.initial_rounding i

theorem old_fits (h : chk s = true) : fits s = true := by
  simp only [chk,all,zip,valid,Bool.and_eq_true] at h
  simp only [fits,all,map,Bool.and_eq_true]
  obtain ⟨⟨⟨⟨d,w⟩,b⟩,v⟩,c⟩ := h.1.1.1.1.1
  exact ⟨⟨⟨⟨d.1.1.1.1,w.1.1.1.1⟩,b.1.1.1.1⟩,v.1.1.1.1⟩,c.1.1.1.1⟩

theorem stored_box (h : fits s = true) :
    Covers Q (map (fun w => pt (coord Q w)) s.2) (stored s) := by
  rw [coord_eq]
  unfold fits at h
  rw [onGrid_eq] at h
  exact storage_at h

theorem stored_loss (h : fits s = true) : Enc Q (wb s).1 (L (stored s)) :=
  (batch (stored_box h)).1

private theorem valid_sound {w : Word} {g : I} {d : ℝ} (hg : Enc Q g d)
    (h : valid Q w g = true) : ValidEven (Binary64Step.value w) d (trace Q w g) := by
  rw [valid_eq] at h
  rw [trace_eq]
  exact XorGrid.valid_sound hg h

theorem arithmetic (h : chk s = true) (i : Fin 7) :
    (updates s i).initial = words s i ∧ (updates s i).updated = words (adv s) i ∧
    ValidEven (read (stored s) i) (read (grad .sum X Y (stored s)) i) (updates s i) := by
  obtain ⟨d,w,b,v,c⟩ := (batch (stored_box (old_fits h))).2
  simp only [chk,all,zip,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd,hw⟩,hb⟩,hv⟩,hc⟩ := h.1.1.1.1.1
  fin_cases i <;> refine ⟨rfl,rfl,?_⟩
  · exact valid_sound (d 0) hd
  · exact valid_sound (d 1) hd
  · exact valid_sound (w 0) hw
  · exact valid_sound (w 1) hw
  · exact valid_sound b hb
  · exact valid_sound v hv
  · exact valid_sound c hc

private theorem gap {a b : I} {x y : ℝ} (ha : Enc Q a x) (hb : Enc Q b y)
    (h : near a b = true) : |x-y| < 5/10^17 := by
  have e : max ((a.2:ℝ)-b.1) ((b.2:ℝ)-a.1)*10^17 < 5*(scale Q:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_right _ (pos Q).le
  · linarith only [e,ha.1,hb.2,le_max_right ((a.2:ℝ)-b.1) ((b.2:ℝ)-a.1)]
  · linarith only [e,ha.2,hb.1,le_max_left ((a.2:ℝ)-b.1) ((b.2:ℝ)-a.1)]

def realReport (s t : State) := report Q (shrink (rb s).1) (shrink (rb t).1)
def wordReport (s t : State) := report Q (wb s).1 (wb t).1

theorem scores {q : Params ℝ 2 1} (hq : Covers P s.1 q) (h : chk s = true) :
    let r := SigmoidStep.step (1/2) .sum X Y q
    let t := adv s
    (L r < L q ∧ Tight (realReport s t) (L q) (L r)) ∧
    (L (stored t) < L (stored s) ∧ Tight (wordReport s t) (L (stored s)) (L (stored t))) ∧
    |L q - L (stored s)| < 5/10^17 ∧ |L r - L (stored t)| < 5/10^17 := by
  have c := stored_loss (old_fits h)
  simp only [chk,Bool.and_eq_true,losses_eq] at h
  obtain ⟨⟨⟨⟨⟨_,ht⟩,hr⟩,hw⟩,h₁⟩,h₂⟩ := h
  have a := shrink_sound (batch hq).1
  have b := shrink_sound (batch (update hq)).1
  have d := stored_loss (s := adv s) ht
  exact ⟨descent a b hr,descent c d hw,gap a c h₁,gap b d h₂⟩

end GeneralizedIntervalArithmetic.XorFast
