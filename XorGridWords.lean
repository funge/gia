import XorGridBounds
import ExactSign

namespace GeneralizedIntervalArithmetic.XorGrid
open Binary64 (Word units)
open Binary64Step (value StrictNearest NearestEven ValidEven)
open GradientOptimal (neighbor nearest)

variable {p : ℕ} {w : Word} {a : I} {x : ℝ}

private theorem unit_pos : (0:ℝ) < U := by unfold U; positivity

private theorem decoded {k : ℤ} (hw : units w = some k) :
    Binary64.real w = some (value w : ℝ) ∧ (k:ℝ) = (value w:ℝ)*U := by
  cases h : Binary64.decode w with
  | none =>
    rw [Binary64.units,if_pos ((Binary64.no_value_iff w).mp h)] at hw
    contradiction
  | some q =>
    obtain ⟨j,hj,e⟩ := ExactSign.units_exact h
    have ej := Option.some.inj (hw.symm.trans hj)
    subst j
    refine ⟨by simp [Binary64.real,value,h],?_⟩
    simpa only [value,h,Option.getD_some,ExactSign.scale,U,Rat.cast_intCast,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun r : ℚ => (r:ℝ)) e

theorem grid_sound (h : onGrid p w = true) :
    Binary64.real w = some (value w : ℝ) ∧ Enc p (pt (coord p w)) (value w) := by
  unfold onGrid at h
  split at h <;> try contradiction
  rename_i k hk
  obtain ⟨hw,e⟩ := decoded hk
  have eq : (k:ℝ)*scale p = (coord p w:ℝ)*U := by exact_mod_cast of_decide_eq_true h
  have r : (value w:ℝ)*scale p = coord p w := by
    apply mul_right_cancel₀ unit_pos.ne'
    rw [← eq,e,mul_right_comm]
  exact ⟨hw,r.ge,r.le⟩

private theorem halved {g h : Word} (he : exactHalf g h = true) :
    (value h:ℝ) = 1/2*(value g:ℝ) := by
  unfold exactHalf at he
  split at he <;> try contradiction
  rename_i l r hl hr
  have eq : (l:ℝ) = 2*(r:ℝ) := by exact_mod_cast of_decide_eq_true he
  rw [(decoded hl).2,(decoded hr).2] at eq
  apply mul_right_cancel₀ unit_pos.ne'
  linarith only [eq]

private theorem adjacent (w : Word) (hx : Enc p a x) {l r : ℤ}
    (hl : units w = some l) (hr : units (neighbor true w) = some r)
    (h : l * scale p < a.1 * U ∧ a.2 * U < r * scale p) :
    GradientOptimal.Tightest ⟨w,neighbor true w⟩ {x} := by
  obtain ⟨hw,el⟩ := decoded hl
  obtain ⟨hu,er⟩ := decoded hr
  have e : (l:ℝ)*scale p < a.1*(U:ℝ) ∧ (a.2:ℝ)*U < (r:ℝ)*scale p := by
    exact_mod_cast h
  rw [el,er] at e
  have lo : (value w:ℝ) < x := by
    apply lt_of_mul_lt_mul_right _ (mul_pos unit_pos (pos p)).le
    linarith only [e.1,mul_le_mul_of_nonneg_right hx.1 unit_pos.le]
  have hi : x < (value (neighbor true w):ℝ) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos unit_pos (pos p)).le
    linarith only [e.2,mul_le_mul_of_nonneg_right hx.2 unit_pos.le]
  refine ⟨_,_,hw,hu,Set.singleton_subset_iff.mpr ⟨lo.le,hi.le⟩,?_⟩
  intro v t y z hv ht hs
  obtain ⟨hy,hz⟩ := Set.singleton_subset_iff.mp hs
  constructor
  · by_contra! hlt
    exact (not_le_of_gt hi) (le_trans (nearest (up := true) hw hv hu hlt) hy)
  · exact nearest (up := true) hw ht hu (lo.trans_le hz)

-- Unfold at function type to keep kernel conversion from evaluating
-- the proposal on an open term before it can compare the two sides.
private theorem tight_eq : tight = fun (p : ℕ) (x : I) =>
    let a := pair p x
    match units a.1,units a.2 with
    | some l,some h => decide (l * scale p < x.1 * U ∧ x.2 * U < h * scale p)
    | _,_ => false := rfl

private theorem bracket_sound (b : Word × Word) (hb : b.2 = neighbor true b.1)
    (hx : Enc p a x)
    (h : (match units b.1,units b.2 with
      | some l,some r => decide (l * scale p < a.1 * U ∧ a.2 * U < r * scale p)
      | _,_ => false) = true) :
    GradientOptimal.Tightest ⟨b.1,b.2⟩ {x} := by
  rw [hb] at h ⊢
  split at h <;> try contradiction
  rename_i l r hl hr
  exact adjacent b.1 hx hl hr (of_decide_eq_true h)

private theorem pair_consecutive (p : ℕ) (a : I) :
    (pair p a).2 = neighbor true (pair p a).1 := rfl

theorem tight_sound (hx : Enc p a x) (h : tight p a = true) :
    GradientOptimal.Tightest ⟨(pair p a).1,(pair p a).2⟩ {x} :=
  bracket_sound (pair p a) (pair_consecutive p a) hx ((congrFun (congrFun tight_eq p) a).symm.trans h)

-- Midpoint comparisons are made in integer units. The weak inequalities
-- are available only for the subtraction and only on the even side.
private theorem cell_sound {ties : Bool} (hx : Enc p a x) (h : cell p a w ties = true) :
    if ties then NearestEven x w else StrictNearest x w := by
  unfold cell at h
  split at h <;> try contradiction
  rename_i l v r hl hv hr
  obtain ⟨hw,ev⟩ := decoded hv
  obtain ⟨hd,el⟩ := decoded hl
  obtain ⟨hu,er⟩ := decoded hr
  have h₁ := mul_le_mul_of_nonneg_right hx.1 unit_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hx.2 unit_pos.le
  have hp := mul_pos unit_pos (pos p)
  dsimp only at h
  split at h
  · rename_i even
    simp only [Bool.and_eq_true,beq_iff_eq] at even
    have e : ((l:ℝ)+v)*scale p ≤ 2*a.1*(U:ℝ) ∧ 2*(a.2:ℝ)*U ≤ ((v:ℝ)+r)*scale p := by
      exact_mod_cast of_decide_eq_true h
    rw [el,ev,er] at e
    have lo : (value (neighbor false w):ℝ)+value w ≤ 2*x := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [e.1,h₁]
    have hi : 2*x ≤ (value w:ℝ)+value (neighbor true w) := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [e.2,h₂]
    rw [if_pos even.1]
    refine ⟨hw,fun t y ht ne => ⟨?_,fun _ => even.2⟩⟩
    rcases lt_or_gt_of_ne ne with hy | hy
    · have he : y ≤ (value (neighbor false w):ℝ) := nearest hw ht hd hy
      apply le_trans _ (le_abs_self (x-y))
      rw [abs_le]
      constructor <;> linarith only [hy,he,lo]
    · have he : (value (neighbor true w):ℝ) ≤ y := nearest hw ht hu hy
      apply le_trans _ (neg_le_abs (x-y))
      rw [abs_le]
      constructor <;> linarith only [hy,he,hi]
  · have e : ((l:ℝ)+v)*scale p < 2*a.1*(U:ℝ) ∧ 2*(a.2:ℝ)*U < ((v:ℝ)+r)*scale p := by
      exact_mod_cast of_decide_eq_true h
    rw [el,ev,er] at e
    have lo : (value (neighbor false w):ℝ)+value w < 2*x := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [e.1,h₁]
    have hi : 2*x < (value w:ℝ)+value (neighbor true w) := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith only [e.2,h₂]
    have hs : StrictNearest x w := by
      refine ⟨hw,?_⟩
      intro t y ht ne
      rcases lt_or_gt_of_ne ne with hy | hy
      · have he : y ≤ (value (neighbor false w):ℝ) := nearest hw ht hd hy
        apply lt_of_lt_of_le _ (le_abs_self (x-y))
        rw [abs_lt]
        constructor <;> linarith only [hy,he,lo]
      · have he : (value (neighbor true w):ℝ) ≤ y := nearest hw ht hu hy
        apply lt_of_lt_of_le _ (neg_le_abs (x-y))
        rw [abs_lt]
        constructor <;> linarith only [hy,he,hi]
    split
    · exact ⟨hw,fun t y ht ne => ⟨(hs.2 t y ht ne).le,fun eq => ((hs.2 t y ht ne).ne eq).elim⟩⟩
    · exact hs

theorem valid_sound (hx : Enc p a x) (h : valid p w a = true) :
    ValidEven (value w) x (trace p w a) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw,hg⟩,he⟩,hs⟩,hu⟩ := h
  obtain ⟨dw,ew⟩ := grid_sound hw
  obtain ⟨ds,es⟩ := grid_sound hs
  have eq := halved he
  have hu' : NearestEven ((value w:ℝ) - value (trace p w a).scaled) (trace p w a).updated :=
    cell_sound (ties := true) (minus ew es) hu
  rw [eq] at ds hu'
  refine ⟨⟨dw,?_⟩,cell_sound (ties := false) hx hg,ds,hu'⟩
  intro t y _ ne
  change |(value w:ℝ)-value w| < _
  rw [sub_self,abs_zero]
  exact abs_pos.mpr (sub_ne_zero.mpr ne.symm)

end GeneralizedIntervalArithmetic.XorGrid
