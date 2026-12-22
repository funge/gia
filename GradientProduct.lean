import GradientWidth
import LinearMultiplication
import QuotientDomains

namespace GeneralizedIntervalArithmetic.GradientProduct
open GradientWidth

/-- A product of affine factors evaluated at the same parameter. -/
noncomputable def value (a b : QAffine) (t : ℝ) := a.value t * b.value t

def vertex (a b : QAffine) : ℚ :=
  let p := a.productChord b
  (p.atZero - p.atOne + a.curvature b) / (2 * a.curvature b)

def candidate (a b : QAffine) : ℚ := max 0 (min 1 (vertex a b))

def range (a b : QAffine) : QInterval :=
  (LinearInterval.exact (a.productChord b)).hull.hull
    (.point (a.valueRat (candidate a b) * b.valueRat (candidate a b)))

private theorem clamp_sq (r t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (max 0 (min 1 r) - r)^2 ≤ (t - r)^2 := by
  rcases le_total r 0 with h | h
  · rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 h]
  rcases le_total r 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h, sub_self]
    norm_num
    exact sq_nonneg _
  · rw [min_eq_left h', max_eq_right zero_le_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h')]

private theorem difference (a b : QAffine) (t s : ℝ) (hc : a.curvature b ≠ 0) :
    value a b t - value a b s = (a.curvature b : ℝ) *
      ((t - vertex a b)^2 - (s - vertex a b)^2) := by
  unfold value
  rw [affine_product_identity, affine_product_identity]
  have hn : (a.curvature b : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [vertex, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_ofNat, QAffine.value]
  field_simp
  ring

theorem encloses (a b : QAffine) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (range a b).Contains (value a b t) := by
  have chord := linear_hull_encloses ht
    ((linear_exact_contains (a.productChord b) t _).mpr rfl)
  have hc := hull_encloses (J := QInterval.point
    (a.valueRat (candidate a b) * b.valueRat (candidate a b))) (Or.inl chord)
  have hv : (range a b).Contains (value a b (candidate a b)) := by
    apply hull_encloses
    right
    simp [QInterval.point, QInterval.Contains, affine_valueRat_cast, value]
  have hid : value a b t = (a.productChord b).value t - (a.curvature b : ℝ) * (t*(1-t)) :=
    affine_product_identity a b t
  by_cases hz : a.curvature b = 0
  · rw [hid, hz, Rat.cast_zero, zero_mul, sub_zero]
    exact hc
  have near : ((candidate a b : ℝ) - vertex a b)^2 ≤ (t - vertex a b)^2 := by
    simpa [candidate] using clamp_sq (vertex a b) t ht
  have diff := difference a b t (candidate a b) hz
  have bubble := (parameter_bubble_bounds ht).1
  rcases le_total 0 (a.curvature b : ℝ) with h | h
  · exact ⟨hv.1.trans (sub_nonneg.mp (diff.symm ▸ mul_nonneg h (sub_nonneg.mpr near))),
      (hid.trans_le (sub_le_self _ (mul_nonneg h bubble))).trans hc.2⟩
  · exact ⟨hc.1.trans (((le_sub_self_iff _).mpr (mul_nonpos_of_nonpos_of_nonneg h bubble)).trans_eq
      hid.symm), (sub_nonpos.mp (diff.symm ▸ mul_nonpos_of_nonpos_of_nonneg h
        (sub_nonneg.mpr near))).trans hv.2⟩

/-- Endpoints and the clamped stationary point suffice, including linear and
constant products. No sampling assumption is needed. -/
theorem exact_range (a b : QAffine) : Exact (Set.Icc (0:ℝ) 1) (value a b) (range a b) := by
  let S := fun q : ℚ => ∃ t ∈ Set.Icc (0:ℝ) 1, value a b t = q
  have h0 : S (a.productChord b).atZero :=
    ⟨0, by norm_num, by simp [value, QAffine.value, QAffine.productChord]⟩
  have h1 : S (a.productChord b).atOne :=
    ⟨1, by norm_num, by simp [value, QAffine.value, QAffine.productChord]⟩
  have hv : S (a.valueRat (candidate a b) * b.valueRat (candidate a b)) := by
    refine ⟨candidate a b, ?_, by simp [value, affine_valueRat_cast]⟩
    simp [candidate]
  have mn {x y : ℚ} (hx : S x) (hy : S y) : S (min x y) :=
    (le_total x y).elim (fun h => (min_eq_left h).symm ▸ hx) (fun h => (min_eq_right h).symm ▸ hy)
  have mx {x y : ℚ} (hx : S x) (hy : S y) : S (max x y) :=
    (le_total x y).elim (fun h => (max_eq_right h).symm ▸ hy) (fun h => (max_eq_left h).symm ▸ hx)
  exact ⟨encloses a b, mn (mn h0 h1) hv, mx (mx h0 h1) hv⟩

end GeneralizedIntervalArithmetic.GradientProduct
