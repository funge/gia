import GradientProduct
import AdaptiveCellCertification

namespace GeneralizedIntervalArithmetic.GradientRefinement
open GradientWidth GradientProduct

/-- At depth d use a shared parameter on each of the 2^d closed cells.
Recompute the curvature correction after restriction. -/
def frontier (a b : QAffine) : ℕ → ParameterCell → QInterval
  | 0, C => ((a.reparam C).productBounds (b.reparam C)).hull
  | d+1, C => (frontier a b d C.lowerHalf).hull (frontier a b d C.upperHalf)

theorem frontier_sound (a b : QAffine) (d : ℕ) (C : ParameterCell)
    {t : ℝ} (ht : C.interval.Contains t) :
    (frontier a b d C).Contains (value a b t) := by
  induction d generalizing C with
  | zero =>
    obtain ⟨s, hs, rfl⟩ := parameter_map_onto C ht
    unfold value
    rw [← affine_reparam_value, ← affine_reparam_value]
    exact linear_hull_encloses hs (affine_product_encloses _ _ hs)
  | succ d ih =>
    apply hull_encloses
    exact ((split_cover C.interval t).mp ht).imp (ih C.lowerHalf) (ih C.upperHalf)

/-- Use the independent interval product as the baseline. Keep previous
information on every pass. Disjoint candidates are unreachable for sound bounds. -/
def refine (a b : QAffine) : ℕ → QInterval
  | 0 => (LinearInterval.exact a).hull.mul (LinearInterval.exact b).hull
  | d+1 =>
    let I := refine a b d
    (I.intersect (frontier a b d .unit)).getD I

private theorem common {I J : QInterval} {z : ℝ} (hi : I.Contains z) (hj : J.Contains z) :
    ∃ K, I.intersect J = some K := by
  cases h : I.intersect J with
  | some K => exact ⟨K, rfl⟩
  | none => exact False.elim ((intersect_none_iff I J).mp h ⟨z, hi, hj⟩)

theorem sound (a b : QAffine) (d : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (refine a b d).Contains (value a b t) := by
  induction d with
  | zero =>
    exact mul_encloses (linear_hull_encloses ht ((linear_exact_contains a t _).mpr rfl))
      (linear_hull_encloses ht ((linear_exact_contains b t _).mpr rfl))
  | succ d ih =>
    have h := frontier_sound a b d .unit (t := t)
      (by simpa [ParameterCell.unit, QInterval.Contains] using ht)
    obtain ⟨K, hk⟩ := common ih h
    rw [refine, hk]
    exact (intersect_contains_iff hk _).mpr ⟨ih, h⟩

theorem nested (a b : QAffine) (d : ℕ) :
    Inside (refine a b (d+1)) (refine a b d) ∧
    Inside (refine a b (d+1)) (frontier a b d .unit) := by
  have hi := sound a b d 0 (by norm_num)
  have hj := frontier_sound a b d .unit (t := 0) (by norm_num [ParameterCell.unit, QInterval.Contains])
  obtain ⟨K, hk⟩ := common hi hj
  rw [refine, hk]
  unfold QInterval.intersect at hk
  split at hk <;> try contradiction
  cases hk
  exact ⟨⟨le_max_left _ _, min_le_left _ _⟩, ⟨le_max_right _ _, min_le_right _ _⟩⟩

theorem width_step (a b : QAffine) (d : ℕ) :
    width (refine a b (d+1)) ≤ width (refine a b d) :=
  width_mono (nested a b d).1

/-- In parameter space each halving divides the curvature by four. -/
def error (a b : QAffine) (C : ParameterCell) (d : ℕ) :=
  |a.curvature b| * (C.interval.hi - C.interval.lo)^2 / 4^(d+1)

private theorem edge (a b : QAffine) (C : ParameterCell) (s : ℚ)
    (hs : s ∈ Set.Icc (0:ℚ) 1) :
    (range a b).lo ≤ (a.reparam C).valueRat s * (b.reparam C).valueRat s ∧
    (a.reparam C).valueRat s * (b.reparam C).valueRat s ≤ (range a b).hi := by
  have h := encloses a b (C.map s) (parameter_map_unit C
    ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩)
  unfold value at h
  rw [← affine_reparam_value, ← affine_reparam_value,
      ← affine_valueRat_cast, ← affine_valueRat_cast, ← Rat.cast_mul] at h
  exact ⟨Rat.cast_le.mp h.1, Rat.cast_le.mp h.2⟩

private theorem curvature (a b : QAffine) (C : ParameterCell) :
    |(a.reparam C).curvature (b.reparam C)| / 4 = error a b C 0 := by
  have eq : (a.reparam C).curvature (b.reparam C) =
      a.curvature b * (C.interval.hi - C.interval.lo)^2 := by
    simp only [QAffine.curvature, QAffine.reparam]
    ring
  rw [eq, abs_mul, abs_of_nonneg (sq_nonneg (C.interval.hi - C.interval.lo))]
  simp [error]

theorem frontier_gap (a b : QAffine) (d : ℕ) (C : ParameterCell) :
    (range a b).lo - error a b C d ≤ (frontier a b d C).lo ∧
    (frontier a b d C).hi ≤ (range a b).hi + error a b C d := by
  induction d generalizing C with
  | zero =>
    have hl := edge a b C 0 (by norm_num)
    have hu := edge a b C 1 (by norm_num)
    simp only [QAffine.valueRat, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hl hu
    let c := (a.reparam C).curvature (b.reparam C)
    have hm : max c 0 ≤ |c| := max_le (le_abs_self _) (abs_nonneg _)
    have hn : -|c| ≤ min c 0 := le_min (neg_abs_le _) (neg_nonpos.mpr (abs_nonneg _))
    rw [← curvature]
    simp only [frontier, LinearInterval.hull, QAffine.productBounds, le_min_iff, max_le_iff]
    dsimp [c] at hm hn
    constructor <;> constructor <;> linarith
  | succ d ih =>
    have l := ih C.lowerHalf
    have r := ih C.upperHalf
    have el : error a b C.lowerHalf d = error a b C (d+1) := by
      simp only [error, ParameterCell.lowerHalf, QInterval.lowerHalf, QInterval.midpoint,
        pow_succ]
      ring
    have er : error a b C.upperHalf d = error a b C (d+1) := by
      simp only [error, ParameterCell.upperHalf, QInterval.upperHalf, QInterval.midpoint,
        pow_succ]
      ring
    rw [el] at l
    rw [er] at r
    exact ⟨le_min l.1 r.1, max_le l.2 r.2⟩

/-- The accepted endpoint errors above the true range have a geometric
bound. This concerns exact rational cells before conversion to a finite format. -/
theorem endpoint_gap (a b : QAffine) (d : ℕ) :
    let A := range a b
    let R := refine a b (d+1)
    Inside A R ∧ A.lo - R.lo ≤ |a.curvature b| / 4^(d+1) ∧
      R.hi - A.hi ≤ |a.curvature b| / 4^(d+1) := by
  have h := frontier_gap a b d .unit
  simp only [error, ParameterCell.unit, sub_zero, one_pow, mul_one] at h
  have hn := (nested a b d).2
  refine ⟨(exact_range a b).least (sound a b (d+1)), ?_, ?_⟩
  · exact sub_le_comm.mp (h.1.trans hn.1)
  · exact sub_le_iff_le_add'.mpr (hn.2.trans h.2)

end GeneralizedIntervalArithmetic.GradientRefinement
