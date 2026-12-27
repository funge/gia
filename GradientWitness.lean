import GradientWitnessProgram
import GradientZonotope
import GradientInterior

namespace GeneralizedIntervalArithmetic.GradientWitness
open GradientZonotope
open LinearModelInference (predict)

variable {n : ℕ} {l h x : Vec n}

/-- The three possible parameters on a support segment. The last case
requires genuine curvature and a strictly interior stationary point. -/
def Parameter (a b u v t : ℝ) : Prop :=
  t = 0 ∨ t = 1 ∨ (u*v ≠ 0 ∧ t ∈ Set.Ioo (0:ℝ) 1 ∧ t = -(a*v+b*u)/(2*(u*v)))

/-- With sign +1 this improves toward a maximum, with -1 toward a minimum. -/
theorem improve_line (a b u v sign t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, Parameter a b u v s ∧
      sign*((a+t*u)*(b+t*v)) ≤ sign*((a+s*u)*(b+s*v)) := by
  let f := fun z => sign*((a+z*u)*(b+z*v))
  rcases le_or_gt 0 (sign*(u*v)) with hp | hn
  · have hc : f t ≤ (1-t)*f 0 + t*f 1 := by
      rw [← sub_nonneg]
      convert mul_nonneg hp (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) using 1
      unfold f
      ring
    rcases le_total (f 0) (f 1) with he | he
    · refine ⟨1,⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl rfl),hc.trans ?_⟩
      change _ ≤ f 1
      nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)]
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,Or.inl rfl,hc.trans ?_⟩
      change _ ≤ f 0
      nlinarith [mul_le_mul_of_nonneg_left he ht.1]
  have nz : u*v ≠ 0 := fun hz => by rw [hz,mul_zero] at hn; exact lt_irrefl _ hn
  let r := -(a*v+b*u)/(2*(u*v))
  let s := max 0 (min 1 r)
  refine ⟨s,⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_,?_⟩
  · rcases le_or_gt r 0 with hr | hr
    · exact Or.inl (max_eq_left ((min_le_right _ _).trans hr))
    rcases le_or_gt 1 r with hh | hh
    · exact Or.inr (Or.inl (by simp [s,min_eq_left hh]))
    rw [show s = r by simp [s,min_eq_right hh.le,hr.le]]
    exact Or.inr (Or.inr ⟨nz,⟨hr,hh⟩,rfl⟩)
  · have hr : r * (2*(u*v)) = -(a*v+b*u) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero nz)
    have diff : f t - f s = sign*(u*v)*((t-r)^2-(s-r)^2) := by
      unfold f
      linear_combination sign*(t-s) * hr
    exact sub_nonpos.mp (diff.trans_le (mul_nonpos_of_nonpos_of_nonneg hn.le
      (sub_nonneg.mpr (GradientProduct.clamp_sq r t ht))))

private theorem along (w v u : Vec n) (c t : ℝ) :
    predict u c (path l h w v t) = predict u c (endpoint l h w v false) +
      t*(predict u c (endpoint l h w v true) - predict u c (endpoint l h w v false)) := by
  simp only [path,predict,IntervalDotProduct.dot,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (u _) (1-t),mul_left_comm (u _) t,← Finset.mul_sum]
  ring

private theorem inside (w v : Vec n) (hl : ∀ j, l j ≤ h j)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : path l h w v t ∈ Set.Icc l h := by
  have he (g : Bool) (j) : endpoint l h w v g j ∈ Set.Icc (l j) (h j) :=
    (GradientZonotope.best (hl j)).1
  have hs := sub_nonneg.mpr ht.2
  constructor
  · intro j
    unfold path
    nlinarith [mul_le_mul_of_nonneg_left (he false j).1 hs,
      mul_le_mul_of_nonneg_left (he true j).1 ht.1]
  · intro j
    unfold path
    nlinarith [mul_le_mul_of_nonneg_left (he false j).2 hs,
      mul_le_mul_of_nonneg_left (he true j).2 ht.1]

/-- Include a signed corner when B is constant, even in dimension zero. -/
def Normal (u v w : Vec n) : Prop :=
  ∃ upper, ((∀ j, v j = 0) ∧ w = fun j => side upper (u j)) ∨
    ∃ i, v i ≠ 0 ∧ w = fun j => side upper (u j - u i / v i * v j)

private theorem locate (u v : Vec n) (c d : ℝ) (upper : Bool)
    (hx : ∀ j, x j ∈ Set.Icc (l j) (h j)) :
    ∃ w y, Normal u v w ∧ OnSegment l h w v y ∧ predict v d y = predict v d x ∧
      side upper (predict u c x) ≤ side upper (predict u c y) := by
  by_cases hv : ∃ i, v i ≠ 0
  · obtain ⟨i,y,hi,_,he,ha,hs⟩ := boundary_segment u v c d upper hx hv
    exact ⟨_,y,⟨upper,Or.inr ⟨i,hi,rfl⟩⟩,hs,he,ha⟩
  push_neg at hv
  let w := fun j => side upper (u j)
  let y := endpoint l h w v false
  refine ⟨w,y,⟨upper,Or.inl ⟨hv,rfl⟩⟩,⟨0,⟨le_rfl,zero_le_one⟩,by funext j; simp [path,y]⟩,
    by simp [predict,IntervalDotProduct.dot,hv],?_⟩
  have hb (j) : w j * x j ≤ w j * y j :=
    (GradientZonotope.best (w := w j) (v := -v j) ((hx j).1.trans (hx j).2)).2 _ (hx j)
  have hm := Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j
  cases upper <;> simp [w,side,predict,IntervalDotProduct.dot] at hm ⊢ <;> linarith

/-- A concrete input from the two support endpoints or their stationary
interpolant. No enumeration of the corners of the original box. -/
def IsCandidate (l h u v : Vec n) (c d : ℝ) (y : Vec n) : Prop :=
  ∃ w t, Normal u v w ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ y = path l h w v t ∧
    let L := endpoint l h w v false
    let H := endpoint l h w v true
    let a := predict u c L
    let b := predict v d L
    Parameter a b (predict u c H - a) (predict v d H - b) t

theorem recover (u v : Vec n) (c d sign : ℝ) (hx : x ∈ Set.Icc l h) :
    ∃ y ∈ Set.Icc l h, IsCandidate l h u v c d y ∧
      sign * (predict u c x * predict v d x) ≤ sign * (predict u c y * predict v d y) := by
  let upper := decide (0 ≤ sign * predict v d x)
  have hbox (j) : x j ∈ Set.Icc (l j) (h j) := ⟨hx.1 j,hx.2 j⟩
  obtain ⟨w,y,hw,⟨t,ht,rfl⟩,he,ha⟩ := locate u v c d upper hbox
  let L := endpoint l h w v false
  let H := endpoint l h w v true
  obtain ⟨s,hs,hp,hm⟩ := improve_line (predict u c L) (predict v d L)
    (predict u c H - predict u c L) (predict v d H - predict v d L) sign t ht
  refine ⟨_,inside w v (fun i => (hx.1 i).trans (hx.2 i)) hs,⟨w,s,hw,hs,rfl,hp⟩,?_⟩
  have improve : sign * (predict u c x * predict v d x) ≤
      sign * (predict u c (path l h w v t) * predict v d (path l h w v t)) := by
    rw [he,mul_left_comm,mul_left_comm sign (predict u c (path l h w v t))]
    by_cases hh : 0 ≤ sign * predict v d x
    · simp [side,upper,hh] at ha
      exact mul_le_mul_of_nonneg_right ha hh
    · simp [side,upper,hh] at ha
      exact mul_le_mul_of_nonpos_right ha (le_of_not_ge hh)
  apply improve.trans
  rw [along w v u c t,along w v v d t,along w v u c s,along w v v d s]
  exact hm

/-- Taking sign +1 or -1 recovers an actual global maximum or minimum
among the proposed real inputs, including a constant second factor. -/
theorem attains (u v : Vec n) (c d sign : ℝ) (hl : l ≤ h) :
    ∃ y ∈ Set.Icc l h, IsCandidate l h u v c d y ∧
      ∀ x ∈ Set.Icc l h, sign * (predict u c x * predict v d x) ≤
        sign * (predict u c y * predict v d y) := by
  have hc : Continuous fun x => sign * (predict u c x * predict v d x) := by
    unfold predict IntervalDotProduct.dot
    fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hl) hc.continuousOn
  obtain ⟨y,hy,hw,hxy⟩ := recover u v c d sign hx
  exact ⟨y,hy,hw,fun _ hz => (hm hz).trans hxy⟩

end GeneralizedIntervalArithmetic.GradientWitness
