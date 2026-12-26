import GradientQuadratic

namespace GeneralizedIntervalArithmetic.GradientZonotope
open LinearModelInference (predict)

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Coordinatewise maximizers of a supporting linear functional. -/
def Supports (l h w y : Vec n) : Prop :=
  ∀ j, y j ∈ Set.Icc (l j) (h j) ∧
    ∀ t ∈ Set.Icc (l j) (h j), w j * t ≤ w j * y j

noncomputable def tip (l h w v : ℝ) :=
  if 0 < w ∨ (w = 0 ∧ 0 < v) then h else l

theorem best {l h w v : ℝ} (hl : l ≤ h) :
    tip l h w v ∈ Set.Icc l h ∧ ∀ t ∈ Set.Icc l h, w*t ≤ w*tip l h w v := by
  unfold tip
  split
  · rename_i hw
    exact ⟨⟨hl,le_rfl⟩,fun _ ht => mul_le_mul_of_nonneg_left ht.2
      (hw.elim le_of_lt fun h => h.1.ge)⟩
  · rename_i hw
    exact ⟨⟨le_rfl,hl⟩,fun _ ht => mul_le_mul_of_nonpos_left ht.1
      (le_of_not_gt fun h => hw (.inl h))⟩

theorem exists_support (l h w : Vec n) (hl : ∀ j, l j ≤ h j) :
    ∃ y, Supports l h w y :=
  ⟨fun j => tip (l j) (h j) (w j) 0,fun j => best (hl j)⟩

private theorem high {l h w v t r : ℝ} (ht : t ∈ Set.Icc l h)
    (hr : v ≠ 0 → r ≤ w/v) :
    v*t ≤ v*tip l h (w-r*v) v := by
  rcases lt_trichotomy v 0 with h | h | h
  · have hn := sub_nonpos.mpr ((le_div_iff_of_neg h).mp (hr h.ne))
    rw [tip,if_neg (fun hh => hh.elim (not_lt.mpr hn) fun hv => (not_lt.mpr h.le) hv.2)]
    exact mul_le_mul_of_nonpos_left ht.1 h.le
  · simp [h]
  · have hp := sub_nonneg.mpr ((le_div_iff₀ h).mp (hr h.ne'))
    rw [tip,if_pos (hp.lt_or_eq.imp id fun he => ⟨he.symm,h⟩)]
    exact mul_le_mul_of_nonneg_left ht.2 h.le

private theorem low {l h w v t r : ℝ} (ht : t ∈ Set.Icc l h)
    (hr : v ≠ 0 → w/v ≤ r) :
    v*tip l h (w-r*v) (-v) ≤ v*t := by
  rcases lt_trichotomy v 0 with h | h | h
  · have hp := sub_nonneg.mpr ((div_le_iff_of_neg h).mp (hr h.ne))
    rw [tip,if_pos (hp.lt_or_eq.imp id fun he => ⟨he.symm,neg_pos.mpr h⟩)]
    exact mul_le_mul_of_nonpos_left ht.2 h.le
  · simp [h]
  · have hn := sub_nonpos.mpr ((div_le_iff₀ h).mp (hr h.ne'))
    rw [tip,if_neg (fun hh => hh.elim (not_lt.mpr hn) fun hv => (not_lt.mpr (neg_nonpos.mpr h.le)) hv.2)]
    exact mul_le_mul_of_nonneg_left ht.1 h.le

variable {l h x : Vec n}

/-- Ties in the support functional are resolved in opposite B directions. -/
noncomputable def endpoint (l h w v : Vec n) (high : Bool) : Vec n :=
  fun j => tip (l j) (h j) (w j) (if high then v j else -v j)

noncomputable def path (l h w v : Vec n) (t : ℝ) : Vec n :=
  fun j => (1-t)*endpoint l h w v false j + t*endpoint l h w v true j

def OnSegment (l h w v y : Vec n) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, y = path l h w v t

/-- In the plane (B,A), intersect the vertical line B = B(x) with the
upper boundary. A supporting slope is one of the generator ratios.
Tied generators move together between the two ends of the support face. -/
theorem support_segment (u v : Vec n) (d : ℝ) (hx : ∀ j, x j ∈ Set.Icc (l j) (h j))
    (hv : ∃ j, v j ≠ 0) :
    ∃ i y, v i ≠ 0 ∧ Supports l h (fun j => u j - u i / v i * v j) y ∧
      predict v d y = predict v d x ∧
      OnSegment l h (fun j => u j - u i / v i * v j) v y := by
  classical
  let S := Finset.univ.filter fun i => v i ≠ 0
  have mem (i) : i ∈ S ↔ v i ≠ 0 := by simp [S]
  have ne : S.Nonempty := hv.imp fun i => (mem i).mpr
  let r := fun i => u i / v i
  let w := fun i j => u j - r i * v j
  let L := fun i j => tip (l j) (h j) (w i j) (-v j)
  let H := fun i j => tip (l j) (h j) (w i j) (v j)
  have hL (i) : Supports l h (w i) (L i) := fun j => best ((hx j).1.trans (hx j).2)
  have hH (i) : Supports l h (w i) (H i) := fun j => best ((hx j).1.trans (hx j).2)
  have mono (a b : Vec n) (hab : ∀ j, v j * a j ≤ v j * b j) :
      predict v d a ≤ predict v d b :=
    add_le_add (Finset.sum_le_sum fun j _ => hab j) le_rfl
  let T := S.filter fun i => predict v d x ≤ predict v d (H i)
  have nt : T.Nonempty := by
    obtain ⟨i,hi,hm⟩ := S.exists_min_image r ne
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,mono _ _ fun j => high (hx j) (fun hn => hm j ((mem j).mpr hn))⟩⟩
  obtain ⟨i,hi,hm⟩ := T.exists_max_image r nt
  obtain ⟨his,hxH⟩ := Finset.mem_filter.mp hi
  have hLx : predict v d (L i) ≤ predict v d x := by
    let U := S.filter fun j => r i < r j
    by_cases hu : U.Nonempty
    · obtain ⟨k,hk,hmin⟩ := U.exists_min_image r hu
      obtain ⟨hks,hik⟩ := Finset.mem_filter.mp hk
      have hlt : predict v d (H k) < predict v d x :=
        lt_of_not_ge fun hh => (not_le_of_gt hik) (hm k (Finset.mem_filter.mpr ⟨hks,hh⟩))
      refine le_trans ?_ hlt.le
      apply mono
      intro j
      by_cases hj : v j ≠ 0 ∧ r i < r j
      · exact high (hL i j).1 (fun _ =>
          hmin j (Finset.mem_filter.mpr ⟨(mem j).mpr hj.1,hj.2⟩))
      · exact low (hH k j).1 (fun hn => le_of_not_gt fun hg => hj ⟨hn,hg⟩)
    · apply mono
      exact fun j => low (hx j) (fun hn => le_of_not_gt fun hg =>
        hu ⟨j,Finset.mem_filter.mpr ⟨(mem j).mpr hn,hg⟩⟩)
  obtain ⟨p,q,hp,hq,hs,he⟩ := (Convex.mem_Icc (hLx.trans hxH)).mp ⟨hLx,hxH⟩
  refine ⟨i,fun j => p*L i j + q*H i j,(mem i).mp his,?_,?_,?_⟩
  · intro j
    have mix (a b c : ℝ) (ha : a ≤ b) (hb : a ≤ c) : a ≤ p*b + q*c := by
      calc
        a = p*a + q*a := by rw [← add_mul,hs,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hb hq)
    refine ⟨⟨mix _ _ _ (hL i j).1.1 (hH i j).1.1,?_⟩,?_⟩
    · calc
        _ ≤ p*h j + q*h j := add_le_add (mul_le_mul_of_nonneg_left (hL i j).1.2 hp)
          (mul_le_mul_of_nonneg_left (hH i j).1.2 hq)
        _ = _ := by rw [← add_mul,hs,one_mul]
    · intro t ht
      change w i j * t ≤ w i j * (p * L i j + q * H i j)
      rw [mul_add,mul_left_comm (w i j) p,mul_left_comm (w i j) q]
      exact mix _ _ _ ((hL i j).2 t ht) ((hH i j).2 t ht)
  · rw [← he]
    simp only [predict,IntervalDotProduct.dot,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
      smul_eq_mul]
    simp_rw [mul_left_comm (v _) p, mul_left_comm (v _) q]
    linear_combination -d * hs

  · refine ⟨q,⟨hq,by linarith⟩,?_⟩
    rw [show p = 1-q by linarith]
    rfl

theorem support (u v : Vec n) (d : ℝ) (hx : ∀ j, x j ∈ Set.Icc (l j) (h j))
    (hv : ∃ j, v j ≠ 0) :
    ∃ i y, v i ≠ 0 ∧ Supports l h (fun j => u j - u i / v i * v j) y ∧
      predict v d y = predict v d x := by
  obtain ⟨i,y,hi,hy,he,_⟩ := support_segment u v d hx hv
  exact ⟨i,y,hi,hy,he⟩

noncomputable def side (upper : Bool) (a : ℝ) := if upper then a else -a

/-- At fixed B, support A from either side. No sign assumption on B. -/
theorem boundary_segment (u v : Vec n) (c d : ℝ) (upper : Bool)
    (hx : ∀ j, x j ∈ Set.Icc (l j) (h j)) (hv : ∃ j, v j ≠ 0) :
    ∃ i y, v i ≠ 0 ∧ Supports l h (fun j => side upper (u j - u i / v i * v j)) y ∧
      predict v d y = predict v d x ∧ side upper (predict u c x) ≤ side upper (predict u c y) ∧
      OnSegment l h (fun j => side upper (u j - u i / v i * v j)) v y := by
  obtain ⟨i,y,hi,hs,he,ht⟩ := support_segment (fun j => side upper (u j)) v d hx hv
  have seg : OnSegment l h (fun j => side upper (u j - u i / v i * v j)) v y := by
    cases upper <;> simpa [side,neg_div,neg_mul,sub_eq_add_neg,add_comm] using ht
  refine ⟨i,y,hi,?_,he,?_,seg⟩
  · cases upper <;> simpa [side,neg_div,neg_mul,sub_eq_add_neg,add_comm] using hs
  have hm := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hs j).2 _ (hx j)
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at hm
  have eq := add_right_cancel (show IntervalDotProduct.dot v y + d =
      IntervalDotProduct.dot v x + d from he)
  unfold IntervalDotProduct.dot at eq
  rw [eq] at hm
  have hl := (sub_le_sub_iff_right _).mp hm
  cases upper <;> simp [side,predict,IntervalDotProduct.dot] at hl ⊢ <;> linarith

theorem boundary (u v : Vec n) (c d : ℝ) (upper : Bool)
    (hx : ∀ j, x j ∈ Set.Icc (l j) (h j)) (hv : ∃ j, v j ≠ 0) :
    ∃ i y, v i ≠ 0 ∧ Supports l h (fun j => side upper (u j - u i / v i * v j)) y ∧
      predict v d y = predict v d x ∧ side upper (predict u c x) ≤ side upper (predict u c y) := by
  obtain ⟨i,y,hi,hy,he,ha,_⟩ := boundary_segment u v c d upper hx hv
  exact ⟨i,y,hi,hy,he,ha⟩

end GeneralizedIntervalArithmetic.GradientZonotope
