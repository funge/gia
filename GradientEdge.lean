import GradientBox

namespace GeneralizedIntervalArithmetic.GradientEdge

open GradientLine ReluTwoHidden
open ReluBackprop (mask)
open ReluNetworkInference (relu)

variable {n h k : ℕ}
abbrev Point (n : ℕ) := Fin n → ℝ

section Geometry

variable {lo hi x : Point n}

def box (lo hi : Point n) : Set (Point n) :=
  {x | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}

noncomputable def free (lo hi x : Point n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ lo i ∧ x i ≠ hi i

noncomputable def step (x d : Point n) (t : ℝ) : Point n := fun i => x i + t * d i

/-- Move until some coordinate hits an endpoint. Coordinates already on
the boundary stay fixed, so the dimension of the containing face drops. -/
private theorem advance (hx : x ∈ box lo hi) (d : Point n)
    (hd : ∀ i, d i ≠ 0 → i ∈ free lo hi x) (hne : ∃ i, d i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ step x d t ∈ box lo hi ∧
      (free lo hi (step x d t)).card < (free lo hi x).card := by
  let S := Finset.univ.filter fun i => d i ≠ 0
  let time := fun i => if 0 < d i then (hi i - x i) / d i else (x i - lo i) / (-d i)
  have mem (i) : i ∈ S ↔ d i ≠ 0 := by simp [S]
  obtain ⟨i, hi'⟩ := hne
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image time ⟨i, (mem i).mpr hi'⟩
  have nz := (mem j).mp hj
  obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp (hd j nz)).2
  have hp : 0 < time j := by
    unfold time
    split
    · exact div_pos (sub_pos.mpr ((hx j).2.lt_of_ne hu)) (by assumption)
    · exact div_pos (sub_pos.mpr ((hx j).1.lt_of_ne (Ne.symm hl)))
        (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) nz))
  refine ⟨time j, hp, ?_, Finset.card_lt_card ?_⟩
  · intro a
    rcases lt_trichotomy (d a) 0 with ha | ha | ha
    · have ht := hmin a ((mem a).mpr ha.ne)
      rw [show time a = _ from if_neg (not_lt.mpr ha.le)] at ht
      have h := (le_div_iff₀ (neg_pos.mpr ha)).mp ht
      unfold step
      constructor <;> linarith [(hx a).2, mul_nonpos_of_nonneg_of_nonpos hp.le ha.le]
    · simpa [step, ha] using hx a
    · have ht := hmin a ((mem a).mpr ha.ne')
      rw [show time a = _ from if_pos ha] at ht
      have h := (le_div_iff₀ ha).mp ht
      unfold step
      constructor <;> linarith [(hx a).1, mul_nonneg hp.le ha.le]
  · have sub : free lo hi (step x d (time j)) ⊆ free lo hi x := by
      intro a ha
      by_cases h : d a = 0
      · simpa [free, step, h] using ha
      · exact hd a h
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨j,hd j nz,?_⟩
    intro hm
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hm).2
    by_cases h : 0 < d j
    · apply b
      simp [step, time, h, div_mul_cancel₀ _ nz]
    · apply a
      simp only [step, time, if_neg h]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ nz]
      ring

/-- With two free coordinates, at least one nonzero direction preserves
the first affine factor, including when its slope vanishes. -/
private theorem tangent (s : Point n) (hc : 1 < (free lo hi x).card) :
    ∃ d : Point n, (∀ i, d i ≠ 0 → i ∈ free lo hi x) ∧
      (∃ i, d i ≠ 0) ∧ ∑ i, s i * d i = 0 := by
  obtain ⟨i,hi',j,hj,hij⟩ := Finset.one_lt_card.mp hc
  by_cases hz : s i = 0
  · refine ⟨fun a => if a = i then 1 else 0, ?_, ⟨i, by simp⟩, ?_⟩
    · intro a ha
      by_cases h : a = i
      · exact h.symm ▸ hi'
      · simp [h] at ha
    · simp [mul_ite, hz]
  · refine ⟨fun a => (if a = i then s j else 0) - (if a = j then s i else 0),
      ?_, ⟨j, by simp [Ne.symm hij, hz]⟩, ?_⟩
    · intro a ha
      by_cases h : a = i
      · exact h.symm ▸ hi'
      by_cases g : a = j
      · exact g.symm ▸ hj
      simp [h,g] at ha
    · simp [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]

/-- A difference formula on the box avoids assumptions on the function
outside the region where the activation masks are fixed. -/
def AffineOn (lo hi : Point n) (f : Point n → ℝ) : Prop :=
  ∃ s : Point n, ∀ x ∈ box lo hi, ∀ y ∈ box lo hi,
    f x - f y = ∑ i, s i * (x i - y i)

private theorem along {f : Point n → ℝ} {s : Point n}
    (hf : ∀ x ∈ box lo hi, ∀ y ∈ box lo hi, f x - f y = ∑ i, s i * (x i - y i))
    (hx : x ∈ box lo hi) {d : Point n} {t : ℝ} (ht : step x d t ∈ box lo hi) :
    f (step x d t) = f x + t * ∑ i, s i * d i := by
  rw [← sub_eq_iff_eq_add', hf _ ht _ hx]
  simp [step, Finset.mul_sum, mul_left_comm]

def OnEdge (lo hi x : Point n) := x ∈ box lo hi ∧ (free lo hi x).card ≤ 1

/-- Each product value is bracketed by two values on edges. The two
edges need not coincide. A vertex also counts as a degenerate edge. -/
theorem edge_between {a b : Point n → ℝ} (ha : AffineOn lo hi a) (hb : AffineOn lo hi b)
    (hx : x ∈ box lo hi) :
    ∃ y z, OnEdge lo hi y ∧ OnEdge lo hi z ∧ a x * b x ∈ Set.Icc (a y * b y) (a z * b z) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨r,hr⟩ := hb
  suffices ∀ m : ℕ, ∀ y ∈ box lo hi, (free lo hi y).card ≤ m →
      ∃ p q, OnEdge lo hi p ∧ OnEdge lo hi q ∧ a y * b y ∈ Set.Icc (a p * b p) (a q * b q) from
    this _ x hx le_rfl
  intro m
  induction m with
  | zero => exact fun y hy h => ⟨y,y,⟨hy,by omega⟩,⟨hy,by omega⟩,le_rfl,le_rfl⟩
  | succ m ih =>
    intro y hy h
    by_cases hc : (free lo hi y).card ≤ 1
    · exact ⟨y,y,⟨hy,hc⟩,⟨hy,hc⟩,le_rfl,le_rfl⟩
    obtain ⟨d,hd,hn,hz⟩ := tangent s (lt_of_not_ge hc)
    obtain ⟨t,ht,hy',ht'⟩ := advance hy d hd hn
    obtain ⟨v,hv,hy'',hv'⟩ := advance hy (fun i => -d i)
      (fun i hi => hd i (neg_ne_zero.mp hi)) (hn.imp fun _ hi => neg_ne_zero.mpr hi)
    obtain ⟨p,q,hp,hq,h₁⟩ := ih _ hy' (by omega)
    obtain ⟨u,w,hu,hw,h₂⟩ := ih _ hy'' (by omega)
    rw [along hs hy hy', along hr hy hy', hz, mul_zero, add_zero] at h₁
    rw [along hs hy hy'', along hr hy hy''] at h₂
    simp only [mul_neg, Finset.sum_neg_distrib, hz, neg_zero, mul_zero, add_zero] at h₂
    rcases le_total 0 (a y * ∑ i, r i * d i) with h' | h'
    · refine ⟨u,q,hu,hq,?_,?_⟩
      · nlinarith [h₂.1, mul_nonneg hv.le h']
      · nlinarith [h₁.2, mul_nonneg ht.le h']
    · refine ⟨p,w,hp,hw,?_,?_⟩
      · nlinarith [h₁.1, mul_nonpos_of_nonneg_of_nonpos ht.le h']
      · nlinarith [h₂.2, mul_nonpos_of_nonneg_of_nonpos hv.le h']

end Geometry

section Network
variable {lo hi : Point n} {p : Params n h k} {g : Fin h → ℝ} {r : Fin k → ℝ}

private theorem constant (c : ℝ) : AffineOn lo hi (fun _ => c) :=
  ⟨fun _ => 0, fun _ _ _ _ => by simp⟩

private theorem coord (i : Fin n) : AffineOn lo hi (fun x => x i) :=
  ⟨fun j => if j = i then 1 else 0, fun _ _ _ _ => by simp [ite_mul]⟩

private theorem times {a : Point n → ℝ} (ha : AffineOn lo hi a) (c : ℝ) :
    AffineOn lo hi (fun x => c * a x) := by
  obtain ⟨s,hs⟩ := ha
  exact ⟨fun i => c * s i, fun x hx y hy => by
    simp only [← mul_sub, hs x hx y hy, Finset.mul_sum, mul_assoc]⟩

private theorem layer (w : Fin h → ℝ) (bias : ℝ) (f : Point n → Fin h → ℝ)
    (hf : ∀ j, AffineOn lo hi (fun x => f x j)) :
    AffineOn lo hi (fun x => LinearModelInference.predict w bias (f x)) := by
  choose s hs using hf
  refine ⟨fun i => ∑ j, w j * s j i, ?_⟩
  intro x hx y hy
  simp only [LinearModelInference.predict, IntervalDotProduct.dot, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, ← mul_sub]
  simp only [fun j => hs j x hx y hy, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem activation {f : Point n → ℝ} (hf : AffineOn lo hi f)
    {m : ℝ} (hm : ∀ x ∈ box lo hi, mask (f x) = m) :
    AffineOn lo hi (fun x => relu (f x)) := by
  have eq (x) (hx : x ∈ box lo hi) : relu (f x) = m * f x := by
    rw [← hm x hx]
    by_cases h : 0 < f x
    · simp [mask, relu, h, max_eq_right h.le]
    · simp [mask, relu, h, max_eq_left (not_lt.mp h)]
  obtain ⟨s,hs⟩ := times hf m
  exact ⟨s, fun x hx y hy => by dsimp only; rw [eq x hx, eq y hy]; exact hs x hx y hy⟩

private theorem first (j : Fin h) :
    AffineOn lo hi (fun x => firstPreactivation p x j) :=
  layer (p.1.1 j) (p.1.2 j) id coord

private theorem second (h₁ : ∀ x ∈ box lo hi, ∀ j, mask (firstPreactivation p x j) = g j)
    (l : Fin k) : AffineOn lo hi (fun x => secondPreactivation p x l) :=
  layer (p.2.1 l) (p.2.2.1 l) (firstActivation p)
    (fun j => activation (first j) (fun x hx => h₁ x hx j))

private theorem sign {f : Point n → ℝ} (hf : AffineOn lo hi f) {m : ℝ}
    (he : ∀ y, OnEdge lo hi y → f y ≠ 0 ∧ mask (f y) = m)
    (x) (hx : x ∈ box lo hi) : f x ≠ 0 ∧ mask (f x) = m := by
  obtain ⟨y,z,hy,hz,h⟩ := edge_between hf (constant 1) hx
  simp only [mul_one, Set.mem_Icc] at h
  obtain ⟨ny,my⟩ := he y hy
  obtain ⟨nz,mz⟩ := he z hz
  by_cases l : 0 < f y
  · have a := l.trans_le h.1
    exact ⟨a.ne',by simpa [mask,l,a] using my⟩
  · have u : ¬0 < f z := by
      intro u
      simp [mask,l,u] at my mz
      exact zero_ne_one (my.trans mz.symm)
    have a := lt_of_le_of_lt h.2 ((le_of_not_gt u).lt_of_ne nz)
    exact ⟨a.ne,by simpa [mask,l,not_lt.mpr a.le] using my⟩

def Strict (p : Params n h k) (g : Fin h → ℝ) (r : Fin k → ℝ) (x : Point n) : Prop :=
  (∀ j, firstPreactivation p x j ≠ 0 ∧ mask (firstPreactivation p x j) = g j) ∧
  (∀ l, secondPreactivation p x l ≠ 0 ∧ mask (secondPreactivation p x l) = r l)

/-- First extend the strict masks of the first layer. Only then do the
second preactivations become affine on the full box. -/
theorem strict_box (he : ∀ y, OnEdge lo hi y → Strict p g r y) :
    ∀ x ∈ box lo hi, Strict p g r x := by
  have h₁ := fun j => sign (first (p := p) j) (fun y hy => (he y hy).1 j)
  exact fun x hx => ⟨fun j => h₁ j x hx, fun l =>
    sign (second (fun y hy j => (h₁ j y hy).2) l) (fun y hy => (he y hy).2 l) x hx⟩

/-- All six blocks have a common residual factor. The other factor can
be a constant, a scaled input, or a scaled activation. -/
theorem factors (hs : ∀ x ∈ box lo hi, Strict p g r x) (t : ℝ) (q : Coord n h k) :
    AffineOn lo hi (fun x => predict p x - t) ∧
    ∃ b, AffineOn lo hi b ∧ ∀ x ∈ box lo hi,
      q.get (gradient p x t) = (predict p x - t) * b x := by
  have h₁ := fun x hx j => ((hs x hx).1 j).2
  have h₂ := fun x hx l => ((hs x hx).2 l).2
  have masks (x) (hx : x ∈ box lo hi) : GradientBox.Masks p g r x :=
    ⟨h₁ x hx,h₂ x hx⟩
  refine ⟨⟨GradientBox.sensitivity p g r,fun x hx y hy => ?_⟩,?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact GradientBox.predict_difference (masks x hx) (masks y hy)
  let d := fun j => (∑ l, p.2.2.2.1 l * r l * p.2.1 l j) * g j
  have db (x) (hx : x ∈ box lo hi) (j) :
      firstDelta p x t j = (predict p x - t) * d j := by
    simp only [firstDelta_eq, h₁ x hx, h₂ x hx, d, mul_assoc, ← Finset.mul_sum]
  cases q with
  | weight₁ j i =>
    refine ⟨_,times (coord i) (d j),fun x hx => ?_⟩
    change firstDelta p x t j * x i = _
    rw [db x hx, mul_assoc]
  | bias₁ j => exact ⟨_,constant (d j),fun x hx => db x hx j⟩
  | weight₂ l j =>
    refine ⟨_,times (activation (first j) (fun x hx => h₁ x hx j)) (p.2.2.2.1 l * r l),
      fun x hx => ?_⟩
    change (predict p x - t) * p.2.2.2.1 l * mask (secondPreactivation p x l) *
      firstActivation p x j = _
    rw [h₂ x hx, mul_assoc, mul_assoc, mul_assoc]
    rfl
  | bias₂ l =>
    refine ⟨_,constant (p.2.2.2.1 l * r l),fun x hx => ?_⟩
    change (predict p x - t) * p.2.2.2.1 l * mask (secondPreactivation p x l) = _
    rw [h₂ x hx, mul_assoc]
  | output l =>
    exact ⟨_,activation (second h₁ l) (fun x hx => h₂ x hx l),fun x _ => rfl⟩
  | bias => exact ⟨_,constant 1,fun x _ => (mul_one _).symm⟩

end Network
end GeneralizedIntervalArithmetic.GradientEdge
