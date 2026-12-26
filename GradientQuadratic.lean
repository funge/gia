import GradientQuadraticProgram
import GradientJoint

namespace GeneralizedIntervalArithmetic.GradientQuadratic
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientJoint GradientLine
open HardwareIntervalOps (OpSound)
open LinearModelInference (predict)
open AdaptiveGradient (region)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {n h k : ℕ}
  {divide : Divide F Id} {X : Box F n} {x : Fin n → ℝ}
  {A B : Form F n} {a b u v t : ℝ} {P Q U V T R : Bounds F}

private theorem singleton {w : F} (h : decode w = some t) :
    Contains decode (point w) t := ⟨_,_,h,h,le_rfl,le_rfl⟩

private theorem between (ha : Contains decode R a) (hb : Contains decode R b)
    (lo : a ≤ t) (hi : t ≤ b) : Contains decode R t := by
  obtain ⟨l,r,hl,hr,h⟩ := ha
  obtain ⟨l',r',hl',hr',h'⟩ := hb
  cases Option.some.inj (hr.symm.trans hr')
  exact ⟨_,_,hl,hr,h.1.trans lo,hi.trans h'.2⟩

/-- A chord bounds one side of the range and the unconstrained vertex
bounds the other, even if the stationary input lies outside the interval.
In the flat case both sides follow from the chord. -/
theorem chord_vertex {l r : ℝ} (ht : t ∈ Set.Icc l r)
    (hl : Contains decode R ((a + u*l)*(b + v*l)))
    (hr : Contains decode R ((a + u*r)*(b + v*r)))
    (hv : u*v ≠ 0 → Contains decode R (-((1/2 * (u*b-v*a))^2) / (u*v))) :
    Contains decode R ((a + u*t)*(b + v*t)) := by
  obtain ⟨p,q,hp,hq,hpq,he⟩ := (Convex.mem_Icc (ht.1.trans ht.2)).mp ht
  have hc := HardwareAffine.bounds_convex hp hq hpq hl hr
  let y := (a + u*t)*(b + v*t)
  let z := p*((a + u*l)*(b + v*l)) + q*((a + u*r)*(b + v*r))
  have chord : z - y = u*v*((t-l)*(r-t)) := by
    unfold z y
    linear_combination (a*b - u*v*l*r) * hpq + (a*v + b*u + u*v*(l+r)) * he
  have pos := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  by_cases h : u*v = 0
  · rw [h,zero_mul,sub_eq_zero] at chord
    change Contains decode R y
    rw [← chord]
    exact hc
  let m := -((1/2 * (u*b-v*a))^2) / (u*v)
  have lower : 0 ≤ (y-m)*(u*v) := by
    unfold m
    rw [sub_mul,div_mul_cancel₀ _ h]
    convert sq_nonneg (1/2 * (u*b + v*a) + u*v*t) using 1
    simp only [y]
    ring
  rcases lt_or_gt_of_ne h with hn | hn
  · have up : y ≤ m := sub_nonpos.mp (nonpos_of_mul_nonneg_left lower hn)
    exact between hc (hv h) (sub_nonpos.mp (chord.le.trans
      (mul_nonpos_of_nonpos_of_nonneg hn.le pos))) up
  · have low : m ≤ y := sub_nonneg.mp (nonneg_of_mul_nonneg_left lower hn)
    exact between (hv h) hc low (sub_nonneg.mp ((mul_nonneg hn.le pos).trans chord.ge))

private theorem endpoint_sound (s : Valid decode e)
    (ha : Contains decode P a) (hb : Contains decode Q b)
    (hu : Contains decode U u) (hv : Contains decode V v)
    {w : F} (ht : decode w = some t) (hr : endpoint e P Q U V w = some R) :
    Contains decode R ((a + u*t)*(b + v*t)) := by
  simp only [endpoint,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i p hp
  split at hr <;> try contradiction
  rename_i q hq
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i H hH
  exact s.ops.mul _ _ _ _ _ hr
    (s.ops.add _ _ _ _ _ hL ha (s.ops.mul _ _ _ _ _ hp hu (singleton ht)))
    (s.ops.add _ _ _ _ _ hH hb (s.ops.mul _ _ _ _ _ hq hv (singleton ht)))

theorem parabola_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (ha : Contains decode P a) (hb : Contains decode Q b)
    (hu : Contains decode U u) (hv : Contains decode V v)
    (ht : Contains decode T t) (hr : parabola e divide P Q U V T = some R) :
    Contains decode R ((a + u*t)*(b + v*t)) := by
  obtain ⟨l,r,hl,hh,h⟩ := ht
  simp only [parabola,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i H hH
  have ends := DirectedRefinement.join s.ops (endpoint_sound s ha hb hu hv hl hL)
    (endpoint_sound s ha hb hu hv hh hH)
  split at hr <;> try contradiction
  rename_i C hC
  have curv := s.ops.mul _ _ _ _ _ hC hu hv
  split at hr
  · rename_i hz
    cases Option.some.inj hr
    exact chord_vertex h ends.1 ends.2 (fun hn => (hn (zeroBound_sound s curv hz)).elim)
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  rename_i p hp
  split at hr <;> try contradiction
  rename_i q hq
  split at hr <;> try contradiction
  rename_i D hD
  split at hr <;> try contradiction
  rename_i M hM
  split at hr <;> try contradiction
  rename_i S hS
  split at hr <;> try contradiction
  rename_i N hN
  split at hr <;> try contradiction
  rename_i J hJ
  cases Option.some.inj hr
  have hd := s.ops.sub _ _ _ _ _ hD (s.ops.mul _ _ _ _ _ hp hu hb)
    (s.ops.mul _ _ _ _ _ hq hv ha)
  have hm := s.ops.mul _ _ _ _ _ hM s.ops.half hd
  obtain ⟨i,j,hi,hj,lo,up⟩ := s.ops.mul _ _ _ _ _ hS hm hm
  have hs : Contains decode (⟨e.mx e.zero S.lo,S.hi⟩ : Bounds F) ((1/2*(u*b-v*a))^2) := by
    rw [sq]
    exact ⟨_,_,s.ops.mx _ _ _ _ s.zero hi,hj,max_le (mul_self_nonneg _) lo,up⟩
  have hn := s.ops.sub _ _ _ _ _ hN (singleton s.zero) hs
  simp only [zero_sub] at hn
  have vertex := sd _ _ _ _ _ hJ hn curv
  have left := DirectedRefinement.join s.ops ends.1 vertex
  exact chord_vertex h left.1 (DirectedRefinement.join s.ops ends.2 vertex).1 (fun _ => left.2)

/-- The coefficient witnesses chosen at the original input can be
evaluated elsewhere without choosing new coefficients on each face. -/
private def Coeff (decode : F → Option ℝ) (A : Form F n) (w : Fin n → ℝ) (c : ℝ) :=
  (∀ i, Contains decode (A.coeff i) (w i)) ∧ Contains decode A.offset c

variable {w z : Fin n → ℝ} {c d : ℝ}

private theorem Coeff.rep (h : Coeff decode A w c) (y : Fin n → ℝ) :
    Represents decode y A (predict w c y) := ⟨w,c,h.1,h.2,rfl⟩

private theorem restore (i : Fin n) :
    predict w c x = predict w c (fun j => if j = i then 0 else x j) + w i * x i := by
  suffices predict w c x - predict w c (fun j => if j = i then 0 else x j) = w i * x i by
    exact (sub_eq_iff_eq_add'.mp this)
  simp only [predict, IntervalDotProduct.dot,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,
    ← mul_sub,sub_ite,sub_zero,sub_self,mul_ite,mul_zero]
  simp

private theorem slice_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hx : x ∈ domain decode X) (ha : Coeff decode A w c) (hb : Coeff decode B z d)
    (hr : slice e divide X A B = some R) :
    Contains decode R (predict w c x * predict z d x) := by
  simp only [slice,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i i _
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i H hH
  let y := fun j => if j = i then 0 else x j
  have hy : y ∈ domain decode (fun j => if j = i then point e.zero else X j) := by
    intro j
    simp only [y]
    split <;> first | exact singleton s.zero | exact hx j
  rw [restore (w := w) (c := c) i,restore (w := z) (c := d) i]
  exact parabola_sound s sd (range_sound s hy (ha.rep y) hL)
    (range_sound s hy (hb.rep y) hH) (ha.1 i) (hb.1 i) (hx i) hr

private theorem face_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hx : x ∈ domain decode X) (ha : Coeff decode A w c) (hb : Coeff decode B z d)
    (hr : faceBound e divide X A B = some R) :
    Contains decode R (predict w c x * predict z d x) := by
  simp only [faceBound,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i H hH
  split at hr <;> try contradiction
  rename_i M hM
  cases Option.some.inj hr
  have hm := s.ops.mul _ _ _ _ _ hM (range_sound s hx (ha.rep x) hL)
    (range_sound s hx (hb.rep x) hH)
  exact (retain_sound (o := slice e divide X A B) s (keep hm)
    (fun _ h => slice_sound s sd hx ha hb h)).1

private def Compatible : Direction → ℝ → Prop
  | .increasing, r => 0 ≤ r
  | .decreasing, r => r ≤ 0
  | .free, _ => True

private theorem direction_sound (s : Valid decode e)
    (ha : Contains decode P a) (hb : Contains decode Q b)
    (hu : Contains decode U u) (hv : Contains decode V v) {g : Direction}
    (hr : direction e P Q U V = some g) : Compatible g (u*b + v*a) := by
  simp only [direction,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i p hp
  split at hr <;> try contradiction
  rename_i q hq
  split at hr <;> try contradiction
  rename_i D hD
  obtain ⟨l,r,hl,hh,lo,hi⟩ := s.ops.add _ _ _ _ _ hD
    (s.ops.mul _ _ _ _ _ hp hu hb) (s.ops.mul _ _ _ _ _ hq hv ha)
  split at hr
  · rename_i h
    cases Option.some.inj hr
    have hn : ¬l < 0 := fun h' => by simp [(s.lt _ _ _ _ hl s.zero).mpr h'] at h
    exact (le_of_not_gt hn).trans lo
  split at hr
  · rename_i h
    cases Option.some.inj hr
    have hn : ¬0 < r := fun h' => by simp [(s.lt _ _ _ _ s.zero hh).mpr h'] at h
    exact hi.trans (le_of_not_gt hn)
  cases Option.some.inj hr
  trivial

private theorem pins (ht : Contains decode T t) (g : Direction) :
    ∃ l r, Contains decode T l ∧ Contains decode T r ∧
      Contains decode (faces T g).1 l ∧ Contains decode (faces T g).2 r ∧
      ∀ u, Compatible g u → 0 ≤ u*(t-l) ∧ 0 ≤ u*(r-t) := by
  obtain ⟨l,r,hl,hr,lo,hi⟩ := ht
  have a : Contains decode T l := ⟨_,_,hl,hr,le_rfl,lo.trans hi⟩
  have b : Contains decode T r := ⟨_,_,hl,hr,lo.trans hi,le_rfl⟩
  cases g
  · exact ⟨_,_,a,b,singleton hl,singleton hr,fun _ h =>
      ⟨mul_nonneg h (sub_nonneg.mpr lo),mul_nonneg h (sub_nonneg.mpr hi)⟩⟩
  · exact ⟨_,_,b,a,singleton hr,singleton hl,fun _ h =>
      ⟨mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hi),
       mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr lo)⟩⟩
  · have h : Contains decode T t := ⟨_,_,hl,hr,lo,hi⟩
    exact ⟨_,_,h,h,h,h,by simp⟩

/-- An exact finite difference permits simultaneous endpoint choices
even when the two affine factors vary in opposite directions. -/
theorem difference (w z x y : Fin n → ℝ) (c d : ℝ) :
    predict w c x * predict z d x - predict w c y * predict z d y =
      ∑ i, (w i * predict z d x + z i * predict w c y) * (x i - y i) := by
  have diff (v : Fin n → ℝ) (b : ℝ) :
      predict v b x - predict v b y = ∑ i, v i * (x i - y i) := by
    simp [predict,IntervalDotProduct.dot,mul_sub,Finset.sum_sub_distrib]
  calc
    _ = predict z d x * (predict w c x - predict w c y) +
        predict w c y * (predict z d x - predict z d y) := by ring
    _ = _ := by
      rw [diff w c,diff z d,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring

theorem enclose_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hx : x ∈ domain decode X) (ha : Represents decode x A a) (hb : Represents decode x B b)
    (hr : enclose e divide X A B = some R) : Contains decode R (a*b) := by
  obtain ⟨w,c,hw,hc,rfl⟩ := ha
  obtain ⟨z,d,hz,hd,rfl⟩ := hb
  have hA : Coeff decode A w c := ⟨hw,hc⟩
  have hB : Coeff decode B z d := ⟨hz,hd⟩
  simp only [enclose,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P hP
  split at hr <;> try contradiction
  rename_i Q hQ
  split at hr <;> try contradiction
  rename_i D hD
  split at hr
  · exact slice_sound s sd hx hA hB hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i H hH
  cases Option.some.inj hr
  choose y t h using fun i => pins (hx i) (D i)
  have comp (i) (p q : Fin n → ℝ) (hp : p ∈ domain decode X) (hq : q ∈ domain decode X) :
      Compatible (D i) (w i * predict z d p + z i * predict w c q) :=
    direction_sound s (range_sound s hq (hA.rep q) hP) (range_sound s hp (hB.rep p) hQ)
      (hw i) (hz i) (DirectedRelu.collect_sound hD i)
  obtain ⟨l,_,hl,_,lo,_⟩ := face_sound (x := y) s sd (fun i => (h i).2.2.1) hA hB hL
  obtain ⟨_,r,_,hr,_,hi⟩ := face_sound (x := t) s sd (fun i => (h i).2.2.2.1) hA hB hH
  refine ⟨l,r,hl,hr,lo.trans ?_,le_trans ?_ hi⟩
  · rw [← sub_nonneg,difference]
    exact Finset.sum_nonneg fun i _ =>
      ((h i).2.2.2.2 _ (comp i x y hx (fun j => (h j).1))).1
  · rw [← sub_nonneg,difference]
    exact Finset.sum_nonneg fun i _ =>
      ((h i).2.2.2.2 _ (comp i t x (fun j => (h j).2.1) hx)).2

private theorem tighten_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hx : x ∈ domain decode X) {f : Entry F n} (hp : Contains decode P a)
    (hf : GradientJoint.Value decode x f a) (hr : tighten e divide X P f = some R) :
    Better decode a P R := by
  simp only [tighten,Bind.bind,Pure.pure] at hr
  split at hr
  case h_2 => cases Option.some.inj hr; exact keep hp
  rename_i B hB
  simp only [GradientJoint.Value,hB] at hf
  obtain ⟨y,z,hy,hz,rfl⟩ := hf
  split at hr
  · cases Option.some.inj hr
    exact retain_sound s (keep hp) (fun _ h => enclose_sound s sd hx hy hz h)
  · cases Option.some.inj hr
    exact keep hp

open ReluTwoHidden (loss pairing gradient)
variable {pick : Box F n → Option (Fin n)}
    {W : Fin h → Fin n → F} {bias : Fin h → F} {Y : Fin k → Fin h → F}
    {offset vout : Fin k → F} {out target : F} {p : ReluTwoHidden.Params n h k}

/-- Every successful joint enclosure survives the optional quadratic
pass. Inclusion compares the same node before either policy can stop. -/
theorem improves (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (m : GradientAffine.Model decode p t W bias Y offset vout out target)
    {G : Coord n h k → Bounds F}
    (hr : GradientJoint.evaluate e pick W bias Y offset vout out target X = some G)
    (hx : x ∈ domain decode X) :
    ∃ R, evaluate e divide pick W bias Y offset vout out target X = some R ∧
      ∀ q, Contains decode (R q) (q.get (gradient p x t)) ∧
        region decode (R q) ⊆ region decode (G q) := by
  have hg := (GradientJoint.evaluate_sound (pick := pick) s m X G hr x hx).2
  simp only [evaluate,GradientJoint.evaluate,evaluateWith,Bind.bind,Pure.pure] at hr ⊢
  split at hr <;> try contradiction
  rename_i P hP
  split at hr
  case isFalse =>
    rename_i h
    rw [if_neg h]
    cases Option.some.inj hr
    exact ⟨_,rfl,fun q => keep (hg q)⟩
  rename_i h
  rw [if_pos h]
  split at hr
  case h_2 =>
    rename_i _ hn
    cases Option.some.inj hr
    exact ⟨_,rfl,fun q => keep (hg q)⟩
  rename_i E hE
  cases Option.some.inj hr
  have he := entries_sound s m hx hE
  refine ⟨_,rfl,?_⟩
  exact mapEntries_sound (step := fun q => tighten e divide X (improve e X P E q) (E q)) hg
    (fun q _ => tighten_sound s sd hx (hg q) (he q))

theorem evaluate_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (m : GradientAffine.Model decode p t W bias Y offset vout out target) :
    EvalSound decode (fun x => HasFDerivAt (loss x t) (pairing (gradient p x t)) p)
      (fun x (q : Coord n h k) => q.get (gradient p x t))
      (evaluate e divide pick W bias Y offset vout out target) := by
  intro X R hr x hx
  cases hj : GradientJoint.evaluate e pick W bias Y offset vout out target X with
  | none =>
    simp only [GradientJoint.evaluate,evaluateWith,Bind.bind,Pure.pure] at hj
    split at hj
    · split at hj
      · split at hj <;> contradiction
      · contradiction
    · rename_i _ h
      simp [evaluate,evaluateWith,Bind.bind,Pure.pure,h] at hr
  | some P =>
    obtain ⟨G,hG,h⟩ := improves s sd m hj hx
    cases Option.some.inj (hG.symm.trans hr)
    exact ⟨(GradientJoint.evaluate_sound (pick := pick) s m X P hj x hx).1,fun q => (h q).1⟩

end GeneralizedIntervalArithmetic.GradientQuadratic
