import GradientLowRankProgram
import GradientZonotope

namespace GeneralizedIntervalArithmetic.GradientLowRank
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientJoint GradientLine
open GradientQuadratic (Divide)
open GradientZonotope
open HardwareIntervalOps (OpSound)
open LinearModelInference (predict)
open AdaptiveGradient (region)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {n h k : ℕ}
  {divide : Divide F Id} {X : Box F n} {x l h' u v : Vec n}
  {A B D : Form F n} {a b c d r : ℝ} {P Q R : Bounds F}

private theorem pin_sound (s : Valid decode e) {upper : Bool} {w t lo hi : ℝ}
    (hl : decode P.lo = some lo) (hh : decode P.hi = some hi)
    (hw : Contains decode Q w) (ht : t ∈ Set.Icc lo hi)
    (hs : ∀ y ∈ Set.Icc lo hi, side upper w * y ≤ side upper w * t) :
    Contains decode (pin e upper P Q) t := by
  obtain ⟨p,q,hp,hq,hw₁,hw₂⟩ := hw
  have low := hs lo ⟨le_rfl,ht.1.trans ht.2⟩
  have high := hs hi ⟨ht.1.trans ht.2,le_rfl⟩
  have left (h : side upper w < 0) : Contains decode (point P.lo) t :=
    ⟨_,_,hl,hl,ht.1,le_of_not_gt fun hlt => (not_lt.mpr low) (mul_lt_mul_of_neg_left hlt h)⟩
  have right (h : 0 < side upper w) : Contains decode (point P.hi) t :=
    ⟨_,_,hh,hh,le_of_mul_le_mul_left high h,ht.2⟩
  unfold pin
  split
  · rename_i h
    have pos := ((s.lt _ _ _ _ s.zero hp).mp h).trans_le hw₁
    cases upper
    · exact left (neg_neg_of_pos pos)
    · exact right pos
  split
  · rename_i h
    have neg := hw₂.trans_lt ((s.lt _ _ _ _ hq s.zero).mp h)
    cases upper
    · exact right (neg_pos.mpr neg)
    · exact left neg
  exact ⟨_,_,hl,hh,ht⟩

private def Coeff (decode : F → Option ℝ) (A : Form F n) (u : Vec n) (c : ℝ) :=
  (∀ j, Contains decode (A.coeff j) (u j)) ∧ Contains decode A.offset c

private theorem Coeff.rep (ha : Coeff decode A u c) (y : Vec n) :
    Represents decode y A (predict u c y) := ⟨_,_,ha.1,ha.2,rfl⟩

private theorem residual_sound (s : Valid decode e) (hr : Contains decode P r)
    (ha : Coeff decode A u c) (hb : Coeff decode B v d)
    (he : residual e P A B = some D) :
    Coeff decode D (fun j => u j - r * v j) (c - r*d) := by
  simp only [residual,Bind.bind,Pure.pure] at he
  split at he <;> try contradiction
  rename_i W hW
  split at he <;> try contradiction
  rename_i C hC
  cases Option.some.inj he
  constructor
  · intro j
    have hj := DirectedRelu.collect_sound hW j
    split at hj <;> try contradiction
    rename_i q hq
    exact s.ops.sub _ _ _ _ _ hj (ha.1 j) (s.ops.mul _ _ _ _ _ hq hr (hb.1 j))
  · split at hC <;> try contradiction
    rename_i q hq
    exact s.ops.sub _ _ _ _ _ hC ha.2 (s.ops.mul _ _ _ _ _ hq hr hb.2)

private theorem project_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hl : ∀ j, decode (X j).lo = some (l j)) (hh : ∀ j, decode (X j).hi = some (h' j))
    (hb : Coeff decode B v d) (hd : Coeff decode D (fun j => u j - r * v j) (c - r*d))
    (hr : Contains decode P r) {upper : Bool} {y : Vec n}
    (hy : Supports l h' (fun j => side upper (u j - r * v j)) y)
    (he : project e divide X B D P upper = some R) :
    Contains decode R (predict u c y * predict v d y) := by
  let Y := fun j => pin e upper (X j) (D.coeff j)
  have hY : y ∈ domain decode Y := fun j =>
    pin_sound s (hl j) (hh j) (hd.1 j) (hy j).1 (hy j).2
  simp only [project,Bind.bind,Pure.pure] at he
  split at he <;> try contradiction
  rename_i T hT
  split at he <;> try contradiction
  rename_i C hC
  have ht := range_sound s hY (hb.rep y) hT
  have hc := range_sound s hY (hd.rep y) hC
  let t : Vec 1 := fun _ => predict v d y
  have hx : t ∈ domain decode (fun _ => T) := fun _ => ht
  apply GradientQuadratic.enclose_sound s sd hx _ _ he
  · refine ⟨fun _ => r,_,fun _ => hr,hc,?_⟩
    simp [predict,IntervalDotProduct.dot,t,sub_mul,Finset.sum_sub_distrib,
      mul_add,Finset.mul_sum,mul_assoc]
    ring
  · refine ⟨fun _ => 1,0,?_,⟨_,_,s.zero,s.zero,le_rfl,le_rfl⟩,?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      simp only [input,hi,↓reduceIte]
      exact ⟨_,_,s.one,s.one,le_rfl,le_rfl⟩
    · simp [predict,IntervalDotProduct.dot,t]

private def Covers (decode : F → Option ℝ) (l h u v : Vec n) (c d : ℝ)
    (i : Fin n) (R : Bounds F) : Prop :=
  v i ≠ 0 ∧ ∀ upper y,
    Supports l h (fun j => side upper (u j - u i / v i * v j)) y →
    Contains decode R (predict u c y * predict v d y)

private theorem Covers.someValue {i : Fin n} (hc : Covers decode l h' u v c d i R)
    (hlh : ∀ j, l j ≤ h' j) : ∃ t, Contains decode R t := by
  obtain ⟨y,hy⟩ := exists_support l h' (fun j => side true (u j - u i / v i * v j)) hlh
  exact ⟨_,hc.2 true y hy⟩

private theorem pivot_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hl : ∀ j, decode (X j).lo = some (l j)) (hh : ∀ j, decode (X j).hi = some (h' j))
    (hlh : ∀ j, l j ≤ h' j) (ha : Coeff decode A u c) (hb : Coeff decode B v d)
    {i : Fin n} (he : pivot e divide X A B i = some R) :
    Covers decode l h' u v c d i R := by
  simp only [pivot,Bind.bind,Pure.pure] at he
  split at he <;> try contradiction
  rename_i hg
  split at he <;> try contradiction
  rename_i r hr
  split at he <;> try contradiction
  rename_i D hd
  split at he <;> try contradiction
  rename_i L hL
  split at he <;> try contradiction
  rename_i H hH
  cases Option.some.inj he
  have hq := sd _ _ _ _ _ hr (ha.1 i) (hb.1 i)
  have hD := residual_sound s hq ha hb hd
  constructor
  · obtain ⟨_,_,h₁,h₂,h₃⟩ := hb.1 i
    exact HardwareDivision.guarded_nonzero (HardwareDivision.awayZero_sound s.lt s.zero h₁ h₂ hg) h₃
  intro upper y hy
  obtain ⟨z,hz⟩ := exists_support l h' (fun j => side (!upper) (u j - u i / v i * v j)) hlh
  cases upper
  · exact (DirectedRefinement.join s.ops
      (project_sound s sd hl hh hb hD hq hy hL) (project_sound s sd hl hh hb hD hq hz hH)).1
  · exact (DirectedRefinement.join s.ops
      (project_sound s sd hl hh hb hD hq hz hL) (project_sound s sd hl hh hb hD hq hy hH)).2

private theorem sweep_sound (s : Valid decode e) (hlh : ∀ j, l j ≤ h' j)
    {f : Fin n → Option (Bounds F)}
    (hf : ∀ i P, f i = some P → Covers decode l h' u v c d i P)
    {i : Fin n} {rest : List (Fin n)} (he : sweep (m := Id) e f i rest = some R) :
    ∀ j ∈ i :: rest, Covers decode l h' u v c d j R := by
  induction rest generalizing R i with
  | nil =>
    intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact hf _ _ (by simpa [sweep] using he)
  | cons k rest ih =>
    simp only [sweep,Bind.bind,Pure.pure] at he
    split at he <;> try contradiction
    rename_i P hP
    split at he <;> try contradiction
    rename_i Q hQ
    cases Option.some.inj he
    have hp := hf _ _ hP
    have hq := ih hQ
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · obtain ⟨_,hz⟩ := (hq k (List.mem_cons_self ..)).someValue hlh
      exact ⟨hp.1,fun g y hy => (DirectedRefinement.join s.ops (hp.2 g y hy) hz).1⟩
    · obtain ⟨_,hz⟩ := hp.someValue hlh
      exact ⟨(hq j hj).1,fun g y hy => (DirectedRefinement.join s.ops hz ((hq j hj).2 g y hy)).2⟩

/-- The union of support faces brackets A at the actual B. Multiplication
reverses the order if B is negative. -/
theorem enclose_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (hx : x ∈ domain decode X) (ha : Represents decode x A a) (hb : Represents decode x B b)
    (hr : enclose e divide X A B = some R) : Contains decode R (a*b) := by
  obtain ⟨u,c,hu,hc,rfl⟩ := ha
  obtain ⟨v,d,hv,hd,rfl⟩ := hb
  choose lo hi hl hh ht using hx
  have hlh := fun j => (ht j).1.trans (ht j).2
  unfold enclose at hr
  split at hr <;> try contradiction
  rename_i i rest he
  have cov := sweep_sound s hlh (fun _ _ h => pivot_sound s sd hl hh hlh
    (u := u) (v := v) (c := c) (d := d) ⟨hu,hc⟩ ⟨hv,hd⟩ h) hr
  have ne : ∃ j, v j ≠ 0 := ⟨i,(cov i (List.mem_cons_self ..)).1⟩
  have all (j) (hj : v j ≠ 0) := cov j (by
    rw [← he,List.mem_filter]
    refine ⟨List.mem_finRange _,?_⟩
    cases h : zeroBound e (B.coeff j)
    · rfl
    · exact (hj (zeroBound_sound s (hv j) h)).elim)
  obtain ⟨j,y,hj,hy,ey,ly⟩ := boundary u v c d false ht ne
  obtain ⟨k,z,hk,hz,ez,lz⟩ := boundary u v c d true ht ne
  have left := (all j hj).2 false y hy
  have right := (all k hk).2 true z hz
  rw [ey] at left
  rw [ez] at right
  simp only [side,Bool.false_eq_true,↓reduceIte,neg_le_neg_iff] at ly lz
  rcases le_total 0 (predict v d x) with hp | hn
  · exact GradientQuadratic.between left right (mul_le_mul_of_nonneg_right ly hp)
      (mul_le_mul_of_nonneg_right lz hp)
  · exact GradientQuadratic.between right left (mul_le_mul_of_nonpos_right lz hn)
      (mul_le_mul_of_nonpos_right ly hn)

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

/-- Every successful quadratic enclosure survives the optional low-rank
pass. Inclusion compares the same node before either policy can stop. -/
theorem improves (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (m : GradientAffine.Model decode p t W bias Y offset vout out target)
    {G : Coord n h k → Bounds F}
    (hr : GradientQuadratic.evaluate e divide pick W bias Y offset vout out target X = some G)
    (hx : x ∈ domain decode X) :
    ∃ R, evaluate e divide pick W bias Y offset vout out target X = some R ∧
      ∀ q, Contains decode (R q) (q.get (gradient p x t)) ∧
        region decode (R q) ⊆ region decode (G q) := by
  have hg := (GradientQuadratic.evaluate_sound (pick := pick) s sd m X G hr x hx).2
  simp only [evaluate,GradientQuadratic.evaluate,evaluateWith,Bind.bind,Pure.pure] at hr ⊢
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
  split
  · exact fun q => keep (hg q)
  let Q := mapEntries (m := Id) (improve e X P E)
    (fun q => GradientQuadratic.tighten e divide X (improve e X P E q) (E q))
  exact mapEntries_sound (step := fun q => tighten e divide X (Q q) (E q)) hg
    (fun q _ => tighten_sound s sd hx (hg q) (he q))

theorem evaluate_sound (s : Valid decode e) (sd : OpSound decode divide (· / ·))
    (m : GradientAffine.Model decode p t W bias Y offset vout out target) :
    EvalSound decode (fun x => HasFDerivAt (loss x t) (pairing (gradient p x t)) p)
      (fun x (q : Coord n h k) => q.get (gradient p x t))
      (evaluate e divide pick W bias Y offset vout out target) := by
  intro X R hr x hx
  cases hj : GradientQuadratic.evaluate e divide pick W bias Y offset vout out target X with
  | none =>
    simp only [GradientQuadratic.evaluate,evaluateWith,Bind.bind,Pure.pure] at hj
    split at hj
    · split at hj
      · split at hj <;> contradiction
      · contradiction
    · rename_i _ h
      simp [evaluate,evaluateWith,Bind.bind,Pure.pure,h] at hr
  | some P =>
    obtain ⟨G,hG,h⟩ := improves s sd m hj hx
    cases Option.some.inj (hG.symm.trans hr)
    exact ⟨(GradientQuadratic.evaluate_sound (pick := pick) s sd m X P hj x hx).1,fun q => (h q).1⟩

end GeneralizedIntervalArithmetic.GradientLowRank
