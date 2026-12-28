import GradientRationalProgram
import GradientOptimal

namespace GeneralizedIntervalArithmetic.GradientRational
open HardwareAddition GradientBox GradientInterior
open GradientLine (Coord)
open GradientWitness (Factor Segment segment)
open GradientOptimal (scale dot_eq scale_pos Represents decode model)
open GradientZonotope (Vec side tip endpoint path)
open LinearModelInference (predict)
open ReluNetworkInference (relu)
open Binary64 (Word)

variable {n h k : ℕ} {I : Box Int n} {x : Vec n}

noncomputable def low (I : Box Int n) : Vec n := fun i => (I i).lo
noncomputable def high (I : Box Int n) : Vec n := fun i => (I i).hi
noncomputable def slope (a : Factor n) : Vec n := fun i => a.change[i]
noncomputable def val (a : Factor n) (x : Vec n) := predict (slope a) a.base x

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem const_val (c : Int) : val (constant c) x = c := by
  simp [val,slope,constant,predict,IntervalDotProduct.dot]

private theorem axis_val (i : Fin n) : val (axis i) x = x i := by
  simp only [val,slope,axis,get,predict,IntervalDotProduct.dot]
  simp [ite_mul]

theorem times_val (w : Int) (a : Factor n) : val (times w a) x = w * val a x := by
  simp only [val,slope,times,get,predict,IntervalDotProduct.dot,Int.cast_mul,
    mul_add,Finset.mul_sum,mul_assoc]

theorem linear_val (w : Fin h → Int) (c : Int) (a : Fin h → Factor n) :
    val (linear w c a) x = (∑ j, (w j:ℝ) * val (a j) x) + c := by
  simp only [val,slope,linear,get,predict,IntervalDotProduct.dot,Int.cast_add,dot_eq,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc,add_assoc]
  rw [Finset.sum_comm]

theorem corner_val (a : Factor n) (f : Fin n → Bool) :
    (atCorner I a f : ℝ) = val a (fun j => if f j then high I j else low I j) := by
  simp [atCorner,dot_eq,val,slope,predict,IntervalDotProduct.dot,high,low]

theorem bounds (a : Factor n) (hx : x ∈ Set.Icc (low I) (high I)) :
    (atCorner I a (fun i => decide (a.change[i] < 0)):ℝ) ≤ val a x ∧
    val a x ≤ (atCorner I a (fun i => decide (0 < a.change[i])):ℝ) := by
  rw [corner_val,corner_val]
  simp only [val,predict,IntervalDotProduct.dot,slope,add_le_add_iff_right,decide_eq_true_eq]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · split
    · exact mul_le_mul_of_nonpos_left (hx.2 i) (by exact_mod_cast le_of_lt ‹_›)
    · exact mul_le_mul_of_nonneg_left (hx.1 i) (by exact_mod_cast le_of_not_gt ‹_›)
  · split
    · exact mul_le_mul_of_nonneg_left (hx.2 i) (by exact_mod_cast le_of_lt ‹_›)
    · exact mul_le_mul_of_nonpos_left (hx.1 i) (by exact_mod_cast le_of_not_gt ‹_›)

theorem active {a : Factor n} {b : Bool × Factor n} {r s : ℝ}
    (hx : x ∈ Set.Icc (low I) (high I)) (hs : 0 < s) (he : val a x = r*s)
    (ha : activate I a = some b) :
    (b.1 = true ↔ 0 < r) ∧ val b.2 x = relu r*s := by
  have ab := bounds a hx
  rw [he] at ab
  unfold activate at ha
  split at ha
  · rename_i hp
    cases Option.some.inj ha
    have hr := (mul_pos_iff_of_pos_right hs).mp ((Int.cast_pos.mpr hp).trans_le ab.1)
    simp [hr,he,relu,max_eq_right hr.le]
  split at ha <;> try contradiction
  rename_i hn
  cases Option.some.inj ha
  have hr : r < 0 := lt_of_not_ge fun h => (not_le.mpr (ab.2.trans_lt (Int.cast_lt_zero.mpr hn))) (mul_nonneg h hs.le)
  simp [const_val,relu,max_eq_left hr.le,hr.le]

variable {p : ReluTwoHidden.Params n h k} {t : ℝ} {m : Model n h k}

theorem first_val (hm : Represents scale m p t) {y : Vec n} (hy : ∀ i, x i = y i*scale)
    (j : Fin h) :
    val ⟨m.b j*scale,Vector.ofFn (m.W j)⟩ x =
      ReluTwoHidden.firstPreactivation p y j * (scale:ℝ)^2 := by
    simp only [val,slope,get,predict,IntervalDotProduct.dot,ReluTwoHidden.firstPreactivation,
      Int.cast_mul,hm.weights,hm.biases,hy,add_mul,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring

theorem second_val (hm : Represents scale m p t) {y : Vec n}
    {a : Fin h → Bool × Factor n}
    (ha : ∀ j, val (a j).2 x = ReluTwoHidden.firstActivation p y j * (scale:ℝ)^2)
    (l : Fin k) :
    val (linear (m.U l) (m.d l*scale^2) fun j => (a j).2) x =
      ReluTwoHidden.secondPreactivation p y l * (scale:ℝ)^3 := by
    simp only [linear_val,Int.cast_mul,Int.cast_pow,hm.second,hm.offsets,ha,
      ReluTwoHidden.secondPreactivation,ReluBackprop.preactivation,predict,IntervalDotProduct.dot,
      add_mul,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring

theorem blocks_sound (hm : Represents scale m p t) {y : Vec n}
    (hy : ∀ i, x i = y i*scale) {a : Fin h → Bool × Factor n} {b : Fin k → Bool × Factor n}
    (first : ∀ j, ((a j).1 = true ↔ 0 < ReluTwoHidden.firstPreactivation p y j) ∧
      val (a j).2 x = ReluTwoHidden.firstActivation p y j * (scale:ℝ)^2)
    (second : ∀ l, ((b l).1 = true ↔ 0 < ReluTwoHidden.secondPreactivation p y l) ∧
      val (b l).2 x = ReluNetworkInference.relu (ReluTwoHidden.secondPreactivation p y l) * (scale:ℝ)^3)
    (q : Coord n h k) :
    val (blocks m a b q).1 x * val (blocks m a b q).2 x =
      q.get (ReluTwoHidden.gradient p y t) * (scale : ℝ)^7 := by
  let S : ℝ := scale
  let A := ReluTwoHidden.firstActivation p y
  let z := ReluTwoHidden.secondPreactivation p y
  change ∀ l, ((b l).1 = true ↔ 0 < z l) ∧ val (b l).2 x = relu (z l)*S^3 at second
  let E := ReluTwoHidden.predict p y - t
  let e := linear m.v (m.offset*scale^3) fun l => (b l).2
  let d := Vector.ofFn fun l => if (b l).1 then times (m.v l) e else constant 0
  let g := Vector.ofFn fun j => if (a j).1 then
    linear (fun l => m.U l j) 0 (fun l => d[l]) else constant 0
  have he : val e x = E*S^4 := by
    have eq : E = (∑ l, p.2.2.2.1 l * relu (z l)) + (p.2.2.2.2 - t) := by
      simp only [E,ReluTwoHidden.predict,ReluBackprop.predict,predict,IntervalDotProduct.dot,
        add_sub_assoc]
      rfl
    simp only [e,linear_val,Int.cast_mul,Int.cast_pow,hm.readout,hm.offset,fun l => (second l).2,
      eq,add_mul,Finset.sum_mul,S]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring
  have hd (l : Fin k) : val d[l] x = E * p.2.2.2.1 l * ReluBackprop.mask (z l) * S^5 := by
    simp only [d,get,(second l).1,ReluBackprop.mask]
    split <;> simp only [times_val,hm.readout,he,const_val,Int.cast_zero,S] <;> ring
  have hg (j : Fin h) : val g[j] x = ReluTwoHidden.firstDelta p y t j * S^6 := by
    simp only [g,get,(first j).1,ReluTwoHidden.firstDelta_eq,ReluBackprop.mask]
    split
    · simp only [linear_val,hd,Int.cast_zero,add_zero,hm.second,Finset.sum_mul,E,z,ReluBackprop.mask,S]
      apply Finset.sum_congr rfl
      intros
      ring
    · simp [const_val]
  match q with
  | .weight₁ j i =>
    change val g[j] x * val (axis i) x = ReluTwoHidden.firstDelta p y t j * y i * S^7
    rw [hg,axis_val,hy]; ring
  | .bias₁ j =>
    change val g[j] x * val (constant scale) x = ReluTwoHidden.firstDelta p y t j * S^7
    rw [hg,const_val]; unfold S; ring
  | .weight₂ l j =>
    change val d[l] x * val (a j).2 x = E * p.2.2.2.1 l * ReluBackprop.mask (z l) * A j * S^7
    rw [hd,(first j).2]; ring
  | .bias₂ l =>
    change val d[l] x * val (constant (scale^2)) x = E * p.2.2.2.1 l * ReluBackprop.mask (z l) * S^7
    rw [hd,const_val,Int.cast_pow]; unfold S; ring
  | .output l =>
    change val e x * val (b l).2 x = E * relu (z l) * S^7
    rw [he,(second l).2]; ring
  | .bias =>
    change val e x * val (constant (scale^3)) x = E * S^7
    rw [he,const_val,Int.cast_pow]; unfold S; ring

/-- Uniformly over the box, the scaled coefficient is a product of
two *fixed* affine forms on the same input. -/
theorem factors_sound (hm : Represents scale m p t)
    (hx : x ∈ Set.Icc (low I) (high I)) {y : Vec n} (hy : ∀ i, x i = y i*scale)
    {G : Coord n h k → Factor n × Factor n} (hf : factors (M := Id) m I = some G)
    (q : Coord n h k) :
    val (G q).1 x * val (G q).2 x =
      q.get (ReluTwoHidden.gradient p y t) * (scale : ℝ)^7 := by
  simp only [factors,Bind.bind,Pure.pure] at hf
  split at hf <;> try contradiction
  rename_i a ha
  split at hf <;> try contradiction
  rename_i b hb
  cases Option.some.inj hf
  apply blocks_sound hm hy _ _ q
  · intro j
    exact active hx (pow_pos scale_pos 2) (first_val hm hy j) (DirectedRelu.collect_sound ha j)
  · intro l
    exact active hx (pow_pos scale_pos 3) (second_val hm (fun j =>
      (active hx (pow_pos scale_pos 2) (first_val hm hy j) (DirectedRelu.collect_sound ha j)).2) l)
      (DirectedRelu.collect_sound hb l)

section Sweep

noncomputable def Ratio.value (z : Ratio) : ℝ := (z.num:ℝ) / z.den

private theorem stationary (a b u v : Int) (t : ℝ)
    (hn : (u:ℝ)*v ≠ 0) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (he : t = -(a*(v:ℝ)+b*(u:ℝ))/(2*((u:ℝ)*v))) :
    let p := -(a*v+b*u)
    let q := 2*(u*v)
    let r := if q < 0 then -p else p
    let s := if q < 0 then -q else q
    (0 < r ∧ r < s) ∧
      Ratio.value ⟨(a*s+r*u)*(b*s+r*v),s*s⟩ = (a+t*u)*(b+t*v) := by
  intro p q r s
  have nz : q ≠ 0 := by
    have : (q:ℝ) ≠ 0 := by simpa [q] using hn
    exact_mod_cast this
  have hs : 0 < (s:ℝ) := by
    rw [Int.cast_pos]
    unfold s
    split <;> omega
  have eq : t = (r:ℝ)/s := by
    have eq' : t = (p:ℝ)/q := by simpa [p,q] using he
    unfold r s
    split <;> simp [eq']
  rw [eq] at ht ⊢
  have hr := (lt_div_iff₀ hs).mp ht.1
  have hl := (div_lt_iff₀ hs).mp ht.2
  rw [zero_mul] at hr
  rw [one_mul] at hl
  refine ⟨by exact_mod_cast And.intro hr hl,?_⟩
  simp only [Ratio.value,Int.cast_mul,Int.cast_add]
  field_simp

private theorem values_cover (a b c d : Int) {t : ℝ}
    (ht : GradientWitness.Parameter a b ((c:ℝ)-a) ((d:ℝ)-b) t) :
    ∃ z ∈ values a b c d,
      z.value = (a+t*((c:ℝ)-a))*(b+t*((d:ℝ)-b)) := by
  rcases ht with rfl | rfl | ⟨hn,hi,he⟩
  · refine ⟨⟨a*b,1⟩,?_,by simp [Ratio.value]⟩
    simp only [values]
    split_ifs <;> simp
  · refine ⟨⟨c*d,1⟩,?_,by simp [Ratio.value]⟩
    simp only [values]
    split_ifs <;> simp
  · have h := stationary a b (c-a) (d-b) t (by simpa using hn) hi (by simpa using he)
    simp only [values,if_pos h.1]
    exact ⟨_,List.mem_cons_self,by simpa using h.2⟩

private def normal (a b : Factor n) (i : Option (Fin n)) (up : Bool) (j : Fin n) : Int :=
  let t := match i with
    | none => a.change[j]
    | some i =>
      let v := b.change[i]
      let d := a.change[j]*v - a.change[i]*b.change[j]
      if 0 < v then d else -d
  if up then t else -t

private theorem normals (a b : Factor n) {w : Vec n}
    (hw : GradientWitness.Normal (slope a) (slope b) w) :
    ∃ i up, (i ∈ (if ((List.finRange n).filter fun j => b.change[j] != 0).isEmpty
        then [none] else ((List.finRange n).filter fun j => b.change[j] != 0).map some)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ j, (normal a b i up j : ℝ) = w j*r := by
  let axes := (List.finRange n).filter fun j => b.change[j] != 0
  obtain ⟨up,hw⟩ := hw
  rcases hw with ⟨h,rfl⟩ | ⟨i,hi,rfl⟩
  · have hz (j : Fin n) : b.change[j] = 0 := Int.cast_eq_zero.mp (h j)
    exact ⟨none,up,by simp [hz],1,one_pos,fun j => by cases up <;> simp [normal,side,slope]⟩
  · have nz : b.change[i] ≠ 0 := by simpa [slope] using hi
    have mem : i ∈ axes := List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr nz⟩
    have ne : axes.isEmpty = false := by
      simp only [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem mem
    refine ⟨some i,up,?_,|slope b i|,abs_pos.mpr hi,?_⟩
    · change some i ∈ if axes.isEmpty then [none] else axes.map some
      simp [ne,mem]
    intro j
    unfold slope at hi
    simp at hi
    rcases lt_or_gt_of_ne nz with neg | pos
    · have hn : slope b i < 0 := Int.cast_lt_zero.mpr neg
      rw [abs_of_neg hn]
      cases up <;> simp only [normal,not_lt.mpr neg.le,side,slope,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_sub,Int.cast_mul] <;>
        field_simp [hi] <;> ring
    · have hp : 0 < slope b i := Int.cast_pos.mpr pos
      rw [abs_of_pos hp]
      cases up <;> simp only [normal,pos,side,slope,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_sub,Int.cast_mul] <;>
        field_simp [hi]

private theorem corner_match (a b f : Factor n) {i : Option (Fin n)} {up : Bool}
    {w : Vec n} {r : ℝ} (hr : 0 < r) (he : ∀ j, (normal a b i up j : ℝ) = w j*r)
    (right : Bool) :
    (atCorner I f (fun j => if right then (GradientWitness.segment a b i up).right[j]
        else (GradientWitness.segment a b i up).left[j]) : ℝ) =
      val f (endpoint (low I) (high I) w (slope b) right) := by
  rw [corner_val]
  congr 1
  funext j
  have hp : 0 < normal a b i up j ↔ 0 < w j := by
    rw [← Int.cast_pos (R := ℝ),he,mul_pos_iff_of_pos_right hr]
  have hz : normal a b i up j = 0 ↔ w j = 0 := by
    rw [← (show ((normal a b i up j:ℤ):ℝ) = 0 ↔ normal a b i up j = 0 from Int.cast_eq_zero),he,mul_eq_zero,or_iff_left hr.ne']
  have same (u : Int) :
      (if decide (0 < normal a b i up j ∨ (normal a b i up j = 0 ∧ 0 < u))
       then high I j else low I j) = tip (low I j) (high I j) (w j) u := by
    simp only [decide_eq_true_eq,hp,hz,tip,Int.cast_pos]
  cases right
  · simpa only [GradientWitness.segment,get,normal,endpoint,slope,Int.cast_neg,Bool.false_eq_true,↓reduceIte]
      using same (-b.change[j])
  · simpa only [GradientWitness.segment,get,normal,endpoint,slope,↓reduceIte] using same b.change[j]

private theorem includes (a b : Factor n) {y : Vec n}
    (hc : GradientWitness.IsCandidate (low I) (high I) (slope a) (slope b) a.base b.base y) :
    ∃ z ∈ sweep I a b, z.value = val a y * val b y := by
  obtain ⟨w,t,hw,_,rfl,ht⟩ := hc
  obtain ⟨i,up,hi,r,hr,he⟩ := normals a b hw
  let s := GradientWitness.segment a b i up
  let L := endpoint (low I) (high I) w (slope b) false
  let H := endpoint (low I) (high I) w (slope b) true
  have el (f : Factor n) : (atCorner I f (fun j => s.left[j]) : ℝ) = val f L :=
    corner_match a b f hr he false
  have eh (f : Factor n) : (atCorner I f (fun j => s.right[j]) : ℝ) = val f H :=
    corner_match a b f hr he true
  have hh : GradientWitness.Parameter (val a L) (val b L) (val a H-val a L) (val b H-val b L) t := ht
  rw [← el a,← el b,← eh a,← eh b] at hh
  obtain ⟨z,hz,hv⟩ := values_cover _ _ _ _ hh
  refine ⟨z,List.mem_flatMap.mpr ⟨i,hi,List.mem_append.mpr ?_⟩,?_⟩
  · cases up
    · exact Or.inl hz
    · exact Or.inr hz
  · rw [el,el,eh,eh] at hv
    unfold val
    rw [GradientWitness.along,GradientWitness.along (u := slope b)]
    exact hv

/-- The finite sweep contains a pair bracketing every real product.
The two values may come from different support directions. -/
theorem sweep_cover (a b : Factor n) (hx : x ∈ Set.Icc (low I) (high I)) :
    ∃ l ∈ sweep I a b, ∃ u ∈ sweep I a b,
      l.value ≤ val a x * val b x ∧ val a x * val b x ≤ u.value := by
  obtain ⟨_,_,hl,el⟩ := GradientWitness.recover (slope a) (slope b) a.base b.base (-1) hx
  obtain ⟨_,_,hu,eu⟩ := GradientWitness.recover (slope a) (slope b) a.base b.base 1 hx
  obtain ⟨l,ml,vl⟩ := includes a b hl
  obtain ⟨u,mu,vu⟩ := includes a b hu
  refine ⟨l,ml,u,mu,?_⟩
  rw [vl,vu]
  simp only [neg_one_mul,neg_le_neg_iff] at el
  simp only [one_mul] at eu
  exact ⟨el,eu⟩

end Sweep

section CheckedRounding
variable {F : Type} {bits : F → Word} {word : Word → F} {B : Bounds F}

private theorem covered {l u : ℝ} {L U : Int} {z : Ratio}
    (hl : (L:ℝ) = l*scale) (hu : (U:ℝ) = u*scale)
    (hc : covers L U z = true) :
    l*(scale:ℝ)^7 ≤ z.value ∧ z.value ≤ u*(scale:ℝ)^7 := by
  simp only [covers,decide_eq_true_eq] at hc
  have hd : 0 < (z.den:ℝ) := by exact_mod_cast hc.1
  have he : (L:ℝ)*(scale:ℝ)^6*z.den ≤ z.num ∧
      (z.num:ℝ) ≤ (U:ℝ)*(scale:ℝ)^6*z.den := by exact_mod_cast hc.2
  rw [hl,hu,show l*(scale:ℝ)*scale^6 = l*(scale:ℝ)^7 by ring,
    show u*(scale:ℝ)*scale^6 = u*(scale:ℝ)^7 by ring] at he
  exact ⟨(le_div_iff₀ hd).mpr he.1,(div_le_iff₀ hd).mpr he.2⟩

/-- Check the decoded words themselves. The proposed rounding, the
ordering of the candidates and the word constructor need no contract. -/
theorem rounded_sound {xs : List Ratio} (hr : rounded bits word xs = some B) :
    ∃ l u, decode bits B.lo = some l ∧ decode bits B.hi = some u ∧
      ∀ z ∈ xs, l*(scale:ℝ)^7 ≤ z.value ∧ z.value ≤ u*(scale:ℝ)^7 := by
  simp only [rounded,Bind.bind,Option.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> try contradiction
  dsimp only at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i U hU
  split at hr <;> try contradiction
  rename_i hc
  cases Option.some.inj hr
  obtain ⟨l,hl,el⟩ := GradientOptimal.decodes hL
  obtain ⟨u,hu,eu⟩ := GradientOptimal.decodes hU
  exact ⟨l,u,hl,hu,fun z hz => covered el eu (List.all_eq_true.mp hc z hz)⟩

theorem enclose {a b : Factor n} {v : ℝ}
    (hx : x ∈ Set.Icc (low I) (high I)) (he : val a x * val b x = v*(scale:ℝ)^7)
    (hr : rounded bits word (sweep I a b) = some B) :
    Contains (decode bits) B v := by
  obtain ⟨l,u,hl,hu,hc⟩ := rounded_sound hr
  obtain ⟨r,hr,s,hs,h₁,h₂⟩ := sweep_cover a b hx
  rw [he] at h₁ h₂
  have pos := pow_pos scale_pos 7
  exact ⟨_,_,hl,hu,(mul_le_mul_right pos).mp ((hc r hr).1.trans h₁),
    (mul_le_mul_right pos).mp (h₂.trans (hc s hs).2)⟩

variable {e : DirectedGradient.Engine F Id} {X : Box F n}
  {P : Coord n h k → Bounds F} {y : Vec n}

/-- Every successful contraction still contains the exact coefficient
and lies inside the original result. All failures retain that result. -/
theorem improves (s : DirectedGradient.Valid (decode bits) e)
    (hm : Represents scale m p t) (hx : y ∈ domain (decode bits) X)
    (hp : ∀ q, Contains (decode bits) (P q) (q.get (ReluTwoHidden.gradient p y t))) :
    ∀ q, GradientJoint.Better (decode bits) (q.get (ReluTwoHidden.gradient p y t))
      (P q) (tighten e bits word m X P q) := by
  let x : Vec n := fun i => y i*scale
  let I := GradientOptimal.box bits X
  have hi : x ∈ Set.Icc (low I) (high I) := by
    have h (i : Fin n) : low I i ≤ x i ∧ x i ≤ high I i := by
      obtain ⟨l,u,hl,hu,hl',hu'⟩ := hx i
      simp only [low,high,I,GradientOptimal.box,x,GradientOptimal.read_eq hl,GradientOptimal.read_eq hu]
      exact ⟨mul_le_mul_of_nonneg_right hl' scale_pos.le,mul_le_mul_of_nonneg_right hu' scale_pos.le⟩
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  simp only [tighten,Pure.pure,Bind.bind]
  cases hf : factors (M := Id) m (GradientOptimal.box bits X) with
  | none => exact fun q => GradientJoint.keep (hp q)
  | some G =>
    apply GradientJoint.mapEntries_sound hp
    intro q R hr
    split at hr
    case isFalse =>
      cases Option.some.inj hr
      exact GradientJoint.keep (hp q)
    cases Option.some.inj hr
    exact GradientJoint.retain_sound s (GradientJoint.keep (hp q))
      (fun _ h => enclose hi (factors_sound hm hi (fun i => rfl) hf q) h)

variable {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
  {d v : Fin k → F} {c T : F}
  {base : Box F n → Id (Option (Coord n h k → Bounds F))}
  {ok : Vec n → Prop}

theorem evaluate_sound (s : DirectedGradient.Valid (decode bits) e)
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hb : EvalSound (decode bits) ok (fun x (q : Coord n h k) =>
      q.get (ReluTwoHidden.gradient p x t)) base) :
    EvalSound (decode bits) ok (fun x (q : Coord n h k) => q.get (ReluTwoHidden.gradient p x t))
      (evaluate e bits word (model bits W b U d v c T) base) := by
  intro X R hr x hx
  simp only [evaluate,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P hP
  cases Option.some.inj hr
  obtain ⟨hv,hp⟩ := hb X P hP x hx
  exact ⟨hv,fun q => (improves s (GradientOptimal.model_rep hm) hx hp q).1⟩

open ReluTwoHidden (loss pairing)
open HardwareIntervalOps (OpSound)

/-- The independent optimality test runs again on the returned table.
A certified pair encloses the full derivative coordinate and is least
among finite binary64 enclosures, even after subdivision. -/
theorem sampling_optimal {divide : GradientQuadratic.Divide F Id}
    {finite : F → Bool} {suggest : Suggest F (Coord n h k) n}
    {plan : Box F n → Option (Table F (Coord n h k)) → Id (Option (Fin n))}
    {pick : Box F n → Option (Fin n)} {cap : ℕ} {sides : Corners n}
    {G : Table F (Coord n h k)}
    (s : DirectedGradient.Valid (decode bits) e)
    (sf : FiniteSound (decode bits) finite) (sd : OpSound (decode bits) divide (· / ·))
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hx : (domain (decode bits) X).Nonempty)
    (hr : walkSampling e finite suggest sides
      (evaluate e bits word (model bits W b U d v c T)
        (GradientLowRank.evaluate e divide pick W b U d v c T)) plan cap X = some G)
    (q : Coord n h k)
    (hc : (GradientOptimal.verdict bits (model bits W b U d v c T) X sides G).get q = true) :
    (∀ y ∈ domain (decode bits) X,
      HasFDerivAt (loss y t) (pairing (ReluTwoHidden.gradient p y t)) p) ∧
    GradientOptimal.Tightest (GradientOptimal.raw bits (G q).box)
      ((fun y => q.get (ReluTwoHidden.gradient p y t)) '' domain (decode bits) X) := by
  have hbase := GradientLowRank.evaluate_sound (pick := pick) s sd hm
  have hp := sampling_sound s sf (evaluate_sound (word := word) s hm hbase)
    (suggest := suggest) (sides := sides) (plan := plan) hx cap G hr
  exact ⟨hp.valid,GradientOptimal.verdict_sound hm hx hp q hc⟩

end CheckedRounding
end GeneralizedIntervalArithmetic.GradientRational
