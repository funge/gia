import GradientJointProgram
import GradientAffine

namespace GeneralizedIntervalArithmetic.GradientJoint
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientLine
open HardwareIntervalOps (OpSound)
open LinearModelInference (predict)
open ReluBackprop (mask)
open ReluNetworkInference (relu)
open AdaptiveGradient (region)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {n h k : ℕ}
  {X : Box F n} {x : Fin n → ℝ} {A B : Form F n} {a b : ℝ}

/-- Each exact factor uses the same real vector x. Only the coefficients
and intercept need interval witnesses. -/
def Represents (decode : F → Option ℝ) (x : Fin n → ℝ) (A : Form F n) (a : ℝ) : Prop :=
  ∃ w c, (∀ i, Contains decode (A.coeff i) (w i)) ∧
    Contains decode A.offset c ∧ a = predict w c x

private theorem singleton {v : F} {z : ℝ} (h : decode v = some z) :
    Contains decode (point v) z := ⟨_,_,h,h,le_rfl,le_rfl⟩

private theorem zero_sound (s : Valid decode e) : Represents decode x (zero e) 0 :=
  ⟨fun _ => 0,0,fun _ => singleton s.zero,singleton s.zero,by simp [predict,IntervalDotProduct.dot]⟩

private theorem input_sound (s : Valid decode e) (i : Fin n) :
    Represents decode x (input e i) (x i) := by
  refine ⟨fun j => if j = i then 1 else 0,0,?_,singleton s.zero,?_⟩
  · intro j
    simp only [input]
    split <;> first | exact singleton s.one | exact singleton s.zero
  · simp [predict,IntervalDotProduct.dot,ite_mul]

private theorem range_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    (ha : Represents decode x A a) {R : Bounds F} (hr : range e X A = some R) :
    Contains decode R a := by
  obtain ⟨w,c,hw,hc,rfl⟩ := ha
  rw [range,DirectedRelu.affine_id] at hr
  exact LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero hw hx hc hr

private theorem linear_sound (s : Valid decode e)
    {W : Fin h → F} {C : F} {Y : Fin h → Form F n} {w y : Fin h → ℝ} {c : ℝ}
    (hw : ∀ j, decode (W j) = some (w j)) (hc : decode C = some c)
    (hy : ∀ j, Represents decode x (Y j) (y j))
    (hr : linear e W C Y = some A) : Represents decode x A (predict w c y) := by
  unfold Represents at hy
  choose v d hv hd he using hy
  simp only [linear,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i M hM
  cases Option.some.inj hr
  rw [DirectedRelu.affine_id] at hM
  refine ⟨fun i => IntervalDotProduct.dot w (fun j => v j i),predict w c d,?_,?_,?_⟩
  · intro i
    exact DirectedDotProduct.run_encloses s.ops.add s.ops.mul s.zero
      (fun j => singleton (hw j)) (fun j => hv j i) (DirectedRelu.collect_sound hL i)
  · exact LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero
      (fun j => singleton (hw j)) hd (singleton hc) hM
  · simp only [predict, IntervalDotProduct.dot, he, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc, add_assoc]
    rw [Finset.sum_comm]

private theorem scale_sound (s : Valid decode e) {V : F} {v : ℝ}
    (hv : decode V = some v) (ha : Represents decode x A a) (hr : scale e V A = some B) :
    Represents decode x B (v*a) := by
  obtain ⟨w,c,hw,hc,rfl⟩ := ha
  simp only [scale,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i M hM
  cases Option.some.inj hr
  refine ⟨fun i => v*w i,v*c,fun i => s.ops.mul _ _ _ _ _
    (DirectedRelu.collect_sound hL i) (singleton hv) (hw i),
    s.ops.mul _ _ _ _ _ hM (singleton hv) hc,?_⟩
  simp [predict,IntervalDotProduct.dot,mul_add,Finset.mul_sum,mul_assoc]

private theorem square_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    {op : Bounds F → Bounds F → Option (Bounds F)} {f : ℝ → ℝ → ℝ}
    (hs : OpSound decode op f)
    (lin : ∀ w v : Fin n → ℝ, ∀ c d, f (predict w c x) (predict v d x) =
        predict (fun i => f (w i) (v i)) (f c d) x)
    (ha : Represents decode x A a) (hb : Represents decode x B b)
    {R : Bounds F} (hr : square e op X A B = some R) :
    Contains decode R ((1/2 * f a b)^2) := by
  obtain ⟨w,c,hw,hc,rfl⟩ := ha
  obtain ⟨v,d,hv,hd,rfl⟩ := hb
  simp only [square,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  split at hr <;> try contradiction
  rename_i M hM
  split at hr <;> try contradiction
  rename_i S hS
  have h := range_sound s hx
    ⟨_,_,fun i => hs _ _ _ _ _ (DirectedRelu.collect_sound hL i) (hw i) (hv i),
      hs _ _ _ _ _ hM hc hd,lin w v c d⟩ hS
  split at hr <;> try contradiction
  rename_i H hH
  split at hr <;> try contradiction
  rename_i P hP
  cases Option.some.inj hr
  have half := s.ops.mul _ _ _ _ _ hH s.ops.half h
  obtain ⟨l,r,hl,hu,lo,hi⟩ := s.ops.mul _ _ _ _ _ hP half half
  rw [sq]
  exact ⟨_,_,s.ops.mx _ _ _ _ s.zero hl,hu,max_le (mul_self_nonneg _) lo,hi⟩

theorem polar_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    (ha : Represents decode x A a) (hb : Represents decode x B b)
    {R : Bounds F} (hr : polar e X A B = some R) :
    Contains decode R (a*b) := by
  simp only [polar,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P hP
  split at hr <;> try contradiction
  rename_i Q hQ
  have hp := square_sound s hx s.ops.add (by
    intros
    simp [predict,IntervalDotProduct.dot,add_mul,Finset.sum_add_distrib]
    ring) ha hb hP
  have hq := square_sound s hx s.ops.sub (by
    intros
    simp [predict,IntervalDotProduct.dot,sub_mul,Finset.sum_sub_distrib]
    ring) ha hb hQ
  rw [show a*b = (1/2*(a+b))^2 - (1/2*(a-b))^2 by ring]
  exact s.ops.sub _ _ _ _ _ hr hp hq

private theorem first_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    {W : Fin n → F} {C : F} {w : Fin n → ℝ} {c : ℝ} {R : Bool × Bounds F × Form F n}
    (hw : ∀ i, decode (W i) = some (w i)) (hc : decode C = some c)
    (hr : first e W C X = some R) :
    let z := predict w c x
    mask z = (if R.1 then 1 else 0) ∧ Contains decode R.2.1 (relu z) ∧
      Represents decode x R.2.2 (relu z) := by
  simp only [first,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i g P hP
  cases Option.some.inj hr
  obtain ⟨hg,h⟩ := DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero
    s.cert hw hc hx hP
  cases g
  · have hn : predict w c x < 0 := hg
    refine ⟨if_neg (not_lt_of_ge hn.le),h,?_⟩
    rw [relu,max_eq_left hn.le]
    exact zero_sound s
  · have hp : 0 < predict w c x := hg
    exact ⟨if_pos hp,h,_,_,fun i => singleton (hw i),singleton hc,max_eq_right hp.le⟩

private theorem second_sound (s : Valid decode e)
    {U : Fin h → F} {D : F} {A : Fin h → Bool × Bounds F × Form F n}
    {w y : Fin h → ℝ} {d : ℝ} {R : Bool × Form F n}
    (hw : ∀ j, decode (U j) = some (w j)) (hd : decode D = some d)
    (hy : ∀ j, Contains decode (A j).2.1 (y j))
    (ha : ∀ j, Represents decode x (A j).2.2 (y j))
    (hr : second e U D A = some R) :
    mask (predict w d y) = (if R.1 then 1 else 0) ∧
      Represents decode x R.2 (relu (predict w d y)) := by
  simp only [second,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i g P hP
  have hg := (DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero
    s.cert hw hd hy hP).1
  cases g
  · simp only [Bool.not_false,↓reduceIte] at hr
    cases Option.some.inj hr
    have hn : predict w d y < 0 := hg
    refine ⟨if_neg (not_lt_of_ge hn.le),?_⟩
    rw [relu,max_eq_left hn.le]
    exact zero_sound s
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hr
    split at hr <;> try contradiction
    rename_i L hL
    cases Option.some.inj hr
    have hp : 0 < predict w d y := hg
    refine ⟨if_pos hp,?_⟩
    rw [relu,max_eq_right hp.le]
    exact linear_sound s hw hd ha hL

private theorem delta₂_sound (s : Valid decode e) {g : Bool} {z v : ℝ} {V : F}
    (hg : mask z = if g then 1 else 0) (hv : decode V = some v)
    (ha : Represents decode x A a)
    (hr : (if g then scale e V A else some (zero e)) = some B) :
    Represents decode x B (a*v*mask z) := by
  rw [hg]
  cases g
  · cases Option.some.inj (show some (zero e) = some B from hr)
    simpa using (zero_sound (x := x) s)
  · simpa [mul_comm v] using scale_sound s hv ha (B := B) hr

private theorem delta₁_sound (s : Valid decode e) {g : Bool} {z : ℝ} {W : Fin k → F}
    {Y : Fin k → Form F n} {w y : Fin k → ℝ}
    (hg : mask z = if g then 1 else 0) (hw : ∀ l, decode (W l) = some (w l))
    (hy : ∀ l, Represents decode x (Y l) (y l))
    (hr : (if g then linear e W e.zero Y else some (zero e)) = some B) :
    Represents decode x B ((∑ l, y l * w l) * mask z) := by
  rw [hg]
  cases g
  · cases Option.some.inj (show some (zero e) = some B from hr)
    simpa using (zero_sound (x := x) s)
  · simpa [predict,IntervalDotProduct.dot,mul_comm] using linear_sound s hw s.zero hy (A := B) hr

def Value (decode : F → Option ℝ) (x : Fin n → ℝ) (f : Entry F n) (z : ℝ) : Prop :=
  match f.2 with
  | none => Represents decode x f.1 z
  | some B => ∃ a b, Represents decode x f.1 a ∧ Represents decode x B b ∧ z = a*b

variable {W : Fin h → Fin n → F} {bias : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {p : ReluTwoHidden.Params n h k} {t : ℝ}

theorem entries_sound (s : Valid decode e) (m : GradientAffine.Model decode p t W bias U d v c T)
    (hx : x ∈ domain decode X) {G : Coord n h k → Entry F n}
    (hr : entries e W bias U d v c T X = some G) :
    ∀ q, Value decode x (G q) (q.get (ReluTwoHidden.gradient p x t)) := by
  simp only [entries,Bind.bind,Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i L hL
  have hl := fun j => first_sound s hx (m.weights j) (m.biases j) (DirectedRelu.collect_sound hL j)
  split at hr <;> try contradiction
  rename_i M hM
  have hm := fun l => second_sound s (m.second l) (m.offsets l)
    (A := L) (fun j => (hl j).2.1) (fun j => (hl j).2.2) (DirectedRelu.collect_sound hM l)
  split at hr <;> try contradiction
  rename_i Y hY
  split at hr <;> try contradiction
  rename_i o ho
  have err : Represents decode x { Y with offset := o } (ReluTwoHidden.predict p x - t) := by
    have hy : Represents decode x Y (ReluTwoHidden.predict p x) :=
      linear_sound s m.readout m.bias (fun l => (hm l).2) hY
    obtain ⟨w,r,hw,hr,he⟩ := hy
    exact ⟨w,r-t,hw,s.ops.sub _ _ _ _ _ ho hr (singleton m.target),by rw [he,predict,predict,add_sub_assoc]⟩
  split at hr <;> try contradiction
  rename_i D hD
  have hd := fun l => delta₂_sound s (hm l).1 (m.readout l) err (DirectedRelu.collect_sound hD l)
  split at hr <;> try contradiction
  rename_i H hH
  have hh : ∀ j, Represents decode x (H j) (ReluTwoHidden.firstDelta p x t j) :=
    fun j => delta₁_sound s (hl j).1 (fun l => m.second l j) hd (DirectedRelu.collect_sound hH j)
  cases Option.some.inj hr
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · exact ⟨_,_,hh j,input_sound s i,rfl⟩
  · exact hh j
  · exact ⟨_,_,hd l,(hl j).2.2,rfl⟩
  · exact hd l
  · exact ⟨_,_,err,(hm l).2,rfl⟩
  · exact err

private def Better (decode : F → Option ℝ) (z : ℝ) (P R : Bounds F) : Prop :=
  Contains decode R z ∧ region decode R ⊆ region decode P

private theorem keep {P : Bounds F} (h : Contains decode P a) : Better decode a P P :=
  ⟨h,Set.Subset.rfl⟩

private theorem narrow (s : Valid decode e) {P R : Bounds F}
    (hp : Contains decode P a) (hr : Contains decode R a) :
    Better decode a P (intersect e P R) := by
  change a ∈ region decode _ ∧ _
  rw [intersect_region s hp hr]
  exact ⟨⟨hp,hr⟩,Set.inter_subset_left⟩

private theorem retain_sound (s : Valid decode e) {P R : Bounds F} {o : Option (Bounds F)}
    (hp : Better decode a P R) (ho : ∀ B, o = some B → Contains decode B a) :
    Better decode a P (retain e R o) := by
  cases o with
  | none => exact hp
  | some B =>
    have h := narrow s hp.1 (ho B rfl)
    exact ⟨h.1,h.2.trans hp.2⟩

private theorem tighten_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    {P R : Bounds F} {f : Entry F n} (hp : Contains decode P a)
    (hf : Value decode x f a) (hr : tighten e X P f = some R) : Better decode a P R := by
  simp only [tighten,Bind.bind,Pure.pure] at hr
  split at hr
  case h_2 => cases Option.some.inj hr; exact keep hp
  rename_i L hL
  cases h : f.2 with
  | none =>
    simp only [h] at hr
    cases Option.some.inj hr
    simp only [Value,h] at hf
    exact narrow s hp (range_sound s hx hf hL)
  | some B =>
    simp only [Value,h] at hf
    obtain ⟨y,z,hy,hz,rfl⟩ := hf
    have hl := range_sound s hx hy hL
    simp only [h] at hr
    split at hr
    · rename_i h0
      cases Option.some.inj hr
      exact narrow s hp (by rw [zeroBound_sound s hl h0,zero_mul]; exact singleton s.zero)
    split at hr
    case h_2 => cases Option.some.inj hr; exact keep hp
    rename_i M hM
    have hm := range_sound s hx hz hM
    split at hr
    · rename_i h0
      cases Option.some.inj hr
      exact narrow s hp (by rw [zeroBound_sound s hm h0,mul_zero]; exact singleton s.zero)
    cases Option.some.inj hr
    exact retain_sound s (retain_sound s (keep hp) (fun _ h => s.ops.mul _ _ _ _ _ h hl hm))
      (fun _ h => polar_sound s hx hy hz h)

private theorem improve_sound (s : Valid decode e) (hx : x ∈ domain decode X)
    {P : Coord n h k → Bounds F} {G : Coord n h k → Entry F n} {f : Coord n h k → ℝ}
    (hp : ∀ q, Contains decode (P q) (f q))
    (hg : ∀ q, Value decode x (G q) (f q)) :
    ∀ q, Better decode (f q) (P q) (improve e X P G q) := by
  generalize he : improve e X P G = R
  simp only [improve,Bind.bind,Pure.pure] at he
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i W hW
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i b hb
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i U hU
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i d hd
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i v hv
  split at he
  case h_2 => subst R; exact fun q => keep (hp q)
  rename_i c hc
  subst R
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · exact tighten_sound s hx (hp _) (hg _)
      (DirectedRelu.collect_sound (DirectedRelu.collect_sound hW j) i)
  · exact tighten_sound s hx (hp _) (hg _) (DirectedRelu.collect_sound hb j)
  · exact tighten_sound s hx (hp _) (hg _)
      (DirectedRelu.collect_sound (DirectedRelu.collect_sound hU l) j)
  · exact tighten_sound s hx (hp _) (hg _) (DirectedRelu.collect_sound hd l)
  · exact tighten_sound s hx (hp _) (hg _) (DirectedRelu.collect_sound hv l)
  · exact tighten_sound s hx (hp _) (hg _) hc

open ReluTwoHidden (loss pairing gradient)
variable {pick : Box F n → Option (Fin n)}

/-- At a fixed node, a successful one-axis enclosure survives every
optional joint computation and every coefficient can only narrow. -/
theorem improves (s : Valid decode e) (m : GradientAffine.Model decode p t W bias U d v c T)
    {P : Coord n h k → Bounds F}
    (hr : GradientAffine.evaluate e pick W bias U d v c T X = some P)
    (hx : x ∈ domain decode X) :
    ∃ R, evaluate e pick W bias U d v c T X = some R ∧
      ∀ q, Contains decode (R q) (q.get (gradient p x t)) ∧
        region decode (R q) ⊆ region decode (P q) := by
  have hp := (GradientAffine.evaluate_sound (pick := pick) s m X P hr x hx).2
  simp only [evaluate,Bind.bind,Pure.pure,hr]
  split
  case isFalse => exact ⟨_,rfl,fun q => keep (hp q)⟩
  split
  case h_2 => exact ⟨_,rfl,fun q => keep (hp q)⟩
  rename_i G hG
  exact ⟨_,rfl,improve_sound s hx hp (entries_sound s m hx hG)⟩

/-- The shared box traversal can use arbitrary samples and split plans
with this evaluator, including its endpoint certificates and nesting. -/
theorem evaluate_sound (s : Valid decode e) (m : GradientAffine.Model decode p t W bias U d v c T) :
    EvalSound decode (fun x => HasFDerivAt (loss x t) (pairing (gradient p x t)) p)
      (fun x (q : Coord n h k) => q.get (gradient p x t))
      (evaluate e pick W bias U d v c T) := by
  intro X R hr x hx
  cases hP : GradientAffine.evaluate e pick W bias U d v c T X with
  | none => simp [evaluate,Bind.bind,Pure.pure,hP] at hr
  | some P =>
    obtain ⟨G,hG,h⟩ := improves s m hP hx
    cases Option.some.inj (hG.symm.trans hr)
    exact ⟨(GradientAffine.evaluate_sound (pick := pick) s m X P hP x hx).1,fun q => (h q).1⟩

end GeneralizedIntervalArithmetic.GradientJoint
