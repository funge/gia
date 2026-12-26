import GradientAffineProgram
import GradientBox

namespace GeneralizedIntervalArithmetic.GradientAffine
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientLine
open HardwareAffine (Form)
open LinearModelInference (predict)
open ReluBackprop (mask)
open ReluNetworkInference (relu)
open AdaptiveGradient (region)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {n h k : ℕ}
  {u : ℝ}

private theorem singleton {a : F} {z : ℝ} (h : decode a = some z) :
    Contains decode (point a) z := ⟨_,_,h,h,le_rfl,le_rfl⟩

private theorem const {a : F} {z : ℝ} (h : decode a = some z) :
    HardwareAffine.Contains decode (constant a) u z :=
  ⟨_,_,singleton h,singleton h,by ring⟩

/-- A single parameter represents any point in the full box. Other
coordinates use their actual real value at both endpoints. -/
theorem faces_cover {X : Box F n} {x : Fin n → ℝ} (hx : x ∈ domain decode X) (axis : Fin n) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ i, HardwareAffine.Contains decode (faces X axis i) u (x i) := by
  obtain ⟨l,r,hl,hr,h⟩ := hx axis
  obtain ⟨a,b,ha,hb,hab,he⟩ := (Convex.mem_Icc (h.1.trans h.2)).mp h
  refine ⟨b,⟨hb,by linarith⟩,fun i => ?_⟩
  unfold faces
  split
  · subst i
    refine ⟨_,_,singleton hl,singleton hr,?_⟩
    rw [show 1-b = a by linarith]
    exact he.symm
  · exact ⟨_,_,hx i,hx i,by ring⟩

private theorem endpoints {X : Fin n → Form F} {x : Fin n → ℝ}
    (hx : ∀ i, HardwareAffine.Contains decode (X i) u (x i)) (w : Fin n → ℝ) (b : ℝ) :
    ∃ l r : Fin n → ℝ, (∀ i, Contains decode (X i).atZero (l i)) ∧
      (∀ i, Contains decode (X i).atOne (r i)) ∧
      predict w b x = (1-u)*predict w b l + u*predict w b r := by
  unfold HardwareAffine.Contains at hx
  choose l r hl hr he using hx
  refine ⟨l,r,hl,hr,?_⟩
  simp only [predict, IntervalDotProduct.dot, he, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp only [mul_left_comm (w _) (1-u), mul_left_comm (w _) u]
  ring

private theorem row_sound (s : Valid decode e) (ht : u ∈ Set.Icc (0:ℝ) 1)
    {W : Fin n → F} {b : F} {X : Fin n → Form F} {w x : Fin n → ℝ} {c : ℝ}
    {R : Bool × Form F} (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, HardwareAffine.Contains decode (X i) u (x i))
    (hr : row e W b X = some R) :
    mask (predict w c x) = (if R.1 then 1 else 0) ∧
      HardwareAffine.Contains decode R.2 u (relu (predict w c x)) := by
  obtain ⟨l,r,hl,hu,he⟩ := endpoints hx w c
  simp only [row, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i p A hA
  split at hr <;> try contradiction
  rename_i q B hB
  split at hr <;> try contradiction
  rename_i hp
  subst q
  cases Option.some.inj hr
  have a := DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero s.cert
    hw hb hl hA
  have b' := DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero s.cert
    hw hb hu hB
  have hbds := HardwareAffine.weighted_bounds (sub_nonneg.mpr ht.2) ht.1 (by ring)
    ⟨min_le_left (predict w c l) (predict w c r),
      le_max_left (predict w c l) (predict w c r)⟩
    ⟨min_le_right _ _,le_max_right _ _⟩
  rw [← he] at hbds
  cases p
  · have al : predict w c l < 0 := a.1
    have ar : predict w c r < 0 := b'.1
    have hn := hbds.2.trans_lt (max_lt al ar)
    refine ⟨if_neg (not_lt_of_ge hn.le),_,_,a.2,b'.2,?_⟩
    simp [relu,max_eq_left al.le,max_eq_left ar.le,max_eq_left hn.le]
  · have al : 0 < predict w c l := a.1
    have ar : 0 < predict w c r := b'.1
    have hp := (lt_min al ar).trans_le hbds.1
    refine ⟨if_pos hp,_,_,a.2,b'.2,?_⟩
    simpa [relu,max_eq_right al.le,max_eq_right ar.le,max_eq_right hp.le] using he

private theorem linear_sound (s : Valid decode e)
    {W : Fin n → F} {b : F} {X : Fin n → Form F} {w x : Fin n → ℝ} {c : ℝ}
    {R : Form F} (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, HardwareAffine.Contains decode (X i) u (x i))
    (hr : linear e W b X = some R) :
    HardwareAffine.Contains decode R u (predict w c x) := by
  obtain ⟨l,r,hl,hu,he⟩ := endpoints hx w c
  simp only [linear, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  split at hr <;> try contradiction
  rename_i B hB
  cases Option.some.inj hr
  rw [DirectedRelu.affine_id] at hA hB
  exact ⟨_,_,LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero
    (fun i => singleton (hw i)) hl (singleton hb) hA,
    LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero
    (fun i => singleton (hw i)) hu (singleton hb) hB,he⟩

private theorem second_sound (s : Valid decode e)
    {E D : Form F} {z v err : ℝ} {p : Bool} {V : F}
    (hp : mask z = if p then 1 else 0) (hv : decode V = some v)
    (he : HardwareAffine.Contains decode E u err) (hr : secondDelta e p V E = some D) :
    HardwareAffine.Contains decode D u (err * v * mask z) := by
  rw [hp]
  cases p
  · cases Option.some.inj (show some (constant e.zero) = some D from hr)
    simpa using (const (u := u) s.zero)
  · simpa [mul_comm v] using HardwareAffine.scale_sound s.ops.mul
      (I := E) (O := D) hr (singleton hv) he

private theorem first_sound (s : Valid decode e)
    {D : Fin k → Form F} {δ : Fin k → ℝ} {z : ℝ} {p : Bool} {H : Form F}
    {w : Fin k → ℝ} {W : Fin k → F}
    (hp : mask z = if p then 1 else 0) (hw : ∀ l, decode (W l) = some (w l))
    (hd : ∀ l, HardwareAffine.Contains decode (D l) u (δ l))
    (hr : firstDelta e p W D = some H) :
    HardwareAffine.Contains decode H u ((∑ l, δ l * w l) * mask z) := by
  rw [hp]
  cases p
  · cases Option.some.inj (show some (constant e.zero) = some H from hr)
    simpa using (const (u := u) s.zero)
  · simpa [predict,IntervalDotProduct.dot,mul_comm] using
      linear_sound s hw s.zero hd (R := H) hr

variable {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {p : ReluTwoHidden.Params n h k} {t : ℝ}

structure Model (decode : F → Option ℝ) (p : ReluTwoHidden.Params n h k) (t : ℝ)
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) : Prop where
  weights : ∀ j i, decode (W j i) = some (p.1.1 j i)
  biases : ∀ j, decode (b j) = some (p.1.2 j)
  second : ∀ l j, decode (U l j) = some (p.2.1 l j)
  offsets : ∀ l, decode (d l) = some (p.2.2.1 l)
  readout : ∀ l, decode (v l) = some (p.2.2.2.1 l)
  bias : decode c = some p.2.2.2.2
  target : decode T = some t

def ProductAt (decode : F → Option ℝ) (u : ℝ) (I J : Form F) (z : ℝ) : Prop :=
  ∃ a b, HardwareAffine.Contains decode I u a ∧ HardwareAffine.Contains decode J u b ∧ z = a*b

/-- Both real factors of each gradient entry are represented at the same
parameter. Endpoint witnesses may depend on all the other real inputs. -/
theorem factors_sound (s : Valid decode e) (m : Model decode p t W b U d v c T)
    {X : Fin n → Form F} {x : Fin n → ℝ} {G : Factors F n h k}
    (ht : u ∈ Set.Icc (0:ℝ) 1) (hx : ∀ i, HardwareAffine.Contains decode (X i) u (x i))
    (hr : factors e W b U d v c X T = some G) :
    ∀ q, ProductAt decode u (G q).1 (G q).2 (q.get (ReluTwoHidden.gradient p x t)) := by
  simp only [factors, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  have ha := fun j => row_sound s ht (m.weights j) (m.biases j) hx
    (DirectedRelu.collect_sound hA j)
  have act : ∀ j, HardwareAffine.Contains decode (A j).2 u (ReluTwoHidden.firstActivation p x j) :=
    fun j => (ha j).2
  split at hr <;> try contradiction
  rename_i B hB
  have hb := fun l => row_sound s ht (m.second l) (m.offsets l) act
    (DirectedRelu.collect_sound hB l)
  split at hr <;> try contradiction
  rename_i Y hY
  split at hr <;> try contradiction
  rename_i E hE
  have err : HardwareAffine.Contains decode E u (ReluTwoHidden.predict p x - t) :=
    HardwareAffine.sub_sound s.ops.sub hE
      (linear_sound s m.readout m.bias (fun l => (hb l).2) hY) (const m.target)
  split at hr <;> try contradiction
  rename_i D hD
  have hd := fun l => second_sound s (hb l).1 (m.readout l) err (DirectedRelu.collect_sound hD l)
  split at hr <;> try contradiction
  rename_i H hH
  have hh : ∀ j, HardwareAffine.Contains decode (H j) u (ReluTwoHidden.firstDelta p x t j) :=
    fun j => first_sound s (ha j).1 (fun l => m.second l j) hd (DirectedRelu.collect_sound hH j)
  cases Option.some.inj hr
  have one := const (u := u) s.one
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · exact ⟨_,_,hh j,hx i,rfl⟩
  · exact ⟨_,_,hh j,one,(mul_one _).symm⟩
  · exact ⟨_,_,hd l,act j,rfl⟩
  · exact ⟨_,_,hd l,one,(mul_one _).symm⟩
  · exact ⟨_,_,err,(hb l).2,rfl⟩
  · exact ⟨_,_,err,one,(mul_one _).symm⟩

private theorem tighten_sound (s : Valid decode e) (ht : u ∈ Set.Icc (0:ℝ) 1)
    {P R : Bounds F} {I J : Form F} {z : ℝ}
    (hp : Contains decode P z) (hg : ProductAt decode u I J z)
    (hr : tighten e P I J = some R) :
    Contains decode R z ∧ region decode R ⊆ region decode P := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hg
  simp only [tighten, Bind.bind, Pure.pure] at hr
  split at hr
  · cases Option.some.inj hr
    exact ⟨hp,Set.Subset.rfl⟩
  split at hr
  · rename_i O hO
    cases Option.some.inj hr
    have ho := HardwareAffine.product_hull_sound s.ops.sub s.ops.mul s.ops.mn s.ops.mx
      s.ops.bubble ht hO ha hb
    change a*b ∈ region decode _ ∧ _
    rw [intersect_region s hp ho]
    exact ⟨⟨hp,ho⟩,Set.inter_subset_left⟩
  · cases Option.some.inj hr
    exact ⟨hp,Set.Subset.rfl⟩

private theorem improve_sound (s : Valid decode e) (ht : u ∈ Set.Icc (0:ℝ) 1)
    {P : Coord n h k → Bounds F} {G : Factors F n h k} {f : Coord n h k → ℝ}
    (hp : ∀ q, Contains decode (P q) (f q))
    (hg : ∀ q, ProductAt decode u (G q).1 (G q).2 (f q)) (axis : Fin n) :
    ∀ q, Contains decode (improve e axis P G q) (f q) ∧
      region decode (improve e axis P G q) ⊆ region decode (P q) := by
  generalize he : improve e axis P G = R
  simp only [improve, Bind.bind, Pure.pure] at he
  split at he
  case h_2 => subst R; exact fun q => ⟨hp q,Set.Subset.rfl⟩
  rename_i A hA
  split at he
  case h_2 => subst R; exact fun q => ⟨hp q,Set.Subset.rfl⟩
  rename_i B hB
  split at he
  case h_2 => subst R; exact fun q => ⟨hp q,Set.Subset.rfl⟩
  rename_i C hC
  subst R
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · by_cases he : i = axis
    · subst i
      simp only [if_pos rfl]
      exact tighten_sound s ht (hp _) (hg _) (DirectedRelu.collect_sound hA j)
    · simp only [if_neg he]
      exact ⟨hp _,Set.Subset.rfl⟩
  · exact ⟨hp _,Set.Subset.rfl⟩
  · exact tighten_sound s ht (hp _) (hg _)
      (DirectedRelu.collect_sound (DirectedRelu.collect_sound hB l) j)
  · exact ⟨hp _,Set.Subset.rfl⟩
  · exact tighten_sound s ht (hp _) (hg _) (DirectedRelu.collect_sound hC l)
  · exact ⟨hp _,Set.Subset.rfl⟩

open ReluTwoHidden (loss pairing gradient)

variable {pick : Box F n → Option (Fin n)}

/-- At a given node the new evaluator preserves success and can only
narrow each coefficient, independently of the axis heuristic. -/
theorem improves (s : Valid decode e) (m : Model decode p t W b U d v c T)
    {X : Box F n} {P : Coord n h k → Bounds F}
    (hr : GradientBox.evaluate e W b U d v c T X = some P)
    {x : Fin n → ℝ} (hx : x ∈ domain decode X) :
    ∃ R, evaluate e pick W b U d v c T X = some R ∧
      ∀ q, Contains decode (R q) (q.get (gradient p x t)) ∧
        region decode (R q) ⊆ region decode (P q) := by
  have hp := (network_sound s p t m.weights m.biases m.second m.offsets m.readout m.bias
    m.target X P hr x hx).2
  simp only [evaluate,Bind.bind,Pure.pure,hr]
  split
  case h_2 => exact ⟨_,rfl,fun q => ⟨hp q,Set.Subset.rfl⟩⟩
  rename_i axis _
  split
  case h_2 => exact ⟨_,rfl,fun q => ⟨hp q,Set.Subset.rfl⟩⟩
  rename_i G hG
  obtain ⟨u,ht,hu⟩ := faces_cover hx axis
  exact ⟨_,rfl,improve_sound s ht hp (factors_sound s m ht hu hG) axis⟩

/-- Plug directly into sampling_sound, sampling_nested and accurate.
Witness selection and stopping certificates use the improved enclosure. -/
theorem evaluate_sound (s : Valid decode e) (m : Model decode p t W b U d v c T) :
    EvalSound decode (fun x => HasFDerivAt (loss x t) (pairing (gradient p x t)) p)
      (fun x (q : Coord n h k) => q.get (gradient p x t))
      (evaluate e pick W b U d v c T) := by
  intro X R hr x hx
  cases hP : GradientBox.evaluate e W b U d v c T X with
  | none => simp [evaluate,Bind.bind,Pure.pure,hP] at hr
  | some P =>
    obtain ⟨G,hG,h⟩ := improves (pick := pick) s m hP hx
    cases Option.some.inj (hG.symm.trans hr)
    exact ⟨(network_sound s p t m.weights m.biases m.second m.offsets m.readout m.bias
      m.target X P hP x hx).1,fun q => (h q).1⟩

end GeneralizedIntervalArithmetic.GradientAffine
