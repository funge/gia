import DirectedGradientProgram
import DirectedRefinement
import DirectedTwoHidden
import GradientLine

namespace GeneralizedIntervalArithmetic.DirectedGradient
open HardwareAddition DirectedTwoHiddenProgram DirectedRefinement GradientLine
open HardwareAffine (Form)
open ReluTwoHidden (loss pairing gradient)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {n h k : ℕ}

structure Valid (decode : F → Option ℝ) (e : Engine F Id) : Prop where
  ops : Sound decode e.toOps
  lt : HardwareDivision.CompareSound decode e.lt
  zero : decode e.zero = some 0
  one : decode e.one = some 1
  cert : DirectedTwoHidden.CertSound decode e.cert

private theorem singleton {x : F} {y : ℝ} (h : decode x = some y) :
    Contains decode (point x) y := ⟨_,_,h,h,le_rfl,le_rfl⟩

private theorem endpoints (w : Fin n → ℚ) (c : ℚ) (x : Fin n → QAffine) :
    LinearModelInference.predict (fun i => w i) c (fun i => (x i).atZero) =
      ((affine w c x).atZero : ℝ) ∧
    LinearModelInference.predict (fun i => w i) c (fun i => (x i).atOne) =
      ((affine w c x).atOne : ℝ) := by
  simp [affine, LinearModelInference.predict, IntervalDotProduct.dot]

private theorem row_sound (s : Valid decode e)
    {W : Fin n → F} {b : F} {X : Fin n → Form F} {w : Fin n → ℚ} {c : ℚ} {x : Fin n → QAffine}
    {R : Bool × Form F} (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, Covers decode (X i) (x i)) (hr : row e W b X = some R) :
    let z := affine w c x
    Strict z ∧ gate z = (if R.1 then 1 else 0) ∧ Covers decode R.2 (activePart z) := by
  simp only [row, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i p A hA
  split at hr <;> try contradiction
  rename_i q B hB
  split at hr <;> try contradiction
  rename_i he
  subst q
  cases Option.some.inj hr
  have l := DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero s.cert
    hw hb (fun i => (hx i).1) hA
  have r := DirectedTwoHidden.prepare_sound s.ops.add s.ops.mul s.ops.mx s.lt s.zero s.cert
    hw hb (fun i => (hx i).2) hB
  rw [(endpoints w c x).1] at l
  rw [(endpoints w c x).2] at r
  let z := affine w c x
  cases p
  · have hl : (z.atZero : ℝ) < 0 := l.1
    have hu : (z.atOne : ℝ) < 0 := r.1
    have h : z.atZero < 0 := by exact_mod_cast hl
    refine ⟨Or.inr ⟨h,by exact_mod_cast hu⟩, if_neg (not_lt_of_ge h.le), ?_⟩
    change Covers decode _ (activePart z)
    simpa [Covers, activePart, scale, gate, not_lt_of_ge h.le, ReluNetworkInference.relu,
      max_eq_left hl.le, max_eq_left hu.le, ← show z = affine w c x from rfl] using
      And.intro l.2 r.2
  · have hl : 0 < (z.atZero : ℝ) := l.1
    have hu : 0 < (z.atOne : ℝ) := r.1
    have h : 0 < z.atZero := by exact_mod_cast hl
    refine ⟨Or.inl ⟨h,by exact_mod_cast hu⟩, if_pos h, ?_⟩
    change Covers decode _ (activePart z)
    simpa [Covers, activePart, scale, gate, h, ReluNetworkInference.relu,
      max_eq_right hl.le, max_eq_right hu.le, ← show z = affine w c x from rfl] using
      And.intro l.2 r.2

private theorem linear_sound (s : Valid decode e)
    {W : Fin n → F} {b : F} {X : Fin n → Form F} {w : Fin n → ℚ} {c : ℚ} {x : Fin n → QAffine}
    {R : Form F} (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, Covers decode (X i) (x i)) (hr : linear e W b X = some R) :
    Covers decode R (affine w c x) := by
  simp only [linear, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  split at hr <;> try contradiction
  rename_i B hB
  cases Option.some.inj hr
  rw [DirectedRelu.affine_id] at hA hB
  unfold Covers
  rw [← (endpoints w c x).1, ← (endpoints w c x).2]
  exact ⟨LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero
           (fun i => singleton (hw i)) (fun i => (hx i).1) (singleton hb) hA,
         LinearModelInference.run_encloses s.ops.add s.ops.mul s.zero
           (fun i => singleton (hw i)) (fun i => (hx i).2) (singleton hb) hB⟩

private theorem residual_sound (s : Valid decode e)
    {Y E : Form F} {v : Fin k → ℚ} {c t : ℚ} {T : F} {a : Fin k → QAffine}
    (hy : Covers decode Y (affine v c a)) (ht : decode T = some t)
    (hr : HardwareAffine.combine (m := Id) e.sub Y (constant T) = some E) :
    Covers decode E (affine v (c-t) a) := by
  simp only [HardwareAffine.combine, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  split at hr <;> try contradiction
  rename_i B hB
  cases Option.some.inj hr
  simpa [Covers, affine, add_sub_assoc] using And.intro
    (s.ops.sub _ _ _ _ _ hA hy.1 (singleton ht)) (s.ops.sub _ _ _ _ _ hB hy.2 (singleton ht))

private theorem second_sound (s : Valid decode e)
    {E D : Form F} {y z : QAffine} {p : Bool} {v : ℚ} {V : F}
    (hp : gate z = if p then 1 else 0) (hv : decode V = some v)
    (he : Covers decode E y) (hr : secondDelta e p V E = some D) :
    Covers decode D (scale (v * gate z) y) := by
  rw [hp]
  cases p
  · cases Option.some.inj (show some (constant e.zero) = some D from hr)
    simpa [Covers, constant, scale] using singleton s.zero
  · simp only [secondDelta, ↓reduceIte, HardwareAffine.scale, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i A hA
    split at hr <;> try contradiction
    rename_i B hB
    cases Option.some.inj hr
    simpa [Covers, scale] using And.intro (s.ops.mul _ _ _ _ _ hA (singleton hv) he.1)
      (s.ops.mul _ _ _ _ _ hB (singleton hv) he.2)

private theorem first_sound (s : Valid decode e)
    {D : Fin k → Form F} {δ : Fin k → QAffine} {z : QAffine} {p : Bool} {H : Form F}
    {u : Fin k → ℚ} {U : Fin k → F}
    (hp : gate z = if p then 1 else 0) (hu : ∀ l, decode (U l) = some (u l))
    (hd : ∀ l, Covers decode (D l) (δ l)) (hr : firstDelta e p U D = some H) :
    Covers decode H (scale (gate z) (affine u 0 δ)) := by
  rw [hp]
  cases p
  · cases Option.some.inj (show some (constant e.zero) = some H from hr)
    simpa [Covers, constant, scale] using singleton s.zero
  · simpa [Covers, scale] using linear_sound s hu
      (show decode e.zero = some ((0:ℚ):ℝ) by simpa using s.zero) hd hr

variable {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {X : Fin n → Form F} {G : Factors F n h k}

structure Represents (decode : F → Option ℝ) (L : Line n h k)
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c : F) (X : Fin n → Form F) (T : F) : Prop where
  weights : ∀ j i, decode (W j i) = some (L.W j i)
  biases : ∀ j, decode (b j) = some (L.b j)
  second : ∀ l j, decode (U l j) = some (L.U l j)
  offsets : ∀ l, decode (d l) = some (L.d l)
  readout : ∀ l, decode (v l) = some (L.v l)
  bias : decode c = some L.c
  inputs : ∀ i, Covers decode (X i) (L.X i)
  target : decode T = some L.target

variable {L : Line n h k}

theorem factors_sound (s : Valid decode e) (m : Represents decode L W b U d v c X T)
    (hr : factors e W b U d v c X T = some G) :
    L.Safe ∧ ∀ q, Covers decode (G q).1 (L.factors q).1 ∧
                  Covers decode (G q).2 (L.factors q).2 := by
  simp only [factors, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  have ha := fun j => row_sound s (m.weights j) (m.biases j) m.inputs
    (DirectedRelu.collect_sound hA j)
  have act : ∀ j, Covers decode (A j).2 (L.a₁ j) := fun j => (ha j).2.2
  split at hr <;> try contradiction
  rename_i B hB
  have hb := fun l => row_sound s (m.second l) (m.offsets l) act
    (DirectedRelu.collect_sound hB l)
  have out : ∀ l, Covers decode (B l).2 (L.a₂ l) := fun l => (hb l).2.2
  split at hr <;> try contradiction
  rename_i Y hY
  split at hr <;> try contradiction
  rename_i E hE
  have err : Covers decode E L.residual :=
    residual_sound s (linear_sound s m.readout m.bias out hY) m.target hE
  split at hr <;> try contradiction
  rename_i D hD
  have hd : ∀ l, Covers decode (D l) (L.delta₂ l) := fun l =>
    second_sound s (hb l).2.1 (m.readout l) err (DirectedRelu.collect_sound hD l)
  split at hr <;> try contradiction
  rename_i H hH
  have hh : ∀ j, Covers decode (H j) (L.delta₁ j) := fun j =>
    first_sound s (ha j).2.1 (fun l => m.second l j) hd (DirectedRelu.collect_sound hH j)
  cases Option.some.inj hr
  have one : Covers decode (constant e.one) ⟨1,1⟩ := by
    simpa [Covers, constant] using singleton s.one
  refine ⟨⟨fun j => (ha j).1, fun l => (hb l).1⟩, ?_⟩
  rintro (⟨j,i⟩ | ⟨j⟩ | ⟨l,j⟩ | ⟨l⟩ | ⟨l⟩ | _)
  · exact ⟨hh j, m.inputs i⟩
  · exact ⟨hh j, one⟩
  · exact ⟨hd l, act j⟩
  · exact ⟨hd l, one⟩
  · exact ⟨err, out l⟩
  · exact ⟨err, one⟩

theorem zeroBound_sound (s : Valid decode e) {B : Bounds F} {x : ℝ} (h : Contains decode B x) (z : zeroBound e B = true) :
    x = 0 := by
  obtain ⟨l,u,hl,hu,hx⟩ := h
  simp only [zeroBound, Bool.and_eq_true] at z
  have lo : ¬l < 0 := by
    intro h
    simp [(s.lt _ _ _ _ hl s.zero).mpr h] at z
  have hi : ¬0 < u := by
    intro h
    simp [(s.lt _ _ _ _ s.zero hu).mpr h] at z
  exact le_antisymm (hx.2.trans (le_of_not_gt hi)) ((le_of_not_gt lo).trans hx.1)

private theorem zero_value (s : Valid decode e) {I : Form F} {a : QAffine}
    (ha : Covers decode I a) (hz : zeroForm e I = true) (t : ℝ) : a.value t = 0 := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true _ _ |>.mp hz
  simp [QAffine.value, zeroBound_sound s ha.1 h0, zeroBound_sound s ha.2 h1]

theorem nested (s : Valid decode e) {I J : Form F} {a b : QAffine} {depth : ℕ} {P : Bounds F}
    (ha : Covers decode I a) (hb : Covers decode J b) (hp : enclose e I J depth = some P) :
    ∃ R, enclose e I J (depth+1) = some R ∧ ∀ x, Contains decode R x → Contains decode P x := by
  unfold enclose at hp ⊢
  split at hp <;> rename_i h <;> simp only [h, ↓reduceIte]
  · exact ⟨P,hp,fun _ h => h⟩
  · exact DirectedRefinement.nested s.ops ha hb hp

theorem product_sound (s : Valid decode e) {I J : Form F} {a b : QAffine} {depth : ℕ}
    {R : Bounds F} (ha : Covers decode I a) (hb : Covers decode J b)
    (hr : enclose e I J depth = some R) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Contains decode R (GradientProduct.value a b t) := by
  unfold enclose at hr
  split at hr
  · rename_i hz
    cases Option.some.inj (show some (point e.zero) = some R from hr)
    rcases Bool.or_eq_true _ _ |>.mp hz with left | right
    · simpa [GradientProduct.value, zero_value s ha left t] using singleton s.zero
    · simpa [GradientProduct.value, zero_value s hb right t] using singleton s.zero
  · exact refine_sound s.ops ha hb hr t ht

/-- For the binary64 adapter use DirectedTwoHidden.binary64_sound for the
sign certificate. Directed arithmetic and decoding remain explicit premises. -/
theorem enclose_sound (s : Valid decode e) (m : Represents decode L W b U d v c X T)
    (hg : factors e W b U d v c X T = some G) (q : Coord n h k) {depth : ℕ} {R : Bounds F}
    (hr : enclose e (G q).1 (G q).2 depth = some R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasFDerivAt (loss (L.input t) L.target)
      (pairing (gradient L.params (L.input t) L.target)) L.params ∧
    Contains decode R (L.coeff q t) := by
  obtain ⟨safe,h⟩ := factors_sound s m hg
  obtain ⟨deriv,eq⟩ := L.factors_sound safe ht
  rw [eq q]
  refine ⟨deriv, ?_⟩
  exact product_sound s (h q).1 (h q).2 hr t ht

end GeneralizedIntervalArithmetic.DirectedGradient
