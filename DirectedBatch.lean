import ReluBatch
import ExactSign
import DirectedBatchProgram

namespace GeneralizedIntervalArithmetic.DirectedBatch
open HardwareAddition HardwareIntervalOps DirectedBatchProgram ReluBackprop ReluBatch

variable {F : Type} {decode : F → Option ℝ} {n h k : ℕ}
    {add div : Bounds F → Bounds F → Option (Bounds F)} {zero one : F}

def Encloses (decode : F → Option ℝ) (A : Grad F n h) (g : Params n h) : Prop :=
  (∀ j i, Contains decode ((A.1 j).dw i) (g.1 j i)) ∧
  (∀ j, Contains decode (A.1 j).db (g.2.1 j)) ∧
  (∀ j, Contains decode (A.1 j).dv (g.2.2.1 j)) ∧
  Contains decode A.2 g.2.2.2

private def constant (x : ℝ) : Params n h := (fun _ _ => x, fun _ => x, fun _ => x, x)

private theorem fill_sound {b : Bounds F} {x : ℝ} (hx : Contains decode b x) :
    Encloses (n := n) (h := h) decode (fill b) (constant x) :=
  ⟨fun _ _ => hx, fun _ => hx, fun _ => hx, hx⟩

private def combine (f : ℝ → ℝ → ℝ) (a b : Params n h) : Params n h :=
  (fun j i => f (a.1 j i) (b.1 j i), fun j => f (a.2.1 j) (b.2.1 j),
    fun j => f (a.2.2.1 j) (b.2.2.1 j), f a.2.2.2 b.2.2.2)

private theorem zip_sound {op : Bounds F → Bounds F → Option (Bounds F)} {f : ℝ → ℝ → ℝ}
    (hop : OpSound decode op f) {A B C : Grad F n h} {a b : Params n h}
    (ha : Encloses decode A a) (hb : Encloses decode B b)
    (hr : zipGrad (m := Id) op A B = some C) :
    Encloses decode C (combine f a b) := by
  simp only [zipGrad, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i rows hrows
  split at hr <;> try contradiction
  rename_i dc hdc
  cases Option.some.inj hr
  have each (j : Fin h) :
      (∀ i, Contains decode ((rows j).dw i) (f (a.1 j i) (b.1 j i))) ∧
      Contains decode (rows j).db (f (a.2.1 j) (b.2.1 j)) ∧
      Contains decode (rows j).dv (f (a.2.2.1 j) (b.2.2.1 j)) := by
    have hj := DirectedRelu.collect_sound hrows j
    simp only [zipRow, Bind.bind, Pure.pure] at hj
    split at hj <;> try contradiction
    rename_i dw hdw
    split at hj <;> try contradiction
    rename_i db hdb
    split at hj <;> try contradiction
    rename_i dv hdv
    rw [← Option.some.inj hj]
    exact ⟨fun i => hop _ _ _ _ _ (DirectedRelu.collect_sound hdw i) (ha.1 j i) (hb.1 j i),
      hop _ _ _ _ _ hdb (ha.2.1 j) (hb.2.1 j),
      hop _ _ _ _ _ hdv (ha.2.2.1 j) (hb.2.2.1 j)⟩
  exact ⟨fun j => (each j).1, fun j => (each j).2.1, fun j => (each j).2.2,
    hop _ _ _ _ _ hdc ha.2.2.2 hb.2.2.2⟩

/-- Success preserves a per-example proposition as well as the accumulated bounds. -/
private theorem accumulate_sound (ha : OpSound decode add (· + ·))
    {sample : Fin k → Option (Grad F n h)} {g : Fin k → Params n h} {P : Fin k → Prop}
    (hs : ∀ i r, sample i = some r → P i ∧ Encloses decode r (g i))
    {A R : Grad F n h} {a : Params n h} (hA : Encloses decode A a)
    (hr : accumulate (m := Id) add sample A = some R) :
    (∀ i, P i) ∧ Encloses decode R (a + ∑ i, g i) := by
  induction k generalizing a A with
  | zero =>
    have he : A = R := Option.some.inj hr
    subst R
    exact ⟨fun i => Fin.elim0 i, by simpa using hA⟩
  | succ k ih =>
    simp only [accumulate, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i r hr0
    split at hr <;> try contradiction
    rename_i N hN
    obtain ⟨hp, hg⟩ := hs 0 r hr0
    have hn : Encloses decode N (a + g 0) := zip_sound ha hA hg hN
    obtain ⟨hall, hout⟩ := ih (P := fun i => P i.succ) (g := fun i => g i.succ)
      (fun i => hs i.succ) hn hr
    rw [Fin.sum_univ_succ, ← add_assoc]
    exact ⟨Fin.cases hp hall, hout⟩

theorem count_sound (ha : OpSound decode add (· + ·)) (hz : decode zero = some 0)
    (ho : decode one = some 1) {D : Bounds F}
    (hr : count (m := Id) add zero one k = some D) : Contains decode D (k : ℝ) := by
  induction k generalizing D with
  | zero =>
    cases Option.some.inj (show some (⟨zero, zero⟩ : Bounds F) = some D from hr)
    rw [Nat.cast_zero]
    exact ⟨0, 0, hz, hz, le_rfl, le_rfl⟩
  | succ k ih =>
    simp only [count, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i c hc
    rw [Nat.cast_succ]
    exact ha _ _ _ _ _ hr (ih hc) ⟨1, 1, ho, ho, le_rfl, le_rfl⟩

/-- The contract for a single pass includes differentiability, so aggregation
does not need an additional premise about the masks. -/
def SampleSound (decode : F → Option ℝ) (p : Params n h) (X : Fin k → Fin n → ℝ)
    (t : Fin k → ℝ) (sample : Fin k → Option (Grad F n h)) : Prop :=
  ∀ i r, sample i = some r →
    HasFDerivAt (loss (X i) (t i)) (pairing (gradient p (X i) (t i))) p ∧
    Encloses decode r (gradient p (X i) (t i))

variable {p : Params n h} {X : Fin k → Fin n → ℝ} {t : Fin k → ℝ}
    {sample : Fin k → Option (Grad F n h)} {R : Grad F n h}

theorem sum_encloses (ha : OpSound decode add (· + ·)) (hz : decode zero = some 0)
    (hs : SampleSound decode p X t sample)
    (hr : sum (m := Id) add zero sample = some R) :
    HasFDerivAt (sumLoss X t) (pairing (sumGradient X t p)) p ∧
    Encloses decode R (sumGradient X t p) := by
  have h0 : Encloses decode (fill ⟨zero, zero⟩) (0 : Params n h) :=
    fill_sound (x := 0) ⟨0, 0, hz, hz, le_rfl, le_rfl⟩
  obtain ⟨hd, hg⟩ := accumulate_sound ha (g := fun i => gradient p (X i) (t i))
    (P := fun i => HasFDerivAt (loss (X i) (t i)) (pairing (gradient p (X i) (t i))) p)
    hs h0 hr
  rw [zero_add] at hg
  exact ⟨sum_deriv X t p hd, hg⟩

theorem mean_empty (s : Fin 0 → Option (Grad F n h)) :
    mean (m := Id) add div zero one s = none := rfl

theorem mean_encloses [NeZero k] (ha : OpSound decode add (· + ·))
    (hd : OpSound decode div (· / ·)) (hz : decode zero = some 0) (ho : decode one = some 1)
    (hs : SampleSound decode p X t sample)
    (hr : mean (m := Id) add div zero one sample = some R) :
    HasFDerivAt (meanLoss X t) (pairing (meanGradient X t p)) p ∧
    Encloses decode R (meanGradient X t p) := by
  simp only [mean, NeZero.ne k, ↓reduceIte, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i G hG
  split at hr <;> try contradiction
  rename_i D hD
  obtain ⟨hder, hg⟩ := sum_encloses ha hz hs hG
  refine ⟨mean_deriv X t p hder, ?_⟩
  have he : meanGradient X t p = combine (· / ·) (sumGradient X t p) (constant (k : ℝ)) := by
    ext <;> simp [meanGradient, combine, constant, div_eq_inv_mul]
  rw [he]
  exact zip_sound hd hg (fill_sound (count_sound ha hz ho hD)) hr

open Binary64

/-- Instantiate both aggregation theorems with the binary64 pass, using the
same decoded parameters for every box. The masks may differ between boxes. -/
theorem exactSign_samples (bits : F → Word)
    {mul sub : Bounds F → Bounds F → Option (Bounds F)}
    {mx : F → F → F} {lt : F → F → Bool}
    (ha : OpSound (real ∘ bits) add (· + ·)) (hm : OpSound (real ∘ bits) mul (· * ·))
    (hs : OpSound (real ∘ bits) sub (· - ·))
    (hmax : HardwareMultiplication.SelectSound (real ∘ bits) mx max)
    (hl : HardwareDivision.CompareSound (real ∘ bits) lt) (hz : real (bits zero) = some 0)
    {W : Fin h → Fin n → F} {B V : Fin h → F} {C : F}
    {I : Fin k → Fin n → Bounds F} {T : Fin k → F}
    (hw : ∀ j i, real (bits (W j i)) = some (p.1 j i))
    (hb : ∀ j, real (bits (B j)) = some (p.2.1 j))
    (hv : ∀ j, real (bits (V j)) = some (p.2.2.1 j))
    (hc : real (bits C) = some p.2.2.2)
    (hx : ∀ a i, Contains (real ∘ bits) (I a i) (X a i))
    (ht : ∀ a, real (bits (T a)) = some (t a)) :
    SampleSound (real ∘ bits) p X t (fun a =>
      ExactSignProgram.run (m := Id) add mul sub mx lt zero bits W B V C (I a) (T a)) := by
  rintro a ⟨r, d⟩ hr
  exact ExactSign.run_encloses bits ha hm hs hmax hl hz p (X a) (t a)
    hw hb hv hc (hx a) (ht a) hr

end GeneralizedIntervalArithmetic.DirectedBatch
