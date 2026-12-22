import GradientRefinement
import ReluTwoHidden

namespace GeneralizedIntervalArithmetic.GradientLine
open ReluTwoHidden
open ReluNetworkInference (relu)
open ReluBackprop (mask)

variable {n h k : ℕ}

/-- One shared parameter for all input coordinates, with fixed rational
parameters (including every finite decoded binary64 network). -/
structure Line (n h k : ℕ) where
  X : Fin n → QAffine
  W : Fin h → Fin n → ℚ
  b : Fin h → ℚ
  U : Fin k → Fin h → ℚ
  d : Fin k → ℚ
  v : Fin k → ℚ
  c : ℚ
  target : ℚ

def affine (w : Fin n → ℚ) (b : ℚ) (X : Fin n → QAffine) : QAffine :=
  ⟨(∑ i, w i * (X i).atZero) + b, (∑ i, w i * (X i).atOne) + b⟩

def scale (w : ℚ) (a : QAffine) : QAffine := ⟨w * a.atZero, w * a.atOne⟩
def gate (a : QAffine) : ℚ := if 0 < a.atZero then 1 else 0
def activePart (a : QAffine) := scale (gate a) a

def Strict (a : QAffine) : Prop :=
  (0 < a.atZero ∧ 0 < a.atOne) ∨ (a.atZero < 0 ∧ a.atOne < 0)

instance (a : QAffine) : Decidable (Strict a) := by unfold Strict; infer_instance

theorem affine_value (w : Fin n → ℚ) (b : ℚ) (X : Fin n → QAffine) (t : ℝ) :
    (affine w b X).value t =
      LinearModelInference.predict (fun i => w i) b (fun i => (X i).value t) := by
  simp [affine, QAffine.value, LinearModelInference.predict, IntervalDotProduct.dot,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm]
  ring

theorem scale_value (w : ℚ) (a : QAffine) (t : ℝ) :
    (scale w a).value t = w * a.value t := by
  simp [scale, QAffine.value]
  ring

theorem strict_value {a : QAffine} (ha : Strict a) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a.value t ≠ 0 ∧ (gate a : ℝ) = mask (a.value t) ∧
    (activePart a).value t = relu (a.value t) := by
  have h := linear_hull_encloses ht ((linear_exact_contains a t _).mpr rfl)
  simp only [LinearInterval.hull, LinearInterval.exact, QInterval.Contains] at h
  rw [activePart, scale_value]
  rcases ha with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have hp : 0 < a.value t := lt_of_lt_of_le (by exact_mod_cast lt_min h0 h1) h.1
    simp [gate, mask, relu, h0, hp, hp.ne', max_eq_right hp.le]
  · have hn : a.value t < 0 := lt_of_le_of_lt h.2 (by exact_mod_cast max_lt h0 h1)
    simp [gate, mask, relu, not_lt_of_ge h0.le, not_lt_of_ge hn.le, hn.ne, max_eq_left hn.le]

namespace Line
variable (L : Line n h k)

noncomputable def params : Params n h k :=
  ((fun j i => L.W j i, fun j => L.b j), fun l j => L.U l j,
    fun l => L.d l, fun l => L.v l, L.c)

noncomputable def input (t : ℝ) (i : Fin n) := (L.X i).value t

def z₁ (j : Fin h) := affine (L.W j) (L.b j) L.X
def a₁ (j : Fin h) := activePart (L.z₁ j)
def z₂ (l : Fin k) := affine (L.U l) (L.d l) L.a₁
def a₂ (l : Fin k) := activePart (L.z₂ l)

def Safe : Prop := (∀ j, Strict (L.z₁ j)) ∧ (∀ l, Strict (L.z₂ l))

instance : Decidable L.Safe := by unfold Safe; infer_instance

def residual := affine L.v (L.c - L.target) L.a₂
def delta₂ (l : Fin k) := scale (L.v l * gate (L.z₂ l)) L.residual
def delta₁ (j : Fin h) :=
  scale (gate (L.z₁ j)) (affine (fun l => L.U l j) 0 L.delta₂)

end Line

inductive Coord (n h k : ℕ) where
  | weight₁ (j : Fin h) (i : Fin n)
  | bias₁ (j : Fin h)
  | weight₂ (l : Fin k) (j : Fin h)
  | bias₂ (l : Fin k)
  | output (l : Fin k)
  | bias

noncomputable def Coord.get (q : Coord n h k) (g : Params n h k) : ℝ :=
  match q with
  | .weight₁ j i => g.1.1 j i
  | .bias₁ j => g.1.2 j
  | .weight₂ l j => g.2.1 l j
  | .bias₂ l => g.2.2.1 l
  | .output l => g.2.2.2.1 l
  | .bias => g.2.2.2.2

namespace Line
variable (L : Line n h k)

def factors (q : Coord n h k) : QAffine × QAffine :=
  match q with
  | .weight₁ j i => (L.delta₁ j, L.X i)
  | .bias₁ j => (L.delta₁ j, ⟨1,1⟩)
  | .weight₂ l j => (L.delta₂ l, L.a₁ j)
  | .bias₂ l => (L.delta₂ l, ⟨1,1⟩)
  | .output l => (L.residual, L.a₂ l)
  | .bias => (L.residual, ⟨1,1⟩)

noncomputable def coeff (q : Coord n h k) (t : ℝ) :=
  q.get (gradient L.params (L.input t) L.target)

/-- Strict tests on both endpoints of each affine row certify a single mask
pattern along the whole line. All six blocks use the same parameter. -/
theorem factors_sound (hs : L.Safe) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasFDerivAt (loss (L.input t) L.target)
      (pairing (gradient L.params (L.input t) L.target)) L.params ∧
    ∀ q, L.coeff q t = GradientProduct.value (L.factors q).1 (L.factors q).2 t := by
  have h1 (j : Fin h) :
      firstPreactivation L.params (L.input t) j ≠ 0 ∧
      (gate (L.z₁ j) : ℝ) = mask (firstPreactivation L.params (L.input t) j) ∧
      (L.a₁ j).value t = firstActivation L.params (L.input t) j := by
    have e := strict_value (hs.1 j) ht
    rw [show (L.z₁ j).value t = firstPreactivation L.params (L.input t) j from
      affine_value _ _ _ _] at e
    exact e
  have h2 (l : Fin k) :
      secondPreactivation L.params (L.input t) l ≠ 0 ∧
      (gate (L.z₂ l) : ℝ) = mask (secondPreactivation L.params (L.input t) l) ∧
      (L.a₂ l).value t = relu (secondPreactivation L.params (L.input t) l) := by
    have e := strict_value (hs.2 l) ht
    have hz : (L.z₂ l).value t = secondPreactivation L.params (L.input t) l := by
      rw [z₂, affine_value, funext (fun j => (h1 j).2.2)]
      rfl
    rw [hz] at e
    exact e
  have he : L.residual.value t = predict L.params (L.input t) - L.target := by
    rw [residual, affine_value, funext (fun l => (h2 l).2.2)]
    change _ + ((L.c - L.target : ℚ) : ℝ) = (_ + (L.c : ℝ)) - L.target
    rw [Rat.cast_sub, add_sub_assoc]
    rfl
  let db := fun l => (predict L.params (L.input t) - L.target) *
    (L.v l : ℝ) * mask (secondPreactivation L.params (L.input t) l)
  have hd (l : Fin k) : (L.delta₂ l).value t = db l := by
    rw [delta₂, scale_value, Rat.cast_mul, (h2 l).2.1, he]
    unfold db
    ring
  have hb (j : Fin h) : (L.delta₁ j).value t = firstDelta L.params (L.input t) L.target j := by
    rw [delta₁, scale_value, (h1 j).2.1, affine_value, funext hd, firstDelta_eq,
      LinearModelInference.predict, Rat.cast_zero, add_zero, IntervalDotProduct.dot, mul_comm]
    exact congrArg (· * mask (firstPreactivation L.params (L.input t) j))
      (Finset.sum_congr rfl fun l _ => mul_comm (L.U l j : ℝ) (db l))
  have one : (QAffine.mk 1 1).value t = 1 := by simp [QAffine.value]
  refine ⟨hasFDerivAt_loss _ _ _ (fun j => (h1 j).1) (fun l => (h2 l).1), ?_⟩
  intro q
  cases q with
  | weight₁ j i => exact congrArg (· * (L.X i).value t) (hb j).symm
  | bias₁ j => simp only [factors, GradientProduct.value, one, mul_one, hb]; rfl
  | weight₂ l j => simp only [factors, GradientProduct.value, hd, (h1 j).2.2]; rfl
  | bias₂ l => simp only [factors, GradientProduct.value, one, mul_one, hd]; rfl
  | output l => simp only [factors, GradientProduct.value, he, (h2 l).2.2]; rfl
  | bias => simp only [factors, GradientProduct.value, one, mul_one, he]; rfl

theorem exact_range (hs : L.Safe) (q : Coord n h k) :
    GradientWidth.Exact (Set.Icc (0:ℝ) 1) (L.coeff q)
      (GradientProduct.range (L.factors q).1 (L.factors q).2) := by
  obtain ⟨he, ⟨l, hl, el⟩, ⟨u, hu, eu⟩⟩ :=
    GradientProduct.exact_range (L.factors q).1 (L.factors q).2
  exact ⟨fun t ht => by rw [(L.factors_sound hs ht).2 q]; exact he t ht,
    ⟨l, hl, ((L.factors_sound hs hl).2 q).trans el⟩,
    ⟨u, hu, ((L.factors_sound hs hu).2 q).trans eu⟩⟩

theorem refine_sound (hs : L.Safe) (q : Coord n h k) (depth : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (GradientRefinement.refine (L.factors q).1 (L.factors q).2 depth).Contains (L.coeff q t) := by
  rw [(L.factors_sound hs ht).2 q]
  exact GradientRefinement.sound _ _ _ _ ht

/-- Reject a line unless both layers pass the strict sign check. -/
def enclose? (q : Coord n h k) (depth : ℕ) : Option QInterval :=
  if L.Safe then some (GradientRefinement.refine (L.factors q).1 (L.factors q).2 depth)
  else none

theorem enclose_sound {q : Coord n h k} {depth : ℕ} {R : QInterval}
    (hr : L.enclose? q depth = some R) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasFDerivAt (loss (L.input t) L.target)
      (pairing (gradient L.params (L.input t) L.target)) L.params ∧ R.Contains (L.coeff q t) := by
  unfold enclose? at hr
  split at hr <;> try contradiction
  rename_i hs
  cases hr
  exact ⟨(L.factors_sound hs ht).1, L.refine_sound hs q depth ht⟩

end Line
end GeneralizedIntervalArithmetic.GradientLine
