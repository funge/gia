import SigmoidBackprop
import SigmoidBounds

namespace GeneralizedIntervalArithmetic.SigmoidGradient
open SigmoidBackprop
open IntervalDotProduct (InBox)

variable {n h : ℕ}

noncomputable def real (p : Params ℚ n h) := SigmoidBackprop.map (fun v : ℚ => (v:ℝ)) p

/-- Use the distance to 1/2 so a box straddling the steepest point
of the sigmoid still has derivative upper bound 1/4. -/
def slopeBounds (a : QInterval) : QInterval :=
  let t := (a.sub (.point (1/2))).abs
  (QInterval.point (1/4)).sub (t.mul t)

private theorem point (q : ℚ) : (QInterval.point q).Contains q := ⟨le_rfl,le_rfl⟩

theorem slope_sound {a : QInterval} {x : ℝ} (hx : a.Contains x) :
    (slopeBounds a).Contains (SigmoidBackprop.slope x) := by
  have h := abs_encloses (sub_encloses hx (point (1/2)))
  convert sub_encloses (point (1/4)) (mul_encloses h h) using 1
  rw [← sq,sq_abs]
  unfold SigmoidBackprop.slope
  push_cast
  ring

structure Result (n h : ℕ) where
  prediction : QInterval
  grad : Params QInterval n h

/-- Every real coordinate is enclosed, for the same input and target. -/
def Contains (B : Params QInterval n h) (g : Params ℝ n h) : Prop :=
  InBox B.1 g.1 ∧ (∀ j, InBox (B.2.1 j) (g.2.1 j)) ∧
    InBox B.2.2.1 g.2.2.1 ∧ InBox B.2.2.2.1 g.2.2.2.1 ∧
    B.2.2.2.2.Contains g.2.2.2.2

/-- The same hidden activations supply the output and backward pass.
Only the activation endpoints are rounded to the chosen dyadic grid. -/
def run (degree bits : ℕ) (p : Params ℚ n h) (X : Fin n → QInterval)
    (target : ℚ) : Result n h :=
  let a := Vector.ofFn fun j => SigmoidBounds.bounds degree bits
    (LinearModelInference.bounds (p.2.1 j) (p.2.2.1 j) X)
  let z := (IntervalDotProduct.weightedBounds p.1 X).add
    (LinearModelInference.bounds p.2.2.2.1 p.2.2.2.2 fun j => a[j])
  let y := SigmoidBounds.bounds degree bits z
  let δ := (y.sub (.point target)).mul (slopeBounds y)
  let d := Vector.ofFn fun j => (δ.mul (.point (p.2.2.2.1 j))).mul (slopeBounds a[j])
  ⟨y,fun i => δ.mul (X i), fun j i => d[j].mul (X i), fun j => d[j],
    fun j => δ.mul a[j], δ⟩

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem run_sound (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : InBox X x) (target : ℚ) :
    let B := run degree bits p X target
    B.prediction.Contains (predict (real p) x) ∧
      Contains B.grad (gradient (real p) x target) := by
  let a := Vector.ofFn fun j => SigmoidBounds.bounds degree bits
    (LinearModelInference.bounds (p.2.1 j) (p.2.2.1 j) X)
  have ha : InBox (fun j => a[j]) (SigmoidBackprop.hidden (real p) x) := by
    intro j
    simp only [a,get]
    exact SigmoidBounds.sound degree bits (LinearModelInference.sound (p.2.1 j) (p.2.2.1 j) hx)
  let z := (IntervalDotProduct.weightedBounds p.1 X).add
    (LinearModelInference.bounds p.2.2.2.1 p.2.2.2.2 fun j => a[j])
  have hz : z.Contains (logit (real p) x) :=
    add_encloses (IntervalDotProduct.weighted_sound p.1 hx)
      (LinearModelInference.sound p.2.2.2.1 p.2.2.2.2 ha)
  let y := SigmoidBounds.bounds degree bits z
  have hy : y.Contains (predict (real p) x) := SigmoidBounds.sound degree bits hz
  let δ := (y.sub (.point target)).mul (slopeBounds y)
  have hδ : δ.Contains (gradient (real p) x target).2.2.2.2 :=
    mul_encloses (sub_encloses hy (point target)) (slope_sound hy)
  let d := Vector.ofFn fun j => (δ.mul (.point (p.2.2.2.1 j))).mul (slopeBounds a[j])
  have hd : InBox (fun j => d[j]) (gradient (real p) x target).2.2.1 := by
    intro j
    simp only [d,get]
    exact mul_encloses (mul_encloses hδ (point (p.2.2.2.1 j))) (slope_sound (ha j))
  exact ⟨hy,fun i => mul_encloses hδ (hx i),fun j i => mul_encloses (hd j) (hx i),
    hd,fun j => mul_encloses hδ (ha j),hδ⟩

/-- Enclosure of the coefficients of the joint Fréchet derivative. -/
theorem certified (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : InBox X x) (target : ℚ) :
    ∃ g, HasFDerivAt (loss x target) (pairing g) (real p) ∧
      Contains (run degree bits p X target).grad g :=
  ⟨_,hasFDerivAt_loss _ _ _,(run_sound degree bits p hx target).2⟩

end GeneralizedIntervalArithmetic.SigmoidGradient
