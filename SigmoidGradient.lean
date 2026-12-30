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

@[inline]
def singleton (p : Params ℚ n h) : Params QInterval n h :=
  (fun i => .point (p.1 i),fun j i => .point (p.2.1 j i),fun j => .point (p.2.2.1 j),
    fun j => .point (p.2.2.2.1 j),.point p.2.2.2.2)

theorem singleton_sound (p : Params ℚ n h) : Contains (singleton p) (real p) :=
  ⟨fun _ => point _,fun _ _ => point _,fun _ => point _,fun _ => point _,point _⟩

/-- The same hidden activations supply the output and backward pass.
Only the activation endpoints are rounded to the chosen dyadic grid. -/
def runBox (degree bits : ℕ) (p : Params QInterval n h) (X : Fin n → QInterval)
    (target : ℚ) : Result n h :=
  let a := Vector.ofFn fun j => SigmoidBounds.bounds degree bits
    ((IntervalDotProduct.bounds (p.2.1 j) X).add (p.2.2.1 j))
  let z := (IntervalDotProduct.bounds p.1 X).add
    ((IntervalDotProduct.bounds p.2.2.2.1 fun j => a[j]).add p.2.2.2.2)
  let y := SigmoidBounds.bounds degree bits z
  let δ := (y.sub (.point target)).mul (slopeBounds y)
  let d := Vector.ofFn fun j => (δ.mul (p.2.2.2.1 j)).mul (slopeBounds a[j])
  ⟨y,fun i => δ.mul (X i), fun j i => d[j].mul (X i), fun j => d[j],
    fun j => δ.mul a[j], δ⟩

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem runBox_sound (degree bits : ℕ) {p : Params QInterval n h} {θ : Params ℝ n h}
    (hp : Contains p θ) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : InBox X x) (target : ℚ) :
    let B := runBox degree bits p X target
    B.prediction.Contains (predict θ x) ∧
      Contains B.grad (gradient θ x target) := by
  let a := Vector.ofFn fun j => SigmoidBounds.bounds degree bits
    ((IntervalDotProduct.bounds (p.2.1 j) X).add (p.2.2.1 j))
  have ha : InBox (fun j => a[j]) (SigmoidBackprop.hidden θ x) := by
    intro j
    simp only [a,get]
    exact SigmoidBounds.sound degree bits (add_encloses (IntervalDotProduct.sound (hp.2.1 j) hx) (hp.2.2.1 j))
  let z := (IntervalDotProduct.bounds p.1 X).add
    ((IntervalDotProduct.bounds p.2.2.2.1 fun j => a[j]).add p.2.2.2.2)
  have hz : z.Contains (logit θ x) :=
    add_encloses (IntervalDotProduct.sound hp.1 hx)
      (add_encloses (IntervalDotProduct.sound hp.2.2.2.1 ha) hp.2.2.2.2)
  let y := SigmoidBounds.bounds degree bits z
  have hy : y.Contains (predict θ x) := SigmoidBounds.sound degree bits hz
  let δ := (y.sub (.point target)).mul (slopeBounds y)
  have hδ : δ.Contains (gradient θ x target).2.2.2.2 :=
    mul_encloses (sub_encloses hy (point target)) (slope_sound hy)
  let d := Vector.ofFn fun j => (δ.mul (p.2.2.2.1 j)).mul (slopeBounds a[j])
  have hd : InBox (fun j => d[j]) (gradient θ x target).2.2.1 := by
    intro j
    simp only [d,get]
    exact mul_encloses (mul_encloses hδ (hp.2.2.2.1 j)) (slope_sound (ha j))
  exact ⟨hy,fun i => mul_encloses hδ (hx i),fun j i => mul_encloses (hd j) (hx i),
    hd,fun j => mul_encloses hδ (ha j),hδ⟩

def run (degree bits : ℕ) (p : Params ℚ n h) (X : Fin n → QInterval)
    (target : ℚ) : Result n h :=
  runBox degree bits (singleton p) X target

theorem run_sound (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : InBox X x) (target : ℚ) :
    let B := run degree bits p X target
    B.prediction.Contains (predict (real p) x) ∧
      Contains B.grad (gradient (real p) x target) :=
  runBox_sound degree bits (singleton_sound p) hx target

/-- Enclosure of the coefficients of the joint Fréchet derivative. -/
theorem certified (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : InBox X x) (target : ℚ) :
    ∃ g, HasFDerivAt (loss x target) (pairing g) (real p) ∧
      Contains (run degree bits p X target).grad g :=
  ⟨_,hasFDerivAt_loss _ _ _,(run_sound degree bits p hx target).2⟩

end GeneralizedIntervalArithmetic.SigmoidGradient
