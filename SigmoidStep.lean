import SigmoidBatch

namespace GeneralizedIntervalArithmetic.SigmoidStep
open SigmoidBatch SigmoidBackprop
open IntervalDotProduct (InBox)
open SigmoidGradient (Contains real)

variable {n h k : ℕ}

/-- All coefficients use the gradient at the same old parameter vector. -/
noncomputable def step (η : ℝ) (r : Reduction k) (X : Fin k → Fin n → ℝ)
    (t : Fin k → ℝ) (p : Params ℝ n h) : Params ℝ n h :=
  p - η • grad r X t p

private theorem point (q : ℚ) : (QInterval.point q).Contains q := ⟨le_rfl,le_rfl⟩

/-- Outward dyadic compression limits the input size of the next sigmoid. -/
def updateInterval (bits : ℕ) (η : ℚ) (p g : QInterval) : QInterval :=
  let z := p.sub ((QInterval.point η).mul g)
  ⟨SigmoidBounds.down bits z.lo,SigmoidBounds.up bits z.hi,
    (SigmoidBounds.down_le _ _).trans (z.ordered.trans (SigmoidBounds.le_up _ _))⟩

theorem updateInterval_sound (bits : ℕ) (η : ℚ) {p g : QInterval} {a d : ℝ}
    (hp : p.Contains a) (hg : g.Contains d) :
    (updateInterval bits η p g).Contains (a - (η : ℝ) * d) := by
  have hz := sub_encloses hp (mul_encloses (point η) hg)
  exact ⟨(Rat.cast_le.mpr (SigmoidBounds.down_le _ _)).trans hz.1,
    hz.2.trans (Rat.cast_le.mpr (SigmoidBounds.le_up _ _))⟩

def updated (bits : ℕ) (η p : ℚ) (g : QInterval) : QInterval :=
  updateInterval bits η (.point p) g

theorem updated_sound (bits : ℕ) (η p : ℚ) {g : QInterval} {d : ℝ} (hg : g.Contains d) :
    (updated bits η p g).Contains ((p : ℝ) - (η : ℝ) * d) :=
  updateInterval_sound bits η (point p) hg

/-- A parameter box can be fed back into the next gradient evaluation. -/
@[inline]
def boxStep (degree bits : ℕ) (η : ℚ) (r : Reduction k) (P : Params QInterval n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) : Params QInterval n h :=
  let b := runBox degree bits r P X t
  let f := fun q => updateInterval bits η (select (.point 0) P q) (b q)
  (fun i => f (.direct i),fun j i => f (.weight j i),fun j => f (.bias j),
    fun j => f (.readout j),f .offset)

theorem boxStep_sound (degree bits : ℕ) (η : ℚ) (r : Reduction k)
    {P : Params QInterval n h} {p : Params ℝ n h} (hp : Contains P p)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ) :
    Contains (boxStep degree bits η r P X t) (step η r x (fun i => t i) p) := by
  have hs (q : Entry n h) : (select (.point 0) P q).Contains (select 0 p q) := by
    obtain ⟨d,w,b,v,c⟩ := hp
    cases q with
    | objective => simp [select,QInterval.point,QInterval.Contains]
    | direct i => exact d i
    | weight j i => exact w j i
    | bias j => exact b j
    | readout j => exact v j
    | offset => exact c
  have f := fun q => updateInterval_sound bits η (hs q) (runBox_sound degree bits r hp hx t q)
  exact ⟨fun i => f (.direct i),fun j i => f (.weight j i),fun j => f (.bias j),
    fun j => f (.readout j),f .offset⟩

@[inline]
def stepBounds (degree bits : ℕ) (η : ℚ) (r : Reduction k) (p : Params ℚ n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) : Params QInterval n h :=
  boxStep degree bits η r (SigmoidGradient.singleton p) X t

theorem step_sound (degree bits : ℕ) (η : ℚ) (r : Reduction k) (p : Params ℚ n h)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ) :
    Contains (stepBounds degree bits η r p X t) (step η r x (fun i => t i) (real p)) :=
  boxStep_sound degree bits η r (SigmoidGradient.singleton_sound p) hx t

/-- A new forward pass with interval parameters and interval inputs. -/
def prediction (degree bits : ℕ) (P : Params QInterval n h) (X : Fin n → QInterval) :
    QInterval :=
  let a := fun j => SigmoidBounds.bounds degree bits
    ((IntervalDotProduct.bounds (P.2.1 j) X).add (P.2.2.1 j))
  let z := (IntervalDotProduct.bounds P.1 X).add
    ((IntervalDotProduct.bounds P.2.2.2.1 a).add P.2.2.2.2)
  SigmoidBounds.bounds degree bits z

theorem prediction_sound (degree bits : ℕ) {P : Params QInterval n h} {p : Params ℝ n h}
    (hp : Contains P p) {X : Fin n → QInterval} {x : Fin n → ℝ} (hx : InBox X x) :
    (prediction degree bits P X).Contains (predict p x) := by
  obtain ⟨d,w,b,v,c⟩ := hp
  exact SigmoidBounds.sound degree bits (add_encloses (IntervalDotProduct.sound d hx)
    (add_encloses (IntervalDotProduct.sound v fun j =>
      SigmoidBounds.sound degree bits (add_encloses (IntervalDotProduct.sound (w j) hx) (b j))) c))

def evaluate (degree bits : ℕ) (r : Reduction k) (P : Params QInterval n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) : QInterval :=
  (QInterval.point (factor r)).mul (total fun i =>
    lossBounds (prediction degree bits P (X i)) (t i))

theorem evaluate_sound (degree bits : ℕ) (r : Reduction k) {P : Params QInterval n h}
    {p : Params ℝ n h} (hp : Contains P p) {X : Fin k → Fin n → QInterval}
    {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i)) (t : Fin k → ℚ) :
    (evaluate degree bits r P X t).Contains (objective r x (fun i => t i) p) :=
  mul_encloses (point _) (total_sound (fun i =>
    loss_sound (prediction_sound degree bits hp (hx i)) (t i)))

/-- A strict gap between the two enclosures certifies a finite step.
The same training examples and targets are used on both sides. -/
theorem decreases (degree bits : ℕ) (η : ℚ) (r : Reduction k) (p : Params ℚ n h)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ)
    (gap : (evaluate degree bits r (stepBounds degree bits η r p X t) X t).hi <
      (run degree bits r p X t .objective).lo) :
    let L := objective r x (fun i => t i)
    L (step η r x (fun i => t i) (real p)) < L (real p) :=
  lt_of_le_of_lt (evaluate_sound degree bits r (step_sound degree bits η r p hx t) hx t).2
    (lt_of_lt_of_le (Rat.cast_lt.mpr gap) (run_sound degree bits r p hx t .objective).1)

end GeneralizedIntervalArithmetic.SigmoidStep
