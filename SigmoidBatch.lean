import SigmoidBinary64

namespace GeneralizedIntervalArithmetic.SigmoidBatch
open SigmoidBackprop
open IntervalDotProduct (InBox)

variable {k n h : ℕ}

/-- A sum allows an empty batch. A mean requires at least one example. -/
inductive Reduction (k : ℕ) where
  | sum
  | mean [NeZero k]

def factor : Reduction k → ℚ
  | .sum => 1
  | @Reduction.mean _ _ => (k : ℚ)⁻¹

noncomputable section

/-- The same parameters are used at every position, including repeats. -/
def objective (r : Reduction k) (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (p : Params ℝ n h) : ℝ :=
  (factor r : ℝ) * ∑ a, loss (X a) (t a) p

def grad (r : Reduction k) (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (p : Params ℝ n h) : Params ℝ n h :=
  (factor r : ℝ) • ∑ a, gradient p (X a) (t a)

private theorem swap (g d : Params ℝ n h) : pairing g d = pairing d g := by
  simp [pairing,IntervalDotProduct.dot,ReluBackprop.pairing,mul_comm]

theorem hasFDerivAt_objective (r : Reduction k) (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (p : Params ℝ n h) :
    HasFDerivAt (objective r X t) (pairing (grad r X t p)) p := by
  have hd := HasFDerivAt.sum (u := Finset.univ) (fun a _ => hasFDerivAt_loss p (X a) (t a))
  convert hd.const_mul (factor r : ℝ) using 1
  apply ContinuousLinearMap.ext
  intro d
  rw [swap,grad,map_smul,map_sum,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => swap _ _)

end

/-- The scalar slot is the reduced loss. Every other slot is a
coefficient of the derivative with respect to the shared parameters. -/
inductive Entry (n h : ℕ) where
  | objective
  | direct (i : Fin n)
  | weight (j : Fin h) (i : Fin n)
  | bias (j : Fin h)
  | readout (j : Fin h)
  | offset
  deriving DecidableEq

def select {α : Type} (L : α) (g : Params α n h) : Entry n h → α
  | .objective => L
  | .direct i => g.1 i
  | .weight j i => g.2.1 j i
  | .bias j => g.2.2.1 j
  | .readout j => g.2.2.2.1 j
  | .offset => g.2.2.2.2

/-- Square the absolute error to retain a nonnegative lower bound
when the prediction interval straddles the target. -/
def lossBounds (y : QInterval) (t : ℚ) : QInterval :=
  let e := (y.sub (.point t)).abs
  (QInterval.point (1/2)).mul (e.mul e)

private theorem point (q : ℚ) : (QInterval.point q).Contains q := ⟨le_rfl,le_rfl⟩

theorem loss_sound {y : QInterval} {x : ℝ} (hy : y.Contains x) (t : ℚ) :
    (lossBounds y t).Contains ((1/2 : ℝ) * (x-t)^2) := by
  have he := abs_encloses (sub_encloses hy (point t))
  simpa only [← sq,sq_abs,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    mul_encloses (point (1/2)) (mul_encloses he he)

def total (b : Fin k → QInterval) : QInterval :=
  ⟨∑ i, (b i).lo, ∑ i, (b i).hi, Finset.sum_le_sum fun i _ => (b i).ordered⟩

theorem total_sound {b : Fin k → QInterval} {x : Fin k → ℝ} (hx : InBox b x) :
    (total b).Contains (∑ i, x i) := by
  constructor
  · simpa [total] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hx i).1)
  · simpa [total] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hx i).2)

/-- Cache one forward and backward pass per example. Accumulate the
rational intervals before the final conversion to binary64. -/
def runBox (degree bits : ℕ) (r : Reduction k) (p : Params QInterval n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) : Entry n h → QInterval :=
  let rows := Vector.ofFn fun i => SigmoidGradient.runBox degree bits p (X i) (t i)
  fun q => (QInterval.point (factor r)).mul (total fun i =>
    select (lossBounds rows[i].prediction (t i)) rows[i].grad q)

private theorem row_sound (degree bits : ℕ) {p : Params QInterval n h} {θ : Params ℝ n h}
    (hp : SigmoidGradient.Contains p θ)
    {X : Fin n → QInterval} {x : Fin n → ℝ} (hx : InBox X x) (t : ℚ) (q : Entry n h) :
    let row := SigmoidGradient.runBox degree bits p X t
    (select (lossBounds row.prediction t) row.grad q).Contains
      (select (loss x t θ) (gradient θ x t) q) := by
  intro row
  obtain ⟨hy,d,w,b,v,c⟩ := SigmoidGradient.runBox_sound degree bits hp hx t
  cases q <;> simp only [select,loss,row]
  · exact loss_sound hy t
  · exact d _
  · exact w _ _
  · exact b _
  · exact v _
  · exact c

private theorem get {α : Type} (f : Fin k → α) (i : Fin k) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem runBox_sound (degree bits : ℕ) (r : Reduction k) {p : Params QInterval n h} {θ : Params ℝ n h}
    (hp : SigmoidGradient.Contains p θ)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ) (q : Entry n h) :
    let y := fun i => (t i : ℝ)
    (runBox degree bits r p X t q).Contains (select (objective r x y θ) (grad r x y θ) q) := by
  intro y
  have eq : select (objective r x y θ) (grad r x y θ) q =
      (factor r : ℝ) * ∑ i, select (loss (x i) (y i) θ) (gradient θ (x i) (y i)) q := by
    cases q <;> simp [select,objective,grad,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  rw [eq]
  refine mul_encloses (point _) (total_sound ?_)
  intro i
  simp only [get]
  exact row_sound degree bits hp (hx i) (t i) q

def run (degree bits : ℕ) (r : Reduction k) (p : Params ℚ n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) : Entry n h → QInterval :=
  runBox degree bits r (SigmoidGradient.singleton p) X t

theorem run_sound (degree bits : ℕ) (r : Reduction k) (p : Params ℚ n h)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ) (q : Entry n h) :
    let θ := SigmoidGradient.real p
    let y := fun i => (t i : ℝ)
    (run degree bits r p X t q).Contains (select (objective r x y θ) (grad r x y θ) q) :=
  runBox_sound degree bits r (SigmoidGradient.singleton_sound p) hx t q

/-- Sum of squares of the gradient coefficients, excluding the loss.
The product space's default norm need not be the Euclidean norm. -/
def squaredBounds (b : Entry n h → QInterval) : QInterval :=
  let sqr := fun q => (b q).abs.mul (b q).abs
  (total fun i => sqr (.direct i)).add
    ((total fun j => ((total fun i => sqr (.weight j i)).add (sqr (.bias j))).add
      (sqr (.readout j))).add (sqr .offset))

theorem squared_sound {b : Entry n h → QInterval} {L : ℝ} {g : Params ℝ n h}
    (hb : ∀ q, (b q).Contains (select L g q)) :
    (squaredBounds b).Contains (pairing g g) := by
  have sqr (q : Entry n h) : ((b q).abs.mul (b q).abs).Contains
      (select L g q * select L g q) := by
    have ha := abs_encloses (hb q)
    simpa only [← sq,sq_abs] using mul_encloses ha ha
  exact add_encloses (total_sound (fun i => sqr (.direct i)))
    (add_encloses (total_sound (fun j => add_encloses
      (add_encloses (total_sound (fun i => sqr (.weight j i))) (sqr (.bias j)))
      (sqr (.readout j)))) (sqr .offset))

@[inline]
def table (degree bits : ℕ) (r : Reduction k) (p : Params ℚ n h)
    (X : Fin k → Fin n → QInterval) (t : Fin k → ℚ) (tight : Bool := false) :
    GradientOptimal.Lookup (Entry n h) (Option (HardwareAddition.Bounds Binary64.Word)) :=
  let b := run degree bits r p X t
  ⟨fun q => SigmoidBinary64.finish tight (b q)⟩

theorem table_sound (degree bits : ℕ) (r : Reduction k) (p : Params ℚ n h)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ} (hx : ∀ i, InBox (X i) (x i))
    (t : Fin k → ℚ) (tight : Bool := false) :
    let θ := SigmoidGradient.real p
    let y := fun i => (t i : ℝ)
    let g := grad r x y θ
    HasFDerivAt (objective r x y) (pairing g) θ ∧
    ∀ q B, (table degree bits r p X t tight).get q = some B →
      let z := select (objective r x y θ) g q
      HardwareAddition.Contains Binary64.real B z ∧ (tight = true → GradientOptimal.Tightest B {z}) :=
  ⟨hasFDerivAt_objective _ _ _ _,fun q _ hr =>
    SigmoidBinary64.finish_sound (run_sound degree bits r p hx t q) hr⟩

end GeneralizedIntervalArithmetic.SigmoidBatch
