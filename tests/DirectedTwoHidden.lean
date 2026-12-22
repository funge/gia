import DirectedTwoHidden
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedTwoHiddenChecks
open DirectedTwoHiddenProgram HardwareAddition ReluTwoHidden

/-- Both hidden layers and the readout are scalar identities on [1,2]. -/
noncomputable def identityNet : Params 1 1 1 :=
  ((fun _ _ => 1, fun _ => 0), fun _ _ => 1, fun _ => 0, fun _ => 1, 0)

noncomputable def coefficient (x : ℝ) :=
  (gradient identityNet (fun _ => x) 3).1.1 0 0

theorem formula (x : ℝ) (hx : 1 ≤ x) : coefficient x = (x - 3) * x := by
  have hp : 0 < x := by linarith
  simp [coefficient, gradient, firstDelta_eq, predict, secondPreactivation, firstActivation,
    firstPreactivation, ReluBackprop.preactivation, ReluBackprop.predict, identityNet,
    LinearModelInference.predict, IntervalDotProduct.dot, ReluBackprop.mask,
    ReluNetworkInference.relu, max_eq_right hp.le, hp]

/-- The minimum is attained in the interior. Checking only corners misses it. -/
theorem exact_range :
    (∀ x ∈ Set.Icc (1 : ℝ) 2, coefficient x ∈ Set.Icc (-(9/4 : ℝ)) (-2)) ∧
    coefficient (3/2) = -(9/4 : ℝ) ∧ coefficient 1 = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hl, hu⟩
    rw [formula x hl]
    constructor
    · nlinarith [sq_nonneg (x - 3/2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · rw [formula _ (by norm_num)]
    norm_num
  · rw [formula _ le_rfl]
    norm_num

def add (a b : Bounds ℚ) : Option (Bounds ℚ) := some ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Bounds ℚ) : Option (Bounds ℚ) := some ⟨a.lo - b.hi, a.hi - b.lo⟩

def mul (a b : Bounds ℚ) : Option (Bounds ℚ) :=
  let ll := a.lo * b.lo
  let lu := a.lo * b.hi
  let ul := a.hi * b.lo
  let uu := a.hi * b.hi
  some ⟨min (min ll lu) (min ul uu), max (max ll lu) (max ul uu)⟩

def read (X : Bounds ℚ) (bias : ℚ) : Option (ℚ × ℚ) := do
  let g ← run (m := Id) (n := 1) (h := 1) (k := 1) add mul sub max
    (fun a b => decide (a < b)) 0 (fun _ _ _ => none)
    (fun _ _ => 1) (fun _ => 0) (fun _ _ => 1) (fun _ => bias)
    (fun _ => 1) 0 (fun _ => X) 3
  let r := (g.1 0).dw 0
  return (r.lo, r.hi)

/-- Exact rational interval operations already incur a factor of twelve. -/
theorem wide :
    read ⟨1, 2⟩ 0 = some (-4, -1) ∧
    (-1 - (-4) : ℝ) = 12 * (-2 - (-(9/4))) := by
  constructor
  · decide +kernel
  · norm_num

theorem singleton_and_kinks :
    read ⟨3/2, 3/2⟩ 0 = some (-9/4, -9/4) ∧
    read ⟨0, 1⟩ 0 = none ∧ read ⟨1, 2⟩ (-1) = none := by decide +kernel

/-- Two identical active second-layer neurons have opposite output weights. -/
noncomputable def cancelNet : Params 1 1 2 :=
  ((fun _ _ => 1, fun _ => 0), fun _ _ => 1, fun _ => 0,
    fun l => if l = 0 then 1 else -1, 1)

theorem cancel_exact (x : ℝ) (hx : 1 ≤ x) :
    HasFDerivAt (loss (fun _ => x) 0)
      (pairing (gradient cancelNet (fun _ => x) 0)) cancelNet ∧
    (gradient cancelNet (fun _ => x) 0).1.2 0 = 0 := by
  have hp : 0 < x := by linarith
  constructor
  · apply hasFDerivAt_loss <;> intro j <;>
      simp [firstPreactivation, secondPreactivation, firstActivation,
        ReluBackprop.preactivation, cancelNet, LinearModelInference.predict,
        IntervalDotProduct.dot, ReluNetworkInference.relu, max_eq_right hp.le, hp.ne']
  · simp [gradient, firstDelta_eq, secondPreactivation, ReluBackprop.preactivation,
      cancelNet, Fin.sum_univ_two]

def cancelInterval : Option (ℚ × ℚ) := do
  let g ← run (m := Id) (n := 1) (h := 1) (k := 2) add mul sub max
    (fun a b => decide (a < b)) 0 (fun _ _ _ => none)
    (fun _ _ => 1) (fun _ => 0) (fun _ _ => 1) (fun _ => 0)
    (fun l => if l = 0 then 1 else -1) 1 (fun _ => ⟨1, 2⟩) 0
  return ((g.1 0).db.lo, (g.1 0).db.hi)

/-- Positive enclosure width for a constant zero coefficient rules out
any finite multiplicative bound in terms of the exact range width alone. -/
theorem cancel_wide : cancelInterval = some (-2, 2) := by decide +kernel

theorem skip_transpose :
    (backward (m := Id) (n := 1) (k := 1) (fun _ _ => none) (fun _ _ => none) (0 : ℚ)
      (fun _ => point 1) false (fun _ => point 1) (fun _ => 1)).isSome = true := rfl

end GeneralizedIntervalArithmetic.DirectedTwoHiddenChecks
#audit_namespace GeneralizedIntervalArithmetic.DirectedTwoHiddenChecks
