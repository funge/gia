import SigmoidBatch
import SigmoidXor

namespace GeneralizedIntervalArithmetic.SigmoidXorBatch
open SigmoidBackprop SigmoidBatch
open SigmoidXor (parameters pointInput target)

/-- Each Boolean pair occurs once. The label is fixed even when the
corresponding training input is perturbed. -/
def bits : Fin 4 → Bool × Bool :=
  ![(false,false),(false,true),(true,false),(true,true)]

def inputs (i : Fin 4) := pointInput (bits i).1 (bits i).2
def targets (i : Fin 4) := target (bits i).1 (bits i).2

noncomputable def X (i : Fin 4) : Fin 2 → ℝ :=
  ![if (bits i).1 then 1 else 0,if (bits i).2 then 1 else 0]

noncomputable def Y (i : Fin 4) : ℝ := targets i
noncomputable def θ := SigmoidGradient.real parameters

private theorem inBox (i : Fin 4) : IntervalDotProduct.InBox (inputs i) (X i) := by
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [bits,inputs,pointInput,X,QInterval.Contains,QInterval.point]

def entries : List (Entry 2 1) :=
  [.objective,.direct 0,.direct 1,.weight 0 0,.weight 0 1,.bias 0,.readout 0,.offset]

def report (r : Reduction 4) := run 19 88 r parameters inputs targets

theorem certified (r : Reduction 4) :
    HasFDerivAt (objective r X Y) (pairing (grad r X Y θ)) θ ∧
    ∀ q, (report r q).Contains (select (objective r X Y θ) (grad r X Y θ) q) :=
  ⟨hasFDerivAt_objective _ _ _ _,run_sound 19 88 r parameters inBox targets⟩

private def proposals (r : Reduction 4) : List (ℕ × ℕ) :=
  let t := table 19 88 r parameters inputs targets true
  entries.map fun q =>
    match t.get q with
    | some B => (B.lo,B.hi)
    | none => (2^64,2^64)

/-- Candidate words for the total or mean. Verification below uses
the rational batch bounds and the two inward binary64 neighbors. -/
def certificate (r : Reduction 4) (q : Entry 2 1) : HardwareAddition.Bounds Binary64.Word :=
  let row := match r with
    | .sum => eval% (proposals .sum)
    | .mean => eval% (proposals .mean)
  let w := row.getD (entries.idxOf q) (2^64,2^64)
  ⟨w.1,w.2⟩

set_option maxHeartbeats 1800000 in
private theorem verified (r : Reduction 4) (q : Entry 2 1) :
    SigmoidBinary64.verify (report r q) (certificate r q) = true := by
  suffices both : SigmoidBinary64.verify (report .sum q) (certificate .sum q) = true ∧
      SigmoidBinary64.verify (report .mean q) (certificate .mean q) = true by
    cases r
    · exact both.1
    · exact both.2
  cases q with
  | objective | offset => decide +kernel
  | direct i => fin_cases i <;> decide +kernel
  | weight j i => fin_cases j; fin_cases i <;> decide +kernel
  | bias j | readout j => fin_cases j; decide +kernel

/-- Both objectives and all fourteen coefficients have optimal endpoints. -/
theorem tightest (r : Reduction 4) (q : Entry 2 1) :
    GradientOptimal.Tightest (certificate r q)
      {select (objective r X Y θ) (grad r X Y θ) q} :=
  SigmoidBinary64.verify_sound ((certified r).2 q) (verified r q)

set_option maxHeartbeats 900000 in
private theorem checked_norm (r : Reduction 4) :
    let b := squaredBounds (report r)
    (12287572 / 10^9 * factor r)^2 < b.lo ∧ b.hi < (12287573 / 10^9 * factor r)^2 := by
  cases r
  · decide +kernel
  · rename_i inst
    have h : inst = (⟨by decide⟩ : NeZero 4) := Subsingleton.elim _ _
    subst inst
    decide +kernel

private theorem positive (r : Reduction 4) : 0 < (factor r : ℝ) := by
  cases r <;> norm_num [factor]

/-- The Euclidean length of the seven-component gradient. -/
theorem gradient_length (r : Reduction 4) :
    let g := grad r X Y θ
    0.012287572 * (factor r : ℝ) < Real.sqrt (pairing g g) ∧
      Real.sqrt (pairing g g) < 0.012287573 * (factor r : ℝ) := by
  intro g
  have h := squared_sound (certified r).2
  have l := (Rat.cast_lt (K := ℝ) |>.mpr (checked_norm r).1).trans_le h.1
  have u := h.2.trans_lt (Rat.cast_lt (K := ℝ) |>.mpr (checked_norm r).2)
  push_cast at l u
  have hp := positive r
  have hn : 0 < pairing g g := lt_of_le_of_lt (sq_nonneg _) l
  constructor
  · apply (Real.lt_sqrt (by positivity)).mpr
    convert l using 1; norm_num
  · apply (Real.sqrt_lt hn.le (by positivity)).mpr
    convert u using 1; norm_num

/-- At the published parameters the negative batch gradient is a
strict descent direction. This makes no choice of finite step size. -/
theorem descent (r : Reduction 4) :
    fderiv ℝ (objective r X Y) θ (-(grad r X Y θ)) < 0 := by
  rw [(certified r).1.fderiv,map_neg,neg_lt_zero]
  have h := (gradient_length r).1
  have hp := positive r
  exact Real.sqrt_pos.mp (lt_trans (by positivity) h)

theorem nonstationary (r : Reduction 4) : fderiv ℝ (objective r X Y) θ ≠ 0 := by
  intro h
  have hd := descent r
  rw [h] at hd
  exact lt_irrefl (0 : ℝ) hd

end GeneralizedIntervalArithmetic.SigmoidXorBatch
