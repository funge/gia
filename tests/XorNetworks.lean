import ReluTwoHidden
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorNetworks

/-- Rumelhart, Hinton and Williams, PDP vol. 1 (1986), ch. 8, Fig. 2.
The inputs also feed the output directly. Apply the final strict
threshold 1/2 in `Robust`. The real input boxes are our extension. -/
noncomputable def thresholdScore (x : Fin 2 → ℝ) : ℝ :=
  let s := x 0 + x 1
  s - 2 * (if 3/2 < s then 1 else 0)

-- A modern ReLU realization of XOR. Its two cuts depend only on
-- the sum of the inputs. The second layer stays strictly active.
noncomputable def xorNet : ReluTwoHidden.Params 2 2 2 :=
  ((fun _ _ => 1,![-1/2,-3/2]),(![![1,1],![0,1]],fun _ => 1,![2,-8],6))

theorem xor_predict (x : Fin 2 → ℝ) :
    ReluTwoHidden.predict xorNet x =
      2 * max 0 (x 0 + x 1 - 1/2) - 6 * max 0 (x 0 + x 1 - 3/2) := by
  norm_num [ReluTwoHidden.predict,xorNet,ReluBackprop.predict,ReluBackprop.preactivation,
    ReluTwoHidden.firstActivation,ReluTwoHidden.firstPreactivation,LinearModelInference.predict,
    IntervalDotProduct.dot,Fin.sum_univ_two,ReluNetworkInference.relu,sub_eq_add_neg,neg_div]
  rw [max_eq_right (by positivity : 0 ≤ max (0:ℝ) (x 0 + x 1 + -(1/2)) +
    max 0 (x 0 + x 1 + -(3/2)) + 1),max_eq_right (by positivity :
      0 ≤ max (0:ℝ) (x 0 + x 1 + -(3/2)) + 1)]
  ring

/-- All four closed boxes of radius 1/32 have classification margin
at least 1/4 at threshold 1/2. No assumption on rounding is needed. -/
theorem xor_margin (u v : Bool) (x : Fin 2 → ℝ)
    (hx : |x 0 - (if u then 1 else 0)| ≤ 1/32)
    (hy : |x 1 - (if v then 1 else 0)| ≤ 1/32) :
    if u == v then ReluTwoHidden.predict xorNet x ≤ 1/4
    else 3/4 ≤ ReluTwoHidden.predict xorNet x := by
  rw [xor_predict]
  cases u <;> cases v <;> norm_num [abs_le] at hx hy ⊢
  · rw [max_eq_left (by linarith : x 0 + x 1 - 1/2 ≤ 0),
        max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    norm_num
  all_goals rw [max_eq_right (by linarith : 0 ≤ x 0 + x 1 - 1/2)]
  · rw [max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    linarith
  rw [max_eq_right (by linarith : 0 ≤ x 0 + x 1 - 3/2)]
  linarith

/-- Correct on every closed input box of radius r around a Boolean
input. A score equal to the threshold classifies as false. -/
def Robust (score : (Fin 2 → ℝ) → ℝ) (r : ℝ) : Prop :=
  ∀ (u v : Bool) (x : Fin 2 → ℝ),
    |x 0 - (if u then 1 else 0)| ≤ r →
    |x 1 - (if v then 1 else 0)| ≤ r →
    (1/2 < score x ↔ u ≠ v)

theorem threshold_radius (r : ℝ) : Robust thresholdScore r ↔ r < 1/4 := by
  constructor
  · intro h
    by_contra! hr
    have bad := (h false true ![-1/4,3/4] (by norm_num [abs_le]; constructor <;> linarith)
      (by norm_num [abs_le]; constructor <;> linarith)).mpr (by decide)
    norm_num [thresholdScore] at bad
  intro hr u v x hx hy
  cases u <;> cases v <;> norm_num [thresholdScore,abs_le] at hx hy ⊢ <;>
    split <;> linarith

theorem relu_radius (r : ℝ) : Robust (ReluTwoHidden.predict xorNet) r ↔ r ≤ 1/16 := by
  constructor
  · intro h
    by_contra! hr
    let d := min r (1/8)
    have hd : 1/16 < d := lt_min hr (by norm_num)
    have small : d ≤ 1/8 := min_le_right _ _
    have le : d ≤ r := min_le_left _ _
    have hbox : |1 - d - 1| ≤ r := by rw [abs_le]; constructor <;> linarith
    have bad := (h true true (fun _ => 1-d) hbox hbox).not.mpr (by simp)
    rw [xor_predict] at bad
    rw [max_eq_right (by linarith : 0 ≤ 1-d + (1-d) - 1/2),
        max_eq_right (by linarith : 0 ≤ 1-d + (1-d) - 3/2)] at bad
    linarith
  intro hr u v x hx hy
  rw [xor_predict]
  cases u <;> cases v <;> norm_num [abs_le] at hx hy ⊢
  · rw [max_eq_left (by linarith : x 0 + x 1 - 1/2 ≤ 0),
        max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    norm_num
  all_goals rw [max_eq_right (by linarith : 0 ≤ x 0 + x 1 - 1/2)]
  · rw [max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : x 0 + x 1 - 3/2 ≤ 0)]
    linarith
  rw [max_eq_right (by linarith : 0 ≤ x 0 + x 1 - 3/2)]
  linarith

/-- A strict input attaining the paired extrema tested by the
binary64 driver on the unit square with target 1. -/
theorem xor_interior :
    let x := fun _ : Fin 2 => (13/16 : ℝ)
    let g := ReluTwoHidden.gradient xorNet x 1
    HasFDerivAt (ReluTwoHidden.loss x 1) (ReluTwoHidden.pairing g) xorNet ∧
      g.2.1 0 1 = 1/8 ∧ g.2.1 1 1 = -1/2 := by
  intro x g
  constructor
  · apply ReluTwoHidden.hasFDerivAt_loss
    all_goals
      intro j
      fin_cases j <;> norm_num [x,xorNet,ReluTwoHidden.secondPreactivation,
        ReluTwoHidden.firstActivation,ReluTwoHidden.firstPreactivation,ReluBackprop.preactivation,
        LinearModelInference.predict,IntervalDotProduct.dot,Fin.sum_univ_two,
        ReluNetworkInference.relu,max_def]
  norm_num [g,x,xorNet,ReluTwoHidden.gradient,ReluBackprop.gradient,ReluBackprop.mask,
    ReluBackprop.predict,ReluTwoHidden.firstActivation,ReluTwoHidden.firstPreactivation,
    ReluBackprop.preactivation,LinearModelInference.predict,IntervalDotProduct.dot,
    Fin.sum_univ_two,ReluNetworkInference.relu,max_def]

end GeneralizedIntervalArithmetic.XorNetworks

#audit_namespace GeneralizedIntervalArithmetic.XorNetworks
