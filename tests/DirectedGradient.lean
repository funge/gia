import AdaptiveGradient
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedGradientChecks
open DirectedGradient HardwareAddition DirectedRefinement

/-- Exercise the same control flow with exact endpoint operations. -/
noncomputable def engine : Engine ℚ Id where
  add a b := some ⟨a.lo + b.lo, a.hi + b.hi⟩
  sub a b := some ⟨a.lo - b.hi, a.hi - b.lo⟩
  mul a b :=
    let p := a.lo * b.lo
    let q := a.lo * b.hi
    let r := a.hi * b.lo
    let s := a.hi * b.hi
    some ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
  mn := min
  mx := max
  half := ⟨1/2,1/2⟩
  bubble := ⟨0,1/4⟩
  zero := 0
  one := 1
  lt a b := decide (a < b)
  cert := fun _ _ _ => none

noncomputable def weight (x y bias : ℚ) (depth : ℕ) : Option (ℚ × ℚ) := Id.run do
  let some g := factors (n := 1) (h := 1) (k := 1) engine
    (fun _ _ => 1) (fun _ => 0) (fun _ _ => 1) (fun _ => bias)
    (fun _ => 1) 0 (fun _ => ⟨⟨x,x⟩,⟨y,y⟩⟩) (13/4) | return none
  let (a,b) := g (.weight₁ 0 0)
  let some r := enclose engine a b depth | return none
  return some (r.lo,r.hi)

theorem depths :
    weight 1 2 0 0 = some (-9/2,-5/4) ∧
    weight 1 2 0 1 = some (-11/4,-9/4) ∧
    weight 1 2 0 2 = some (-43/16,-9/4) ∧
    weight 2 1 0 3 = some (-169/64,-9/4) := by decide +kernel

theorem strict :
    weight (-1) 2 0 1 = none ∧ weight 0 2 0 1 = none ∧
    weight 1 2 (-3/2) 1 = none ∧ weight 1 2 (-2) 1 = none ∧
    weight 1 2 (-3) 1 = some (0,0) := by decide +kernel

/-- Losing only the right child must not let the left child replace the cover. -/
noncomputable def failing : Ops ℚ Id :=
  { engine.toOps with sub := fun a b =>
      if a.lo = 2 ∧ b.lo = 3/2 then none else engine.sub a b }

noncomputable def attempt (depth : ℕ) : Option (ℚ × ℚ) := Id.run do
  let some r := refine failing ⟨⟨1,1⟩,⟨2,2⟩⟩ ⟨⟨-3,-3⟩,⟨-2,-2⟩⟩ depth | return none
  return some (r.lo,r.hi)

theorem retain : attempt 1 = some (-17/4,-3) ∧ attempt 2 = attempt 1 := by decide +kernel

noncomputable def noProducts : Engine ℚ Id :=
  { engine with mul := fun _ _ => none }

theorem skip_zero :
    (enclose noProducts (constant 0) (constant 1) 3).isSome = true ∧
    (enclose noProducts (constant 1) (constant 0) 3).isSome = true ∧
    (enclose noProducts ⟨⟨0,1⟩,⟨0,0⟩⟩ (constant 1) 3).isSome = false := by decide +kernel

noncomputable def adaptive (e : Engine ℚ Id) (target : ℚ) (depth : ℕ) :
    Option (ℚ × ℚ) := Id.run do
  let some r := AdaptiveGradient.run e ⟨⟨1,1⟩,⟨2,2⟩⟩
    ⟨⟨1-target,1-target⟩,⟨2-target,2-target⟩⟩ depth | return none
  return some (r.lo,r.hi)

theorem adaptive_depths :
    adaptive engine (13/4) 0 = weight 1 2 0 0 ∧
    adaptive engine (13/4) 1 = weight 1 2 0 1 ∧
    adaptive engine (13/4) 2 = some (-43/16,-9/4) ∧
    adaptive engine (13/4) 3 = some (-169/64,-9/4) ∧
    adaptive engine 3 8 = some (-9/4,-2) := by decide +kernel

/-- A failed chord on the right must keep the parent bound for that half.
Another level can still make progress on the same half. -/
noncomputable def missingRight : Engine ℚ Id := { engine with sub := failing.sub }

theorem local_failure :
    adaptive missingRight 4 2 = some (-17/4,-3) ∧
    adaptive missingRight 4 3 = some (-257/64,-3) ∧
    adaptive noProducts 4 2 = none := by decide +kernel

/-- An over-wide sample range can stop a branch, but cannot replace its
certified enclosure. A missing midpoint also leaves the parent intact. -/
noncomputable def stopped (sample : Option (Bounds ℚ)) : ℚ × ℚ :=
  let r := AdaptiveGradient.walk noProducts 5 (constant 1) (constant 2) ⟨1,3⟩ sample
  (r.lo,r.hi)

theorem keep_parent :
    stopped (some ⟨-5,5⟩) = (1,3) ∧ stopped none = (1,3) := by decide +kernel

end GeneralizedIntervalArithmetic.DirectedGradientChecks

#audit_namespace GeneralizedIntervalArithmetic.DirectedGradientChecks
