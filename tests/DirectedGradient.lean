import GradientComplete
import GradientRational
import GradientOptimal
import GradientWitness
import GradientLowRank
import GradientQuadratic
import GradientJoint
import GradientAffine
import GradientInterior
import GradientBox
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

noncomputable def certified (e : Engine ℚ Id) (target tol : ℚ) (depth : ℕ) :
    Option (ℚ × ℚ × Bool) := Id.run do
  let some r := CertifiedGradient.run e tol ⟨⟨1,1⟩,⟨2,2⟩⟩
    ⟨⟨1-target,1-target⟩,⟨2-target,2-target⟩⟩ depth | return none
  return some (r.box.lo,r.box.hi,r.certified)

/-- Depth one samples the minimizer for target 3. For target 13/4
the lower endpoint gap test at this depth has threshold 1/8. -/
theorem certificate_thresholds :
    certified engine 3 0 0 = some (-4,-1,false) ∧
    certified engine 3 0 1 = some (-9/4,-2,true) ∧
    certified engine (13/4) (1/8) 1 = some (-11/4,-9/4,true) ∧
    certified engine (13/4) (1/8) 6 = some (-11/4,-9/4,true) ∧
    certified engine (13/4) (1/16) 1 = some (-11/4,-9/4,false) ∧
    certified engine (13/4) (1/16) 2 = some (-43/16,-9/4,true) ∧
    certified engine 3 (-1) 4 = none := by decide +kernel

/-- The minimum is witnessed in the right subtree. Pooling evidence
certifies the global hull even though the left branch alone cannot. -/
theorem sibling_witness :
    certified engine (13/4) 0 2 = some (-43/16,-9/4,false) ∧
    certified engine (13/4) 0 3 = some (-169/64,-9/4,true) := by decide +kernel

noncomputable def noDiff : Engine ℚ Id := { engine with sub := fun _ _ => none }

/-- Inconclusive subtraction, missing products and singleton zero factors
are three distinct outcomes. -/
theorem certificate_failures :
    certified noDiff 3 100 0 = some (-4,-1,false) ∧
    certified noProducts 3 0 2 = none ∧
    (CertifiedGradient.run noProducts 0 (constant 0) (constant 1) 4).map
      CertifiedGradient.Result.certified = some true := by decide +kernel

/-- Outward samples covering the whole box need not witness either
extremum exactly. Both endpoint checks must pass. -/
theorem inward_samples :
    Id.run (CertifiedGradient.check engine 0 ⟨0,1⟩ ⟨1,0⟩) = false ∧
    Id.run (CertifiedGradient.check engine 0 ⟨0,1⟩ ⟨0,0⟩) = false ∧
    Id.run (CertifiedGradient.check engine 0 ⟨0,1⟩ ⟨1,1⟩) = false ∧
    Id.run (CertifiedGradient.check engine 0 ⟨0,1⟩ ⟨0,1⟩) = true := by decide +kernel

/-- The diagonal hides all variation of x-y. On the square [1,2]²
the two mixed corners give opposite residuals. -/
noncomputable def square (bias : ℚ) (depth : ℕ) (q : GradientLine.Coord 2 1 1) :
    Option (ℚ × ℚ × Bool) := Id.run do
  let eval := GradientBox.evaluate (n := 2) (h := 1) (k := 1) engine
    (fun _ i => if i = 0 then 1 else -1) (fun _ => bias)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 1) 0 2
  let plan := fun (X : GradientBox.Box ℚ 2) _ =>
    some (if (X 0).hi - (X 0).lo < (X 1).hi - (X 1).lo then (1 : Fin 2) else 0)
  let some G := GradientBox.walk engine eval plan depth (fun _ => ⟨1,2⟩) | return none
  return some ((G q).box.lo,(G q).box.hi,GradientBox.certified engine 0 (G q))

set_option maxHeartbeats 2000000 in
theorem independent_coordinates :
    square 2 0 .bias = some (-1,1,true) ∧
    square 2 2 .bias = some (-1,1,true) ∧
    square 2 0 (.weight₁ 0 0) = some (-2,2,false) ∧
    square 2 1 (.weight₁ 0 0) = some (-3/2,2,false) ∧
    square (1/2) 1 .bias = none := by decide +kernel

/-- Duplicated activations cancel exactly. Only the four quarter
boxes have sufficiently narrow independent activation bounds. -/
noncomputable def recoverBox (depth : ℕ) : Bool :=
  let eval := GradientBox.evaluate (n := 2) (h := 2) (k := 1) engine
    (fun _ _ => 1) (fun _ => 0) (fun _ j => if j = 0 then 1 else -1)
    (fun _ => 3/2) (fun _ => 1) 0 0
  let plan := fun (X : GradientBox.Box ℚ 2) _ =>
    some (if (X 0).hi - (X 0).lo < (X 1).hi - (X 1).lo then (1 : Fin 2) else 0)
  (GradientBox.walk engine eval plan depth (fun _ => ⟨1,2⟩)).isSome

set_option maxHeartbeats 2000000 in
theorem recover_after_both_splits :
    recoverBox 0 = false ∧ recoverBox 1 = false ∧ recoverBox 2 = true := by decide +kernel

/-- On the four-cube the standard directions miss both residual extrema.
Keeping those samples and adding the signed pair certifies dc at depth zero. -/
noncomputable def four (useHints : Bool) : Option (ℚ × ℚ × Bool) := Id.run do
  let sign := fun i : Fin 4 => i.val == 0 || i.val == 3
  let hint := GradientBox.influences (h := 1) (k := 1) 1 (fun _ => -1)
    (fun _ i => if sign i then 1 else -1) (fun _ => 5)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
  let eval := GradientBox.evaluate (h := 1) (k := 1) engine
    (fun _ i => if sign i then 1 else -1) (fun _ => 5)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 1) 0 5
  let sides := if useHints then GradientBox.guided (fun i => decide (0 < hint[i].slope))
    else GradientBox.standard 4
  let some G ← GradientBox.assess engine eval (fun _ => ⟨-1,1⟩) sides | return none
  return some ((G .bias).box.lo,(G .bias).box.hi,GradientBox.certified engine 0 (G .bias))

set_option maxHeartbeats 3000000 in
theorem signed_corners :
    four false = some (-4,4,false) ∧ four true = some (-4,4,true) ∧
    (GradientBox.guided (n := 4) (fun i => i.val % 2 == 0)).length = 4 := by decide +kernel

/-- Two active paths cancel. A third, inactive path has a large weight.
The narrow second coordinate still takes priority over a wide unused input. -/
def cancelling : Vector GradientBox.Influence 2 :=
  GradientBox.influences (h := 3) (k := 1) 1 (fun _ => 0)
    (fun j i => if j = 2 then 100 else if i = 0 then 0 else 1)
    (fun j => if j = 2 then -10000 else 1)
    (fun _ j => if j = 1 then -1 else 1) (fun _ => 1) (fun _ => 1)

theorem split_after_cancellation :
    cancelling[0] = ⟨0,0⟩ ∧ cancelling[1] = ⟨0,2⟩ ∧
    Id.run (GradientBox.choose engine Rat.num cancelling
      (fun i => if i = 0 then ⟨0,64⟩ else ⟨0,1⟩)) = some 1 := by decide +kernel

open GradientInterior

/-- The stationary point of x(x−3) closes the lower gap at 7/4.
A failed pass, a rejected word or an exterior input gives no evidence. -/
noncomputable def trialResult (v : ℚ) (valid fail : Bool) : Option (ℚ × ℚ × Bool) := Id.run do
  let eval := GradientBox.evaluate (n := 1) (h := 1) (k := 1) engine
    (fun _ _ => 1) (fun _ => 0) (fun _ _ => 1) (fun _ => 0) (fun _ => 1) 0 3
  let run := fun (X : GradientBox.Box ℚ 1) =>
    if fail && (X 0).lo == v && (X 0).hi == v then none else eval X
  let some G := GradientBox.visit engine (fun _ => valid)
      (fun _ _ => [.edge (fun _ => false) 0 v]) (GradientBox.standard 1) run (fun _ => ⟨1,2⟩)
    | return none
  let cell := G (.weight₁ 0 0)
  return some (cell.box.lo,cell.box.hi,GradientBox.certified engine (7/4) cell)

set_option maxHeartbeats 2000000 in
theorem interior_evidence :
    trialResult (3/2) true false = some (-4,-1,true) ∧
    trialResult (3/2) false false = some (-4,-1,false) ∧
    trialResult (3/2) true true = some (-4,-1,false) ∧
    trialResult 1 true false = some (-4,-1,false) ∧
    trialResult 3 true false = some (-4,-1,false) := by decide +kernel

theorem vertex_controls :
    vertex ⟨-2,1⟩ ⟨1,1⟩ true (-2) = some (1,2) ∧
    vertex ⟨-2,1⟩ ⟨1,1⟩ true (-3) = none ∧
    vertex ⟨2,-1⟩ ⟨1,1⟩ false 2 = some (1,2) ∧
    vertex ⟨-1,1⟩ ⟨1,1⟩ true 0 = none ∧
    vertex ⟨2,0⟩ ⟨1,1⟩ false 1 = none := by decide +kernel

-- Executable raw-word checks. The proof of containment makes no
-- assumption that a proposed point is correctly rounded.
set_option exponentiation.threshold 2200 in
#guard
    nearestWord 1 2 = some 0 ∧
    nearestWord (-1) 2 = some 0x8000000000000000 ∧
    nearestWord 3 2 = some 2 ∧
    nearestWord (2^53-1) 2 = some 0x0010000000000000 ∧
    nearestWord ((2^54-1)*2^1021) 1 = some 0x4000000000000000 ∧
    nearestWord (4*2^1074) 3 = some 0x3ff5555555555555 ∧
    nearestWord (5*2^1074) 3 = some 0x3ffaaaaaaaaaaaab ∧
    nearestWord (2^2098) 1 = none ∧ nearestWord 0 0 = none

noncomputable def shared (y : ℚ) (target : ℚ) (axis : Option (Fin 2)) :
    Option (ℚ × ℚ) := Id.run do
  let some g := GradientAffine.evaluate (n := 2) (h := 1) (k := 1) engine (fun _ => axis)
    (fun _ i => if i = 0 then 1 else y) (fun _ => 2) (fun _ _ => 1) (fun _ => 0)
    (fun _ => 1) 0 target (fun _ => ⟨1,2⟩) | return none
  let r := g (.weight₁ 0 0)
  return some (r.lo,r.hi)

-- x(x-3) and x(x-y-1/2) with x,y independently in [1,2].
set_option maxHeartbeats 2000000 in
theorem opposite_faces :
    shared 0 5 none = some (-4,-1) ∧ shared 0 5 (some 0) = some (-9/4,-2) ∧
    shared (-1) (5/2) none = some (-3,1) ∧ shared (-1) (5/2) (some 0) = some (-2,1) ∧
    shared (-1) (5/2) (some 1) = some (-3,1) ∧ shared (-2) 0 (some 0) = none := by
  decide +kernel

noncomputable def joint (y bias target : ℚ) (q : GradientLine.Coord 2 1 1) :
    Option (ℚ × ℚ) := Id.run do
  let some g := GradientJoint.evaluate engine (fun _ => some 0)
    (fun _ i => if i = 0 then 1 else y) (fun _ => bias) (fun _ _ => 1) (fun _ => 0)
    (fun _ => 1) 0 target (fun _ => ⟨1,2⟩) | return none
  return some ((g q).lo,(g q).hi)

-- In (x+y)(x+y-6) both input coefficients cancel in the difference.
-- In x(x-y-1/2) the minimizing input is (5/4,2), away from a corner.
set_option maxHeartbeats 3000000 in
theorem joint_products :
    joint 1 0 6 (.output 0) = some (-9,-8) ∧
    joint 1 0 6 (.weight₂ 0 0) = some (-9,-8) ∧
    joint (-1) 2 (5/2) (.weight₁ 0 0) = some (-25/16,1) ∧
    joint (-1) 1 0 .bias = none := by
  decide +kernel

noncomputable def quotient (a b : Bounds ℚ) : Option (Bounds ℚ) :=
  if b.hi < 0 ∨ 0 < b.lo then engine.mul a ⟨1/b.hi,1/b.lo⟩ else none

noncomputable def quadratic (w y bias target : ℚ) : Option (ℚ × ℚ) := Id.run do
  let some g := GradientQuadratic.evaluate (n := 2) (h := 1) (k := 1) engine quotient
    (fun _ => some 0) (fun _ i => if i = 0 then w else y) (fun _ => bias)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 1) 0 target (fun _ => ⟨1,2⟩) | return none
  let r := g (.weight₁ 0 0)
  return some (r.lo,r.hi)

-- Convex and concave vertices at 4/3, then a monotone y selecting
-- different faces for the minimum and maximum on [1,2]².
set_option maxHeartbeats 4000000 in
theorem quadratic_extrema :
    quadratic 3 0 0 8 = some (-16/3,-4) ∧
    quadratic (-3) 0 8 0 = some (4,16/3) ∧
    quadratic 3 (-1) 0 7 = some (-27/4,-4) ∧
    quadratic 1 (-1) 1 0 = none := by
  decide +kernel

-- A flat product needs no division. Uncertain curvature and an
-- unavailable quotient must not be mistaken for this flat case.
noncomputable def testSlice (u : Bounds ℚ) : Option (ℚ × ℚ) := Id.run do
  let some r := GradientQuadratic.parabola engine (fun _ _ => none)
    ⟨2,2⟩ ⟨1,1⟩ u ⟨1,1⟩ ⟨1,2⟩ | return none
  return some (r.lo,r.hi)

theorem curvature_guard :
    testSlice ⟨0,0⟩ = some (4,6) ∧ testSlice ⟨0,1⟩ = none ∧ testSlice ⟨1,1⟩ = none := by
  decide +kernel

-- Output weight 0 has gradient (x+y)(wx+zy−target). The first
-- example has its minimum at (7/6,2). In the second the generators tie.
noncomputable def planar (w z target : ℚ) : Option (ℚ × ℚ) := Id.run do
  let some g := GradientLowRank.evaluate (n := 2) (h := 2) (k := 2) engine quotient
    (fun _ => some 0) (fun j i => if j = 0 then 1 else if i = 0 then w else z)
    (fun _ => 0) (fun j i => if j = i then 1 else 0) (fun _ => 0)
    (fun j => if j = 0 then 0 else 1) 0 target (fun _ => ⟨1,2⟩) | return none
  let r := g (.output 0)
  return some (r.lo,r.hi)

set_option maxHeartbeats 6000000 in
theorem planar_extrema :
    planar 3 2 17 = some (-361/12,-24) ∧
    planar 3 3 18 = some (-27,-24) ∧
    planar 1 (-1) 0 = none := by decide +kernel

-- A second, unresolved denominator invalidates the entire sweep.
-- An exactly zero slope is safely omitted from the candidate list.
noncomputable def guardedSweep (v : Bounds ℚ) : Option (ℚ × ℚ) := Id.run do
  let A : GradientJoint.Form ℚ 2 := ⟨fun _ => ⟨1,1⟩,⟨0,0⟩⟩
  let B : GradientJoint.Form ℚ 2 := ⟨fun i => if i = 0 then ⟨1,1⟩ else v,⟨0,0⟩⟩
  let some p := GradientLowRank.enclose engine quotient (fun _ => ⟨-1,1⟩) A B | return none
  return some (p.lo,p.hi)

theorem rank_guard :
    guardedSweep ⟨0,1⟩ = none ∧ guardedSweep ⟨0,0⟩ = some (-1/4,2) := by
  decide +kernel

-- Both support endpoints can move on several axes at once. Inspect
-- the selected coordinates before binary64 rounding.
def found {n : Nat} (a b : GradientWitness.Factor n) (lower : Bool) (target : Int)
    (expected : Vector ℚ n) (value : ℚ) : Bool := Id.run do
  let some p := GradientWitness.best a b lower target | return false
  let t := (p.num : ℚ) / p.den
  return decide (0 < p.den ∧ 0 < p.valueDen ∧ (p.valueNum : ℚ) / p.valueDen = value) &&
    (List.finRange n).all fun i =>
      let l : ℚ := if p.path.left[i] then 1 else 0
      let r : ℚ := if p.path.right[i] then 1 else 0
      expected[i] == l+t*(r-l)

-- Normalized coordinates. The first case is (x+y)(3x+2y−17)
-- on [1,2]². Negating B reverses the extremum and the pivot signs.
#guard found ⟨-12,#v[3,2]⟩ ⟨2,#v[1,1]⟩ true (-30) #v[1/6,1] (-361/12)
#guard found ⟨-12,#v[3,2]⟩ ⟨-2,#v[-1,-1]⟩ false 30 #v[1/6,1] (361/12)
#guard found ⟨-18,#v[3,3,3]⟩ ⟨3,#v[1,1,1]⟩ true (-60) #v[1/2,1/2,1/2] (-243/4)
#guard found ⟨1,#v[2,-1]⟩ ⟨-2,#v[0,0]⟩ true (-6) #v[1,0] (-6)
#guard (GradientWitness.best ⟨-12,#v[3,2]⟩ ⟨2,#v[1,1]⟩ true (-31)).isNone

noncomputable def checked (x y : ℚ) (valid : Bool) : Bool :=
  GradientBox.accepted engine (fun v => valid || v != y) (fun _ : Fin 2 => ⟨1,2⟩)
    (.sample fun i => if i = 0 then x else y)

theorem sample_guard :
    checked 1 2 true = true ∧ checked (3/2) (3/2) true = true ∧
    checked 0 2 true = false ∧ checked 1 3 true = false ∧ checked 1 2 false = false := by
  decide +kernel

section Optimal
open GradientOptimal

-- The two signed zeros share a key. Around 1 the two spacings differ.
#guard neighbor true 0 == 1 && neighbor true (2^63) == 1
#guard neighbor false 0 == 2^63+1 && neighbor false (2^63) == 2^63+1
#guard neighbor true (2^63+1) == 2^63 && neighbor false 1 == 0
#guard neighbor true 0x000fffffffffffff == 0x0010000000000000
#guard neighbor false 0x3ff0000000000000 == 0x3fefffffffffffff
#guard neighbor true 0x3ff0000000000000 == 0x3ff0000000000001
#guard !(excludes true 0x7fefffffffffffff 0 1)
#guard !(excludes false 0xffefffffffffffff 0 1)

-- One half of the least subnormal forces both endpoints. A sample
-- exactly at the inward neighbor cannot rule out moving to it.
#guard check ⟨0,1⟩ [⟨fun _ => 1,2⟩] ()
#guard check ⟨2^63+1,0⟩ [⟨fun _ => -1,2⟩] ()
#guard !(check ⟨0,1⟩ [⟨fun _ => 1,1⟩] ())
#guard !(check ⟨0,2⟩ [⟨fun _ => 1,1⟩] ())
#guard check ⟨0,2⟩ [⟨fun _ => 0,1⟩, ⟨fun _ => 2,1⟩] ()
#guard !(check ⟨0,0⟩ ([] : List (Score Unit)) ())

#guard inside (fun _ : Fin 1 => ⟨scale,2*scale⟩) ⟨#v[4*scale],3⟩
#guard !(inside (fun _ : Fin 1 => ⟨scale,2*scale⟩) ⟨#v[7*scale],3⟩)
#guard !(inside (fun _ : Fin 1 => ⟨0,1⟩) ⟨#v[0],0⟩)
#guard !(inside (fun _ : Fin 0 => ⟨0,0⟩) ⟨#v[],-1⟩)
end Optimal

section Rational
open GradientRational
open GradientOptimal (scale)

-- On [1,2], x(3x-8) has minimum -16/3 at 4/3. The two endpoints alone
-- would miss it. Scale the product to the same S⁷ used by the network.
#guard (rounded id id (values 1 (-5*scale^7) 2 (-2*scale^7))).any fun B =>
  B.lo == 0xc015555555555556 && B.hi == 0xc010000000000000
#guard (rounded id id (values 1 (5*scale^7) 2 (2*scale^7))).any fun B =>
  B.lo == 0x4010000000000000 && B.hi == 0x4015555555555556
#guard (values 1 0 1 2).length == 2
#guard (values 1 1 2 2).length == 2

-- A bad word constructor cannot turn a guessed zero into an outer bound.
#guard (rounded id (fun _ => 0) [⟨1,2⟩]).isNone
#guard (rounded id (fun _ => 0x7ff0000000000000) [⟨0,1⟩]).isNone
#guard (rounded id id [⟨1,0⟩]).isNone
#guard (rounded id id []).isNone
#guard (rounded id id [⟨scale^6,2⟩]).any fun B => B.lo == 0 && B.hi == 1
#guard (rounded id id [⟨-(scale^6),2⟩]).any fun B => B.lo == 2^63+1 && B.hi == 2^63

-- Exact sign tests still reject a face touching zero.
#guard (activate (fun _ : Fin 1 => ⟨0,1⟩) (axis 0)).isNone
#guard (activate (fun _ : Fin 1 => ⟨-1,0⟩) (axis 0)).isNone
#guard (activate (fun _ : Fin 1 => ⟨-2,-1⟩) (axis 0)).any fun p => !p.1
-- Force the full-order search, even when the fast estimate succeeds.
def searched (lower : Bool) (num den : Int) : Binary64.Word :=
  let w := wordAt lower (decide (num < 0))
  w (lastTrue (fun i => outward lower num den (w i)) 64 firstKey lastKey)

#guard searched true 1 2 == 0 && searched false 1 2 == 1
#guard searched true (-1) 2 == 2^63+1 && searched false (-1) 2 == 2^63
#guard searched true (-16*scale) 3 == 0xc015555555555556
#guard searched false (-16*scale) 3 == 0xc015555555555555
#guard searched true (scale-1) 1 == 0x3fefffffffffffff
#guard searched false (scale+1) 1 == 0x3ff0000000000001
#guard wordAt true false firstKey == 0xffefffffffffffff
#guard wordAt false false firstKey == 0x7fefffffffffffff
#guard lastTrue (fun i => i == firstKey) 64 firstKey lastKey == firstKey
#guard lastTrue (fun _ => true) 64 firstKey lastKey == lastKey

-- The direct sweep itself handles empty dimensions and rejects a kink.
#guard (direct (M := Id) (n := 0) (h := 0) (k := 0)
  ⟨fun _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,scale⟩
  (fun _ => ⟨0,0⟩)).any fun r => r.length == 1 &&
    r.all fun b => b.lo == 0x3ff0000000000000 && b.hi == b.lo
#guard (direct (M := Id) (n := 1) (h := 1) (k := 0)
  ⟨fun _ _ => scale,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,0⟩
  (fun _ => ⟨-scale,scale⟩)).isNone
end Rational

end GeneralizedIntervalArithmetic.DirectedGradientChecks

#audit_namespace GeneralizedIntervalArithmetic.DirectedGradientChecks
