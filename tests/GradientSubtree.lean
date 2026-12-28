import GradientSubtree
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientSubtreeChecks
open GradientSubtree GradientInterior GradientBox HardwareAddition
open GradientOptimal (scale)

def stats {h k : ℕ} (m : Model 1 h k) (right : Int) :=
  let b := search m (fun _ => ⟨-2*scale,right*scale⟩)
  (b.leaves,b.splits,b.skipped)

-- On the negative side the second preactivation -x-1/2 crosses.
-- Its inactive region already witnesses all gradients for x > 0.
-- Skip the first-layer cut at x = 1 before constructing either side.
#guard
  let firstSplit : Model 1 3 1 :=
    ⟨fun j _ => if j == 1 then -scale else scale,
     fun j => if j == 0 then -scale else 0,
     fun _ j => if j == 0 then 0 else if j == 1 then scale else -scale,
     fun _ => -(scale/2),
     fun _ => scale,
     scale⟩
  stats firstSplit 2 == (2,2,1)

-- Only the output weight derivative max(0, |x|-1) varies.
-- Equality prunes a second-layer crossing. Increasing the right
-- endpoint makes just this coordinate escape and forces a split.
#guard
  let secondSplit : Model 1 2 1 :=
    ⟨fun j _ => if j == 0 then -scale else scale,
     fun _ => 0,
     fun _ _ => scale,
     fun _ => -scale,
     fun _ => 0,
     scale⟩
  stats secondSplit 2 == (2,2,1) &&
  stats secondSplit 3 == (4,3,0) &&
  (evaluate secondSplit (fun _ => ⟨-2*scale,3*scale⟩)).any fun bs =>
    bs[7]?.any fun v => v.lo == 0 && v.hi == 0x4000000000000000

-- The first-layer split at 1 passes only the output weight to the
-- second layer. Of 36 possible jobs, 12 reach the leaves and 11 run.
#guard
  let m : Model 1 2 1 :=
    ⟨fun _ _ => scale,fun j => if j == 0 then -scale else 0,
     fun _ j => if j == 0 then 0 else scale,fun _ => -(scale/2),fun _ => 0,scale⟩
  let b := search m (fun _ => ⟨-2*scale,2*scale⟩) .selective
  (b.leaves,b.skipped,b.requested,b.solved) == (4,0,12,11)

-- Visit thresholds 0, 1/2, 3/4, 1/4 in that order. The split at 1/4
-- retires the 3/4 output inside (0,1/2). Its sibling still needs
-- that coordinate and must find its maximum of 1/4.
#guard
  let m : Model 1 1 4 :=
    ⟨fun _ _ => scale,fun _ => 2*scale,fun _ _ => scale,
     fun l => -2*scale - (if l == 0 then scale/4 else if l == 1 then 3*scale/4
       else if l == 2 then scale/2 else 0),fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let b := search m I .selective
  (b.leaves,b.skipped,b.requested,b.solved) == (5,0,27,25) &&
  (evaluate m I .selective).any fun bs =>
    bs[7]?.any fun v => v.lo == 0 && v.hi == 0x3fd0000000000000

-- No complete strict pattern on the left, even though layer one is
-- feasible. The right subtree must produce the first witnesses.
#guard
  let pinned : Model 1 2 1 :=
    ⟨fun _ _ => scale,
     fun j => if j == 0 then -scale else 0,
     fun _ j => if j == 0 then 0 else scale,
     fun _ => 0,
     fun _ => 0,
     scale⟩
  stats pinned 2 == (2,2,0) &&
  (evaluate pinned (fun _ => ⟨-2*scale,0⟩)).isNone &&
  (evaluate pinned (fun _ => ⟨-2*scale,0⟩) .selective).isNone

-- On [-1,1]², x+2 cancels with its identical copy even while the
-- sign of y is unknown. The residual max(0,y)+1/2 stays in [1/2,3/2].
#guard
  let m : Model 2 3 1 :=
    ⟨fun j i => if (j == 2) == (i == 1) then scale else 0,
     fun j => if j == 2 then 0 else 2*scale,
     fun _ j => if j == 1 then -scale else scale,
     fun _ => scale/2,fun _ => scale,0⟩
  let ps := GradientClip.points (n := 2) (fun _ => ⟨-scale,scale⟩) []
  let old := (envelope m ps).get .bias
  let new := (envelope m ps true).get .bias
  let unit := (scale : ℚ)^7
  old.lo == 0 && old.hi*2 == 7*unit &&
  new.lo*2 == unit && new.hi*2 == 3*unit

-- On the negative side |x|-1 crosses and both leaves are needed.
-- On the positive side the first second-layer preactivation is 1/2.
-- Combining its terms first makes the entire sibling redundant.
#guard
  let m : Model 1 3 2 :=
    ⟨fun j _ => if j == 1 then -scale else scale,fun _ => 0,
     fun l j => if l == 0 then (if j == 0 then scale else if j == 1 then 0 else -scale)
       else if j == 2 then 0 else scale,
     fun l => if l == 0 then scale/2 else -scale,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-2*scale,2*scale⟩
  let old := search m I .selective
  let new := search m I .affine
  (old.leaves,old.skipped,new.leaves,new.skipped) == (4,0,2,1)

-- The two active readout terms cancel for all x. The third neuron
-- crosses at 1, yet the first leaf already witnesses all extrema.
#guard
  let m : Model 1 1 3 :=
    ⟨fun _ _ => scale,fun _ => 0,fun _ _ => scale,
     fun l => if l == 2 then -scale else scale,
     fun l => if l == 0 then scale else if l == 1 then -scale else 0,0⟩
  let I : Box Int 1 := fun _ => ⟨-2*scale,2*scale⟩
  let b := search m I .affine
  (b.leaves,b.skipped,b.solved) == (1,1,12) &&
  (evaluate m I .affine).any fun bs => bs.all fun v => v.lo == 0 && v.hi == 0

-- With a variable residual, opposite paths into a first-layer
-- delta still cancel. Multiplying by the residual separately loses it.
#guard
  let m : Model 2 2 3 :=
    ⟨fun j i => if j == i then scale else 0,fun j => if j == 0 then 2*scale else 0,
     fun l j => if (l == 2) == (j == 1) then scale else 0,
     fun _ => scale,fun l => if l == 1 then -scale else scale,0⟩
  let ps := GradientClip.points (n := 2) (fun _ => ⟨-scale,scale⟩) []
  let old := (envelope m ps).get (.bias₁ 0)
  let new := (envelope m ps true).get (.bias₁ 0)
  decide (old.lo < 0 ∧ 0 < old.hi) && new.lo == 0 && new.hi == 0

theorem first_leaf {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    screen .selective true m ps {} full = full := rfl

theorem no_witness {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    dominated m ps {} = false := rfl

end GeneralizedIntervalArithmetic.GradientSubtreeChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientSubtreeChecks
