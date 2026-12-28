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

theorem first_leaf {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    screen .selective true m ps {} full = full := rfl

theorem no_witness {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    dominated m ps {} = false := rfl

end GeneralizedIntervalArithmetic.GradientSubtreeChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientSubtreeChecks
