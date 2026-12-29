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
  -- Exact cancellation also handles a zero residual with active units.
  let c := search m I .affine (zeros := true)
  let r := search m I .affine (zeros := true) (reuse := true)
  let z := search m I .affine (zeros := true) (reuse := true) (weights := true)
  (z.columnSearches,z.scaledWeights,z.solved) == (0,0,0) &&
    (r.scaledBiases,r.residualScans,r.directZeros,r.solved) == (0,0,12,0) &&
  (c.leaves,c.seedZeros,c.directZeros,c.solved) == (1,12,12,0) &&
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

-- Vertices alone give zero on this diagonal. The exact minimum
-- of a(a-1), a=x+y, occurs halfway across the clipped triangle.
#guard
  let ps : List (GradientClip.Point 2) := [![0,0],![1,0],![0,1]]
  let a := pureForm (n := 2) ⟨0,#v[1,1]⟩
  let e := pureForm (n := 2) ⟨-1,#v[1,1]⟩
  let r := productBound ps a e
  r.lo == -1/4 && r.hi == 0

-- Zero products at both endpoints need not vanish in the interior.
-- Check every slope, and retain a nonzero constant even at width zero.
#guard
  let a : GradientWitness.Factor 2 := ⟨0,#v[0,1]⟩
  let b : GradientWitness.Factor 2 := ⟨1,#v[0,-1]⟩
  let z : GradientWitness.Factor 2 := ⟨0,#v[0,0]⟩
  let cell : GradientBoundary.Cell 2 0 0 := ⟨[![0,0],![0,1]],fun _ => (a,b)⟩
  !zeroProduct (a,b) && (solve cell .bias).hi == 1/4 &&
    zeroProduct (z,b) && zeroProduct (a,z) &&
    !zeroProduct (n := 0) (GradientRational.constant 1,GradientRational.constant (-1))

-- The error 1-x+y gives a strip of positive width for 0 ≤ y ≤ 1/8.
-- The x derivative product peaks at (9/16,1/8) even while the last
-- second-layer gate is still unresolved. Test all three weight blocks.
#guard
  let m : Model 2 2 3 :=
    ⟨fun j i => if j == i then scale else 0,fun _ => 0,
     fun l j => if (l == 1) == (j == 1) then scale else 0,
     ![0,0,-(scale/2)],![-scale,scale,0],scale⟩
  let ps := GradientClip.points (n := 2) (fun i => ⟨0,if i == 0 then scale else scale/8⟩) []
  let old := (envelope m ps true).get (.output 0)
  let new := quadraticEnvelope m ps
  let unit := (scale : ℚ)^7
  old.hi*8 == 9*unit &&
    (new.get (.output 0)).hi*256 == 81*unit &&
    (new.get (.weight₁ 0 0)).lo*256 == -81*unit &&
    (new.get (.weight₂ 0 0)).lo*256 == -81*unit

-- The secant through the first two points misses y. The third
-- point and both independent remainders must widen the strip.
#guard
  let ps : List (GradientClip.Point 2) := [![0,0],![1,0],![0,1]]
  let a : Shared 2 := ⟨⟨0,#v[1,0]⟩,⟨0,1,by decide⟩⟩
  let e : Shared 2 := ⟨⟨-1,#v[1,2]⟩,⟨0,1,by decide⟩⟩
  let r := productBound ps a e
  r.lo == -1 && r.hi == 8

-- Touching an endpoint or covering just below a quarter of an
-- interval containing zero leaves the product for exact search.
-- Equality at the quarter threshold still justifies a trial.
#guard
  let old : QInterval := ⟨-4,0,by decide⟩
  !worthwhile old ⟨0,2,by decide⟩ &&
  !worthwhile old ⟨1,2,by decide⟩ &&
  !worthwhile old ⟨-99/100,1,by norm_num⟩ &&
  worthwhile old ⟨-1,0,by decide⟩ &&
  worthwhile ⟨-2,2,by norm_num⟩ ⟨-1/2,1/2,by norm_num⟩

-- Away from zero, x(20-x) on [9,11] ranges over [99,100]
-- inside [81,121]. A quarter-width cutoff would miss this case.
#guard
  let m : Model 1 1 1 := ⟨fun _ _ => scale,fun _ => 0,fun _ _ => scale,
    fun _ => 0,fun _ => -scale,20*scale⟩
  let ps := GradientClip.points (n := 1) (fun _ => ⟨9*scale,11*scale⟩) []
  let unit := (scale : ℚ)^7
  let best : QInterval := ⟨99,100,by decide⟩
  let t : State 1 1 1 := {best := some ⟨fun _ => best.mul (.point unit)⟩}
  let q : GradientLine.Coord 1 1 1 := .output 0
  (screen .affine true m ps t full).get q &&
    !(screen .adaptive true m ps t full).get q &&
    (screen .adaptive false m ps t full).get q

-- On the positive half, dv[0] = x(x-1). The negative half already
-- witnesses its entire range before the split at 1/2.
#guard
  let m : Model 1 2 2 :=
    ⟨fun j _ => if j == 0 then -scale else scale,fun _ => 0,
     fun _ _ => scale,fun l => if l == 0 then 0 else -(scale/2),
     fun l => if l == 0 then scale else 0,-scale⟩
  let ps := GradientClip.points (n := 1) (fun _ => ⟨0,scale⟩) []
  let old := (envelope m ps true).get (.output 0)
  let new := (quadraticEnvelope m ps).get (.output 0)
  let unit := (scale : ℚ)^7
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let b := search m I .quadratic
  let c := search m I .adaptive
  -- The seed policy switches back to inactive-first after the first leaf.
  let d := search m I .adaptive activeFirst
  let e := search m I .adaptive activeSeed
  old.lo == -unit && new.lo*4 == -unit && new.hi == 0 &&
    (b.requested,b.solved) == (34,20) &&
    (c.requested,c.solved,c.work.eligible,c.work.tried,c.work.retired) == (34,20,13,7,7) &&
    (d.splits,d.activeLeads,d.solved) == (3,3,20) &&
    (e.splits,e.activeLeads,e.solved) == (3,2,19)

-- After x=5/8 and y=1, a subtree still straddles y=1/4.
-- Retiring the remaining products skips both children at once.
#guard
  let m : Model 2 2 4 :=
    ⟨fun j i => if j == i then scale else 0,fun _ => 0,
     fun l i => (if i == 0 then ![scale,0,0,scale] else ![0,scale,-scale,0]) l,
     ![0,-(scale/4),scale,-(5*scale/8)],![scale,0,0,0],-scale⟩
  let I : Box Int 2 := fun i => ⟨0,if i == 0 then scale else 2*scale⟩
  let a := search m I .affine
  let b := search m I .quadratic
  let c := search m I .adaptive
  -- In reverse order, those witnesses arrive too late to skip the cut.
  let d := search m I .adaptive activeFirst
  (d.leaves,d.skipped,d.solved) == (6,0,41) &&
    (a.leaves,a.skipped,a.solved) == (6,0,48) &&
    (b.leaves,b.skipped,b.solved) == (4,1,31) &&
    (c.leaves,c.skipped,c.solved,c.work.eligible,c.work.tried,c.work.retired) == (4,1,31,16,10,7)

-- On [-2,3] the positive side already witnesses the entire range
-- [0,2] of max(0,|x|-1). Reverse the first split and the crossing
-- at -1 can be pruned before constructing either of its children.
#guard
  let m : Model 1 2 1 :=
    ⟨fun j _ => if j == 0 then -scale else scale,fun _ => 0,
     fun _ _ => scale,fun _ => -scale,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-2*scale,3*scale⟩
  let a := search m I .adaptive
  let b := search m I .adaptive activeFirst
  (a.leaves,a.splits,a.skipped,a.activeLeads) == (4,3,0,0) &&
    (b.leaves,b.splits,b.skipped,b.activeLeads) == (2,2,1,2) &&
    (evaluate m I .adaptive activeFirst).any fun bs =>
      bs[7]?.any fun v => v.lo == 0 && v.hi == 0x4000000000000000

-- The first active child has a pinned second preactivation, hence
-- no strict leaf. Keep preferring active children until a table exists.
#guard
  let m : Model 1 3 1 :=
    ⟨fun j _ => if j == 2 then scale else -scale,
     fun j => if j == 0 then -scale else 0,
     fun _ j => if j == 1 then scale else 0,fun _ => 0,fun _ => 0,scale⟩
  let b := search m (fun _ => ⟨-2*scale,2*scale⟩) .adaptive activeSeed
  (b.leaves,b.splits,b.activeLeads) == (2,2,2) && b.best.isSome &&
    (evaluate m (fun _ => ⟨0,2*scale⟩) .adaptive activeSeed).isNone

-- All five strict regions have the same gradients. Descending cuts
-- at 3, 2, 0, -2 before the first leaf. Choosing 0 first allows
-- pruning the whole positive side, including both remaining cuts.
#guard
  let m : Model 1 4 1 :=
    ⟨fun _ _ => scale, ![2*scale,0,-2*scale,-3*scale],
     fun _ _ => 0,fun _ => scale,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-4*scale,4*scale⟩
  let a := search m I .affine
  let b := search m I .affine inactiveFirst balanced
  (a.leaves,a.splits,a.skipped,a.reordered) == (5,4,0,0) &&
    (b.leaves,b.splits,b.skipped,b.reordered) == (2,2,1,1)

-- The first layer passes x+5. Second-layer thresholds at -2, 0, 2
-- split at the middle index first. The recovered output derivatives
-- must still correspond to the original rows.
#guard
  let m : Model 1 1 3 :=
    ⟨fun _ _ => scale,fun _ => 5*scale,fun _ _ => scale,
     ![-3*scale,-5*scale,-7*scale],fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-4*scale,4*scale⟩
  let b := search m I .adaptive activeSeed balanced
  (b.splits,b.reordered) == (3,1) && b.best.any fun t =>
    (List.finRange 3).map (fun l => (t.get (.output l)).hi / (scale : ℚ)^7) == [6,4,2]

-- Recompute the margins after clipping. Both planes cross both
-- boxes, but the centered one changes. Ties favor the last index.
#guard
  let m : Model 1 2 0 :=
    ⟨fun _ _ => scale,![scale,-scale],fun _ _ => 0,fun _ => 0,fun _ => 0,scale⟩
  let choose := fun l u =>
    let ps := GradientClip.points (n := 1) (fun _ => ⟨l*scale,u*scale⟩) []
    balanced 1 Sum.inl (GradientBoundary.first m) ps full ({} : State 1 2 0)
  choose (-4) 2 == 0 && choose (-2) 4 == 1 && choose (-4) 4 == 1

-- A pinned plane rules out every strict completion before either
-- side of a genuine crossing is visited.
#guard
  let m : Model 1 2 0 :=
    ⟨fun j _ => if j == 0 then 0 else scale,fun _ => 0,
     fun _ _ => 0,fun _ => 0,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let b := search m I .whole inactiveFirst balanced
  (search m I).splits == 1 && b.splits == 0 && b.best.isNone

-- With identical planes the original neuron identity still matters.
-- The only live job is a second-layer weight. It vanishes when either
-- its source or destination is inactive. Zero at either endpoint counts.
#guard
  let live : Mask 1 3 2 := ⟨fun
    | .weight₂ l j => l == 0 && j == 1
    | _ => false⟩
  let a := fun _ : Fin 2 => GradientRational.constant (n := 1) 0
  let choose := fun (ids : Fin 2 → Neuron 3 2) (mask : Mask 1 3 2) (z : QInterval) =>
    witnessAware 1 ids a [] mask {best := some ⟨fun _ => z⟩}
  let src : Fin 2 → Neuron 3 2 := ![.inl 1,.inl 2]
  let dst : Fin 2 → Neuron 3 2 := ![.inr 0,.inr 1]
  witnessAware 1 src a [] live {} == 1 &&
    choose src live (fixed 1) == 1 && choose src live (fixed (-1)) == 1 &&
    choose src live ⟨-1,0,by decide⟩ == 0 && choose dst live ⟨0,1,by decide⟩ == 0 &&
    choose dst ⟨fun _ => false⟩ (fixed 0) == 1

-- For x > 0, the output derivatives are 0, x+1/2 and x.
-- The first table already covers zero for row 0 but not row 1.
-- Pick the cut at -1, then prune the cut at -1/2 after visiting
-- x < -1. With active seeding the same choice has a different cost.
#guard
  let m : Model 1 1 3 :=
    ⟨fun _ _ => scale,fun _ => 4*scale,
     fun l _ => if l == 0 then -scale else scale,
     ![3*scale,-(7*scale/2),-4*scale],fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-3*scale,3*scale⟩
  let a := search m I .affine activeFirst
  let b := search m I .affine activeFirst witnessAware
  let c := search m I .affine activeSeed witnessAware
  (a.leaves,a.splits,a.skipped) == (4,3,0) &&
    (b.leaves,b.splits,b.skipped,b.reordered) == (2,2,1,1) &&
    (c.leaves,c.splits,c.skipped,c.reordered) == (4,3,0,1) &&
    b.best.any fun t =>
      (List.finRange 3).map (fun l => (t.get (.output l)).hi / (scale : ℚ)^7) == [2,7/2,3]

-- On [-1,1], both second-layer units stay active. The residual
-- 2(2-x) - (4+2x) + 1 ranges from -3 to 5. Both layers include
-- a negative multiplier. Only the five weights need product searches.
#guard
  let m : Model 1 1 2 :=
    ⟨fun _ _ => scale,fun _ => 2*scale,
     fun l _ => if l == 0 then -scale else 2*scale,
     fun l => if l == 0 then 4*scale else 0,
     fun l => if l == 0 then 2*scale else -scale,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let b := search m I .whole (reuse := true)
  let unit := (scale : ℚ)^7
  (b.leaves,b.requested,b.scaledBiases,b.residualScans,b.solved) == (1,9,4,1,5) &&
    b.best.any fun t =>
      let bounds := fun q => ((t.get q).lo / unit,(t.get q).hi / unit)
      bounds .bias == (-3,5) && bounds (.bias₁ 0) == (-20,12) &&
        bounds (.bias₂ 0) == (-6,10) && bounds (.bias₂ 1) == (-5,3)

-- e = 1 + |x| on [-2,1]. Visiting x < 0 first covers the output
-- bias globally with [1,3]. On x > 0 the newly active first bias
-- needs the local [1,2]. Reusing the incumbent would give [0,3].
#guard
  let m : Model 1 2 1 :=
    ⟨fun j _ => if j == 0 then scale else -scale,fun _ => 0,
     fun _ _ => scale,fun _ => scale,fun _ => scale,0⟩
  let b := search m (fun _ => ⟨-2*scale,scale⟩) .affine activeFirst
    (zeros := true) (reuse := true)
  let unit := (scale : ℚ)^7
  (b.leaves,b.residualScans,b.scaledBiases,b.directZeros,b.solved) == (2,2,4,4,5) &&
    b.best.any fun t =>
      let x := t.get (.bias₁ 0)
      let y := t.get .bias
      (x.lo,x.hi,y.lo,y.hi) == (0,2*unit,unit,3*unit)

-- With zero hidden widths, the sole output bias has a constant residual.
#guard
  let m : Model 0 0 0 :=
    ⟨fun _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,-2*scale⟩
  let b := search m (fun _ => ⟨0,0⟩) .whole (reuse := true)
  (b.leaves,b.scaledBiases,b.residualScans,b.solved) == (1,1,1,0) &&
    b.best.any fun t => (t.get .bias).lo == -2*(scale : ℚ)^7 &&
      (t.get .bias).hi == -2*(scale : ℚ)^7

-- On the active side x > 0 the second bias derivative is 1+x
-- and the weight derivative is (1+x)(2+x). Both need a new zero
-- from the inactive side. Only the output row already includes zero.
#guard
  let m : Model 1 1 1 :=
    ⟨fun _ _ => scale,fun _ => 2*scale,fun _ _ => scale,
     fun _ => -2*scale,fun _ => scale,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let a := search m I .affine activeFirst descending true
  let b := search m I .affine inactiveFirst descending true
  let unit := (scale : ℚ)^7
  -- The three remaining zeros at the second leaf include the two
  -- missing endpoints. Reversing order seeds five zero coordinates.
  let c := search m I .affine activeFirst descending true true
  let d := search m I .affine inactiveFirst descending true true
  -- The second leaf has a covered output bias but two missing hidden
  -- biases. Direct zeros eliminate the second residual scan entirely.
  let e := search m I .affine activeFirst descending true false true
  let f := search m I .affine activeFirst descending true true true
  (e.residualScans,e.scaledBiases,e.solved) == (2,5,4) &&
    (f.residualScans,f.scaledBiases,f.solved) == (1,3,3) &&
    (c.seedZeros,c.directZeros,c.zeroRetired,c.solved) == (0,3,1,6) &&
    (d.seedZeros,d.directZeros,d.solved) == (5,5,7) &&
    (a.zeroRetired,a.requested,a.solved) == (1,11,9) &&
    (b.zeroRetired,b.requested,b.solved) == (0,12,12) &&
    [a,b,c,d,e,f].all fun result => result.best.any fun t =>
      let u := t.get (.weight₂ 0 0)
      let d := t.get (.bias₂ 0)
      (u.lo,u.hi,d.lo,d.hi) == (0,6*unit,0,2*unit)

-- Even without a leaf screen the first strict leaf supplies a full
-- table. Its sibling can skip the first weight, bias and U column.
#guard
  let m : Model 1 1 1 :=
    ⟨fun _ _ => scale,fun _ => 0,fun _ _ => scale,
     fun _ => scale,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let a := search m I .whole activeFirst
  let b := search m I .whole activeFirst descending true
  (a.solved,b.solved,b.zeroRetired) == (12,9,3)

-- A crossing screen leaves just the output weight live. The
-- inactive second-layer child can finish without a leaf screen.
#guard
  let m : Model 1 2 1 :=
    ⟨fun _ _ => scale,![-scale,0],fun _ j => if j == 0 then 0 else scale,
     fun _ => -(scale/2),fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-2*scale,2*scale⟩
  let a := search m I .affine activeFirst
  let b := search m I .affine activeFirst descending true
  (a.leaves,a.requested,a.solved) == (4,20,10) &&
    (b.leaves,b.requested,b.solved,b.finished) == (3,11,10,1)

-- A pinned second layer cannot supply witnesses, even if every
-- gradient formula downstream of the first layer would vanish.
#guard
  let m : Model 1 1 1 :=
    ⟨fun _ _ => scale,fun _ => 0,fun _ _ => 0,
     fun _ => 0,fun _ => 0,scale⟩
  let I : Box Int 1 := fun _ => ⟨-scale,scale⟩
  let b := search m I .adaptive activeSeed witnessAware true
  let c := search m I .adaptive activeSeed witnessAware true true
  let d := search m I .adaptive activeSeed witnessAware true true true
  (d.leaves,d.residualScans,d.scaledBiases) == (0,0,0) && d.best.isNone &&
    (c.leaves,c.seedZeros,c.directZeros) == (0,0,0) && c.best.isNone &&
    (evaluate m I .adaptive activeSeed witnessAware true true).isNone &&
    (b.leaves,b.zeroRetired,b.finished) == (0,0,0) &&
    (evaluate m I .adaptive activeSeed witnessAware true).isNone

-- The common product x(1-x) has zero endpoints but attains 1/4
-- at x=1/2. Opposite signed rows exchange lower and upper witnesses.
#guard
  let m : Model 1 2 2 :=
    ⟨fun j _ => if j == 0 then scale else 0,fun j => if j == 0 then 0 else scale,
     fun l j => if j == l then scale else 0,fun _ => scale,
     fun l => if l == 0 then -scale else 2*scale,-2*scale⟩
  let I : Box Int 1 := fun _ => ⟨0,scale⟩
  let a := search m I .whole (zeros := true) (reuse := true)
  let b := search m I .whole (zeros := true) (reuse := true) (weights := true)
  let unit := (scale : ℚ)^7
  (a.solved,b.solved,b.scaledWeights,b.columnSearches) == (8,5,6,3) &&
    [a,b].all fun r => r.best.any fun t =>
      let bounds := fun q => ((t.get q).lo / unit,(t.get q).hi / unit)
      bounds (.weight₁ 0 0) == (-1/4,0) && bounds (.weight₁ 1 0) == (0,1/2) &&
      bounds (.weight₂ 0 0) == (-1/4,0) && bounds (.weight₂ 1 0) == (0,1/2) &&
      bounds (.weight₂ 0 1) == (-1,0) && bounds (.weight₂ 1 1) == (0,2)

theorem first_leaf {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    screen .selective true m ps {} full = full := rfl

theorem no_witness {n h k : ℕ} (m : Model n h k) (ps : List (GradientClip.Point n)) :
    dominated m ps {} = false := rfl

end GeneralizedIntervalArithmetic.GradientSubtreeChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientSubtreeChecks
