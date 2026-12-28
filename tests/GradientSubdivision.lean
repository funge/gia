import GradientSubdivision
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientSubdivisionChecks
open GradientSubdivision GradientInterior GradientBox HardwareAddition
open GradientOptimal (scale)
open GradientClip (advance)

local notation "chain" => (fun (n : ℕ) (d target : Int) =>
  (Model.mk (fun _ _ => scale) (fun _ => 0) (fun _ _ => scale) (fun _ => d)
    (fun _ => scale) (-target) : Model n 1 1))

def count {n h k : ℕ} (m : Model n h k) (I : Box Int n) : Option ℕ :=
  match plan (M := Id) m I with
  | .stable _ => none
  | .divided cs => some cs.length

-- A stable box takes the direct path. Touching a plane retains just
-- one side. Pinned zeros eliminate both branches, including a case
-- where the first layer alone has a strict sign.
#guard count (chain 1 scale 0) (fun _ => ⟨1,scale⟩) == none
#guard count (chain 1 scale 0) (fun _ => ⟨0,scale⟩) == some 1
#guard count (chain 1 scale 0) (fun _ => ⟨0,0⟩) == some 0
#guard count (chain 1 0 0) (fun _ => ⟨-scale,-1⟩) == some 0
#guard count (chain 1 0 0) (fun _ => ⟨-scale,scale⟩) == some 1
#guard (evaluate (chain 1 0 0) (fun _ => ⟨-scale,-1⟩)).isNone

-- The two oblique cuts yield three feasible regions. Check both a
-- one-sided limit and an interior extremum of the quadratic product.
#guard count (chain 2 (-scale/2) scale) (fun _ => ⟨-scale,scale⟩) == some 3
#guard (evaluate (chain 2 (-scale/2) scale) (fun _ => ⟨-scale,scale⟩)).any fun bs =>
  let pairs := bs.map fun b => (b.lo,b.hi)
  pairs[2]? == some (0xbff0000000000000,0x3fe0000000000000) &&
    pairs[3]? == some (0xbfe2000000000000,0x3ff0000000000000)

-- Correlated neurons share one cut. Exhaustive enumeration would
-- consider 2^24 masks. All but two are eliminated along the way.
#guard count (n := 1) (h := 12) (k := 12)
  ⟨fun _ _ => scale,fun _ => 0,fun _ _ => scale,fun _ => scale,fun _ => scale,0⟩
  (fun _ => ⟨-scale,scale⟩) == some 2

-- A zero-only cut can never produce a descendant.
theorem pinned {n : ℕ} (ps : List (GradientClip.Point n)) :
    advance (GradientRational.constant 0) ps = [] := by
  have h (p : GradientClip.Point n) : GradientClip.eval (GradientRational.constant 0) p = 0 := by
    simp [GradientClip.eval,GradientRational.constant]
  simp [advance,h]

end GeneralizedIntervalArithmetic.GradientSubdivisionChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientSubdivisionChecks
