import GradientBoundary
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientBoundaryChecks
open GradientBoundary GradientInterior GradientBox HardwareAddition
open GradientOptimal (scale)

-- First preactivation is the sum of inputs. Second is ReLU(sum) + d.
local notation "chain" => (fun (n : ℕ) (d target : Int) =>
  (Model.mk (fun _ _ => scale) (fun _ => 0) (fun _ _ => scale) (fun _ => d) (fun _ => scale) (-target) : Model n 1 1))

def table {n h k : ℕ} (m : Model n h k) (I : Box Int n) :=
  (evaluate m I).map fun bs => bs.map fun b => (b.lo,b.hi)

-- The stable-only algorithm fails on a genuine crossing.
#guard (GradientRational.direct (M := Id) (chain 1 scale (2*scale))
  (fun _ => ⟨-scale,2*scale⟩)).isNone

-- x(x-1) on the active side has a stationary minimum at x = 1/2.
#guard table (chain 1 scale (2*scale)) (fun _ => ⟨-scale,2*scale⟩) == some [
  (0xbfd0000000000000,0x4000000000000000), (0xbff0000000000000,0x3ff0000000000000),
  (0xbfd0000000000000,0x4000000000000000), (0xbff0000000000000,0x3ff0000000000000),
  (0xbff0000000000000,0x4008000000000000), (0xbff0000000000000,0x3ff0000000000000)]

-- At x ≤ 0 the second preactivation is identically zero. Adding a
-- spurious inactive branch would lower both bias bounds from 1 to 0.
#guard table (chain 1 0 (-scale)) (fun _ => ⟨-scale,scale⟩) == some [
  (0,0x4000000000000000), (0x3ff0000000000000,0x4000000000000000),
  (0,0x4000000000000000), (0x3ff0000000000000,0x4000000000000000),
  (0,0x4000000000000000), (0x3ff0000000000000,0x4000000000000000)]
#guard (table (chain 1 0 (-scale)) (fun _ => ⟨-scale,0⟩)).isNone
#guard (table (chain 1 scale 0) (fun _ => ⟨0,0⟩)).isNone

-- Oblique cuts at x+y = 0 and 1/2. The second weight gradient has
-- minimum -9/16 at x+y = 3/4. The first bias approaches -1 at the cut.
#guard table (chain 2 (-scale/2) scale) (fun _ => ⟨-scale,scale⟩) == some [
  (0xbff0000000000000,0x3fe0000000000000), (0xbff0000000000000,0x3fe0000000000000),
  (0xbff0000000000000,0x3fe0000000000000), (0xbfe2000000000000,0x3ff0000000000000),
  (0xbff0000000000000,0x3fe0000000000000), (0xbfd0000000000000,0x3fe8000000000000),
  (0xbff0000000000000,0x3fe0000000000000)]

-- For 3x-1 followed by the identity, target -1, the strict inputs
-- are (1/3,1]. The first weight derivative 3x² approaches 1/3.
#guard (table (n := 1) (h := 1) (k := 1)
  ⟨fun _ _ => 3*scale,fun _ => -scale,fun _ _ => scale,fun _ => 0,fun _ => scale,scale⟩
  (fun _ => ⟨0,scale⟩)).any fun bs =>
    bs.head? == some (0x3fd5555555555555,0x4008000000000000)

-- On the full interval [0, least subnormal] only x > 0 contributes.
-- The first bias gradient ranges over (1, 1 + 2^-1074].
#guard (table (chain 1 scale 0) (fun _ => ⟨0,1⟩)).any fun bs =>
  bs[1]? == some (0x3ff0000000000000,0x3ff0000000000001)

-- A neuron pinned to zero throughout the box leaves no strict input.
theorem pinned {n h k : ℕ} {p : ReluTwoHidden.Params n h k}
    {D : Set (Fin n → ℝ)} (l : Fin k)
    (hz : ∀ x ∈ D, ReluTwoHidden.secondPreactivation p x l = 0) :
    regular p D = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ => hx.2.2 l (hz x hx.1))

end GeneralizedIntervalArithmetic.GradientBoundaryChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientBoundaryChecks
