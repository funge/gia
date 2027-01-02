import XorCurvature
import XorShortReplay

namespace GeneralizedIntervalArithmetic.XorQuadratic
open XorGrid (Five)
open SigmoidBackprop (Params)
open SigmoidXorBatch (X Y)
open SigmoidBatch (grad)
open Form (Holds literal activate)

variable {n : ℕ}

abbrev Tracks (j : ℤ) := XorFormBatch.Tracks (Holds (n:=n) j)
def slopes : Five (Form n) → Five (Form n) := XorFormBatch.slopes literal activate

theorem slopes_sound {j : ℤ} {p : Params ℝ 2 1} {m : Five (Form n)} (h : Tracks j m p) :
    Tracks j (slopes m) (grad .sum X Y p) :=
  XorFormBatch.slopes_sound literal activate (Holds j)
    ⟨Holds.constant h.2.2.1.1,Holds.sum,Holds.diff,Holds.prod,Holds.sig⟩ h

end GeneralizedIntervalArithmetic.XorQuadratic
