import XorQuadraticPlan
import XorShortRuns

namespace GeneralizedIntervalArithmetic.XorQuadratic
open XorGrid (seven)
open XorBlocks (Point)
open XorTerminal (run)
open SigmoidXorTraining (start)

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

def sizes := [16,14,12,10,8,6]
def stop : Point := ⟨13844773434484322423,13844679106004095291,4615436910086283965,
  13849556094809378218,4624059823362121426⟩

-- Eight 128-step proofs, including the original benchmark window.
def earlyPages : List (Point × List Piece) :=
  eval% (pages XorShort.prefixStart 128 8 sizes)

theorem early : Linked XorShort.prefixStart stop 128 8 := by
  refine ⟨earlyPages,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem continued : run start 101024 = seven stop :=
  early.replay (by decide) XorBlocks.checkpoint

-- Reuse the supplied entry and endpoint from the first-order benchmark.
def million : List Piece := eval% (generate XorShort.mixedStart 128 [128])

theorem million_checked :
    verify million XorShort.mixedStart 128 XorShort.mixedEnd = true := by decide +kernel

theorem million_endpoint (entry : run start 1000000 = seven XorShort.mixedStart) :
    run start 1000128 = seven XorShort.mixedEnd :=
  verify_sound million_checked entry

end GeneralizedIntervalArithmetic.XorQuadratic
