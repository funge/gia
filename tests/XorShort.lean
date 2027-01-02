import XorShortRuns
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorShortChecks
open XorShort
open XorBlocks (Point)
open XorGrid (seven)
open XorTerminal (run)
open SigmoidXorTraining (start)

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem prefix_link : run start 100128 = seven prefixEnd := continued

def first : Window :=
  ⟨32,⟨18733596,4743091,4773796,18552087,14034105⟩,
    ⟨18733615,4743097,4773801,18552106,14034119⟩⟩

theorem accepted : first.check rapidStart = true := by decide +kernel

-- The direct displacement changes on the third step. Check an
-- intermediate state using only the shared enclosure.
theorem interior : run (seven rapidStart) 3 = seven
    ⟨13847990133054332294,13845679634735365308,4616824321159838302,
      13852724689772857179,4627036568233896468⟩ :=
  (Window.replay accepted (n:=0) (initial:=seven rapidStart) rfl (j:=3)
    (by decide)).trans (by decide +kernel)

theorem adaptive :
    rapidPlan.map Piece.count = [32,32,64,64,64,32,32,64,64,32,32] ∧
    middlePlan.map Piece.count = [16,16,8,8,8,8,16,8,8,16,8,8] ∧
    (prefixPlan.flatMap Prod.snd).length = 128 ∧
    (mixedPlan.flatMap Prod.snd).length = 125 := by decide +kernel

-- The larger rectangle is inconclusive and must be split.
private def wide : Window := eval% (fit rapidStart (samples rapidStart 64))
theorem split : wide.check rapidStart = false := by decide +kernel

theorem reject :
    ({first with lo := {first.lo with d := 18733597}} : Window).check rapidStart = false ∧
    ({first with hi := {first.hi with d := 18733614}} : Window).check rapidStart = false ∧
    ({first with count := 0} : Window).check rapidStart = false ∧
    verify [.window first] rapidStart 31 rapidEnd = false ∧
    verify [.window first] rapidStart 32 rapidEnd = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- Neither endpoint of the enlarged interval may touch a subtraction
-- midpoint. Also reject a sign-crossing gradient.
theorem margins :
    Line.test ⟨(11,29),(0,0),10⟩ 1 1 0 = true ∧
    Line.test ⟨(10,29),(0,0),10⟩ 1 1 0 = false ∧
    Line.test ⟨(11,30),(0,0),10⟩ 1 1 0 = false ∧
    covers (gradientBand (-1,1)) (-1,1) = false := by decide +kernel

-- Keep the existing constant-block and binade-crossing cases available
-- through the same planner and verifier.
private def constantPlan : List Piece := eval% (generate XorBlocks.late 8)
private def crossingPlan : List Piece := eval% (generate XorBlocks.lowSide 1)

theorem reuse :
    (match constantPlan with | [.prior (.block _)] => true | _ => false) = true ∧
    verify constantPlan XorBlocks.late 8 (XorBlocks.billion.path XorBlocks.late 8) = true ∧
    verify crossingPlan XorBlocks.lowSide 1 XorBlocks.highSide = true ∧
    verify crossingPlan rapidStart 1 XorBlocks.highSide = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end GeneralizedIntervalArithmetic.XorShortChecks
#audit_namespace GeneralizedIntervalArithmetic.XorShortChecks
