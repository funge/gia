import XorShortReplay

namespace GeneralizedIntervalArithmetic.XorShort
open XorBlocks (Point)
open XorGrid (seven)
open XorTerminal (run)
open SigmoidXorTraining (start)

set_option maxRecDepth 64000
set_option maxHeartbeats 200000000

def prefixStart : Point := XorFast.seed18.2
def prefixEnd : Point := ⟨13844768345673878026,13844677136755038406,4615432908681815742,13849551123786605272,4624052211191521858⟩
def prefixPlan : List (Point × List Piece) := eval% (pages prefixStart 16 8)
theorem prefix_checked : Linked prefixStart prefixEnd 16 8 := by
  refine ⟨prefixPlan,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel
theorem continued : run start 100128 = seven prefixEnd :=
  prefix_checked.replay (by decide) XorBlocks.checkpoint

-- Supplied input at 1,000,000. The link to this state remains external.
def mixedStart : Point := ⟨13846075093385058741,13845136094611269081,4616276239637630572,13850833108045365946,4625602369670592590⟩
def mixedEnd : Point := ⟨13846075165697362354,13845136117707532823,4616276262978278605,13850833179236796944,4625602423805250183⟩
def mixedPlan : List (Point × List Piece) := eval% (pages mixedStart 16 8)
theorem mixed_checked : Linked mixedStart mixedEnd 16 8 := by
  refine ⟨mixedPlan,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel
theorem mixed_endpoint (entry : run start 1000000 = seven mixedStart) :
    run start 1000128 = seven mixedEnd :=
  mixed_checked.replay (by decide) entry

-- Supplied input at 10,000,000. The link to this state remains external.
def middleStart : Point := ⟨13847372498074008327,13845517749323826931,4616661307748699088,13852113470366384503,4626573910835430297⟩
def middleEnd : Point := ⟨13847372505273129663,13845517751277915298,4616661309717419373,13852113477485330532,4626573916227661713⟩
def middlePlan : List Piece := eval% (generate middleStart 128)
theorem middle_checked : verify middlePlan middleStart 128 middleEnd = true := by decide +kernel
theorem middle_endpoint (entry : run start 10000000 = seven middleStart) :
    run start 10000128 = seven middleEnd :=
  verify_sound middle_checked entry

-- Supplied input at 30,000,000. The link to this state remains external.
def rapidStart : Point := ⟨13847990132998131450,13845679634721136019,4616824321145516899,13852724689717200863,4627036568191794112⟩
def rapidEnd : Point := ⟨13847990142589660819,13845679637149579479,4616824323589680913,13852724699215798219,4627036575377201947⟩
def rapidPlan : List Piece := eval% (generate rapidStart 512)
theorem rapid_checked : verify rapidPlan rapidStart 512 rapidEnd = true := by decide +kernel
theorem rapid_endpoint (entry : run start 30000000 = seven rapidStart) :
    run start 30000512 = seven rapidEnd :=
  verify_sound rapid_checked entry

end GeneralizedIntervalArithmetic.XorShort
