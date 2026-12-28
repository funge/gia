import GradientRationalProgram
import GradientOptimalProgram
import GradientWitnessProgram
import GradientLowRankProgram
import GradientQuadraticProgram
import GradientJointProgram
import GradientAffineProgram
import GradientInteriorProgram
import GradientBoxProgram
import CertifiedGradientProgram
import AdaptiveGradientProgram
import DirectedGradientProgram
import DirectedTwoHiddenProgram
import DirectedBatchProgram
import ExactSignProgram
import DirectedBackpropProgram
import DirectedReluProgram
import DirectedDotProductProgram
import HardwareQuotientProgram
import HardwareEvaluatorProgram
import HardwareAffineProductProgram
import HardwareAffineProgram
import TrigHalvingProgram
import SplitReductionProgram
import DyadicReductionProgram
import CosineProgram
import QuadrantProgram
import SineReductionProgram
import HardwareBounds
import SineProgram

open GeneralizedIntervalArithmetic.HardwareAddition

/-- Logical fallback throws. Compiled extern execution is tested below;
no theorem asserts that this IO definition equals the C implementation. -/
@[extern "gia_directed_add"]
def directedAdd (_a _b : Float) : IO (Option (Float × Float)) :=
  throw (IO.userError "hardware adapter not linked")

@[extern "gia_directed_sub"]
def directedSub (_a _b : Float) : IO (Option (Float × Float)) :=
  throw (IO.userError "hardware adapter not linked")

@[extern "gia_directed_mul"]
def directedMul (_a _b : Float) : IO (Option (Float × Float)) :=
  throw (IO.userError "hardware adapter not linked")

-- Raw corner results remain available for independent execution checks.
def cornerProducts (a b : Bounds Float) : IO (Array (Option (Float × Float))) := do
  return #[← directedMul a.lo b.lo, ← directedMul a.lo b.hi,
    ← directedMul a.hi b.lo, ← directedMul a.hi b.hi]

def chooseMin (a b : Float) : Float := if a ≤ b then a else b
def chooseMax (a b : Float) : Float := if a ≤ b then b else a

def multiply (a b : Bounds Float) : IO (Option (Bounds Float)) := do
  let ll ← directedMul a.lo b.lo
  let lh ← directedMul a.lo b.hi
  let hl ← directedMul a.hi b.lo
  let hh ← directedMul a.hi b.hi
  return GeneralizedIntervalArithmetic.HardwareMultiplication.assembleFour chooseMin chooseMax ll lh hl hh

@[extern "gia_directed_div"]
def directedDiv (_a _b : Float) : IO (Option (Float × Float)) :=
  throw (IO.userError "hardware adapter not linked")

def finiteLt (a b : Float) : Bool := decide (a < b)

def divide (a b : Bounds Float) : IO (Option (Bounds Float)) := do
  unless GeneralizedIntervalArithmetic.HardwareDivision.awayZero finiteLt 0.0 b do
    return none
  let ll ← directedDiv a.lo b.lo
  let lh ← directedDiv a.lo b.hi
  let hl ← directedDiv a.hi b.lo
  let hh ← directedDiv a.hi b.hi
  return GeneralizedIntervalArithmetic.HardwareDivision.assembleGuarded
    finiteLt 0.0 chooseMin chooseMax b ll lh hl hh

@[extern "gia_directed_sqrt"]
def directedSqrt (_a : Float) : IO (Option (Float × Float)) :=
  throw (IO.userError "hardware adapter not linked")

/-- Finite partial-domain enclosure; none alone does not classify the domain. -/
def squareRoot (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  if a.hi < 0.0 || a.hi < a.lo then return none
  let lower ← directedSqrt (chooseMax a.lo 0.0)
  let upper ← directedSqrt a.hi
  return assemble lower upper

@[extern "gia_rounding_restored"]
def roundingRestored : IO Bool := throw (IO.userError "hardware adapter not linked")

def add (a b : Bounds Float) : IO (Option (Bounds Float)) := do
  let lower ← directedAdd a.lo b.lo
  let upper ← directedAdd a.hi b.hi
  return assemble lower upper

def subtract (a b : Bounds Float) : IO (Option (Bounds Float)) := do
  let lower ← directedSub a.lo b.hi
  let upper ← directedSub a.hi b.lo
  return assemble lower upper

/-- Restricted-domain Taylor enclosure, using only directed arithmetic. -/
def sine (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  GeneralizedIntervalArithmetic.HardwareSine.run
    (GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt 0.0 1.0)
    add subtract multiply divide 0.0 ⟨6.0, 6.0⟩ ⟨120.0, 120.0⟩ ⟨5040.0, 5040.0⟩ a

/-- Monotone endpoint enclosure on [-1,1], with subtraction-based reflection. -/
def sineEndpoints (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  GeneralizedIntervalArithmetic.HardwareSine.endpoints
    (GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-1.0) 1.0)
    (GeneralizedIntervalArithmetic.HardwareSine.signedPoint finiteLt 0.0 subtract sine) a

/-- Adjacent binary64 endpoints whose exact dyadic values bracket pi in Lean. -/
def piBounds : Bounds Float :=
  ⟨Float.ofBits 0x400921fb54442d18, Float.ofBits 0x400921fb54442d19⟩

/-- Try certified whole-period shifts; no guessed quotient is treated as exact. -/
def sineReduced (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  if finiteLt a.hi a.lo then return none
  GeneralizedIntervalArithmetic.HardwareSine.searchPeriods multiply subtract sineEndpoints
    piBounds a (GeneralizedIntervalArithmetic.HardwareSine.periodCandidates 0.0 2.0 (-2.0) 4.0 (-4.0))

def cosine (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  GeneralizedIntervalArithmetic.HardwareCosine.run
    (GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-1.0) 1.0)
    add subtract multiply divide chooseMin 0.0 1.0
    ⟨2.0,2.0⟩ ⟨24.0,24.0⟩ ⟨720.0,720.0⟩ ⟨40320.0,40320.0⟩ a

def markFloat : GeneralizedIntervalArithmetic.HardwareQuadrants.Mark → Float
  | .neg4 => -4.0 | .neg375 => -3.75 | .neg225 => -2.25 | .neg075 => -0.75
  | .pos075 => 0.75 | .pos225 => 2.25 | .pos375 => 3.75 | .pos4 => 4.0
  | .neg15 => -1.5 | .neg1 => -1.0 | .neg05 => -0.5 | .zero => 0.0
  | .pos05 => 0.5 | .pos1 => 1.0 | .pos15 => 1.5

def sineQuadrants (a : Bounds Float) : IO (Option (Bounds Float)) := do
  unless a.lo.isFinite && a.hi.isFinite do return none
  GeneralizedIntervalArithmetic.HardwareQuadrants.run
    (GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-4.0) 4.0)
    finiteLt chooseMin chooseMax
    (GeneralizedIntervalArithmetic.HardwareQuadrants.evaluate
      multiply subtract sineEndpoints cosine 0.0 piBounds)
    (GeneralizedIntervalArithmetic.HardwareQuadrants.table markFloat) a

def sineGlobal (a : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (fun I => GeneralizedIntervalArithmetic.HardwareSine.searchPeriods multiply subtract
      sineQuadrants piBounds I
      (GeneralizedIntervalArithmetic.HardwareSine.periodCandidates 0.0 2.0 (-2.0) 4.0 (-4.0)))
    (-1.0) 1.0 a

/-- Heuristic selection only; all proposed shifts have certified integer witnesses. -/
def acceptShift (I S : Bounds Float) : Bool :=
  (!(finiteLt S.lo 0.0) && !(finiteLt I.lo S.hi)) ||
  (!(finiteLt 0.0 S.hi) && !(finiteLt S.lo I.hi))

def sineDyadic (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (GeneralizedIntervalArithmetic.HardwareSine.dyadicRun add multiply subtract
      acceptShift sineGlobal piBounds ⟨2.0,2.0⟩ ⟨-2.0,-2.0⟩ 20)
    (-1.0) 1.0 I

def piTail : Bounds Float :=
  ⟨Float.ofBits 0x3ca1a60d3bc55bea, Float.ofBits 0x3ca1a66bae498e34⟩

def sineSplit (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (GeneralizedIntervalArithmetic.HardwareSine.splitRun add multiply subtract
      acceptShift sineGlobal ⟨piBounds.lo,piBounds.lo⟩ piTail ⟨2.0,2.0⟩ ⟨-2.0,-2.0⟩ 0.0 40)
    (-1.0) 1.0 I

def sineUnsplit40 (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (GeneralizedIntervalArithmetic.HardwareSine.dyadicRun add multiply subtract
      acceptShift sineGlobal piBounds ⟨2.0,2.0⟩ ⟨-2.0,-2.0⟩ 40)
    (-1.0) 1.0 I

def sineFineLocal (I : Bounds Float) : IO (Option (Bounds Float)) := do
  unless I.lo.isFinite && I.hi.isFinite do return none
  unless GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-1.0) 1.0 I do return none
  GeneralizedIntervalArithmetic.HardwareHalving.sine multiply subtract divide
    sineEndpoints cosine ⟨2.0,2.0⟩ ⟨1.0,1.0⟩ 3 I

def cosineFineLocal (I : Bounds Float) : IO (Option (Bounds Float)) := do
  unless I.lo.isFinite && I.hi.isFinite do return none
  unless GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-1.0) 1.0 I do return none
  GeneralizedIntervalArithmetic.HardwareHalving.cosine multiply subtract divide
    sineEndpoints cosine ⟨2.0,2.0⟩ ⟨1.0,1.0⟩ 3 I

def sineFineQuadrants (I : Bounds Float) : IO (Option (Bounds Float)) := do
  unless I.lo.isFinite && I.hi.isFinite do return none
  GeneralizedIntervalArithmetic.HardwareQuadrants.run
    (GeneralizedIntervalArithmetic.HardwareSine.unitGuard finiteLt (-4.0) 4.0)
    finiteLt chooseMin chooseMax
    (GeneralizedIntervalArithmetic.HardwareQuadrants.evaluate
      multiply subtract sineFineLocal cosineFineLocal 0.0 piBounds)
    (GeneralizedIntervalArithmetic.HardwareQuadrants.table markFloat) I

def sineFineGlobal (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (fun I => GeneralizedIntervalArithmetic.HardwareSine.searchPeriods multiply subtract
      sineFineQuadrants piBounds I
      (GeneralizedIntervalArithmetic.HardwareSine.periodCandidates 0.0 2.0 (-2.0) 4.0 (-4.0)))
    (-1.0) 1.0 I

def sineSplitFineRaw (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun I => I.lo.isFinite && I.hi.isFinite && !(finiteLt I.hi I.lo))
    (GeneralizedIntervalArithmetic.HardwareSine.splitRun add multiply subtract
      acceptShift sineFineGlobal ⟨piBounds.lo,piBounds.lo⟩ piTail ⟨2.0,2.0⟩ ⟨-2.0,-2.0⟩ 0.0 40)
    (-1.0) 1.0 I

def sineSplitFine (I : Bounds Float) : IO (Option (Bounds Float)) :=
  GeneralizedIntervalArithmetic.HardwareHalving.refine sineSplit sineSplitFineRaw
    finiteLt chooseMin chooseMax I

def checkWith (op : Bounds Float → Bounds Float → IO (Option (Bounds Float))) (name : String) (a b : Bounds Float) (expected : Option (UInt64 × UInt64)) : IO Unit := do
  let result ← op a b
  let bits := result.map fun r => (r.lo.toBits, r.hi.toBits)
  if bits != expected then throw (IO.userError s!"{name}: unexpected bits {repr bits}")
  IO.println s!"PASS {name}: {repr bits}"

def check := checkWith add

def checkCosineQuadrants (one : Bounds Float) (tiny nan inf nextOne : Float) : IO Unit := do
  let cosCheck := checkWith (fun a _ => cosine a)
  cosCheck "cosine at zero" ⟨0.0,0.0⟩ one (some (0x3ff0000000000000,0x3ff0000000000000))
  cosCheck "cosine outside domain unknown" ⟨-1.0,nextOne⟩ one none
  cosCheck "cosine reversed unknown" ⟨1.0,-1.0⟩ one none
  cosCheck "cosine NaN unknown" ⟨nan,0.0⟩ one none
  let mut cosInputs : Array (Bounds Float) := #[⟨-1.0,1.0⟩,⟨-tiny,tiny⟩,⟨-0.5,0.75⟩]
  for k in [:33] do
    let x := k.toFloat / 16.0 - 1.0
    cosInputs := cosInputs.push ⟨x,x⟩
    if k < 32 then cosInputs := cosInputs.push ⟨x,x+0.0625⟩
  for a in cosInputs do
    let some r ← cosine a | throw (IO.userError "supported cosine failed")
    IO.println s!"COSINE {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  let qCheck := checkWith (fun a _ => sineQuadrants a)
  qCheck "quadrants outside domain unknown" ⟨-4.0,4.5⟩ one none
  qCheck "quadrants reversed unknown" ⟨4.0,-4.0⟩ one none
  qCheck "quadrants infinity unknown" ⟨-inf,inf⟩ one none
  qCheck "quadrants NaN unknown" ⟨nan,0.0⟩ one none
  let mut qInputs : Array (Bounds Float) := #[⟨-4.0,4.0⟩,⟨1.5,1.75⟩,⟨-1.75,-1.5⟩,
    ⟨-tiny,tiny⟩,⟨0.0,4.0⟩,⟨-4.0,0.0⟩]
  for k in [:65] do
    let x := k.toFloat / 8.0 - 4.0
    qInputs := qInputs.push ⟨x,x⟩
    if k < 64 then qInputs := qInputs.push ⟨x,x+0.125⟩
  for boundary in #[-3.75,-2.25,-0.75,0.75,2.25,3.75] do
    qInputs := qInputs.push ⟨boundary-0.0625,boundary+0.0625⟩
  for bits in #[0x3fe8000000000000,0x4002000000000000,0x400e000000000000] do
    let l := Float.ofBits (bits-1)
    let u := Float.ofBits (bits+1)
    qInputs := qInputs.push ⟨l,u⟩
    qInputs := qInputs.push ⟨-u,-l⟩
  qInputs := qInputs.push ⟨piBounds.lo/2.0,piBounds.hi/2.0⟩
  qInputs := qInputs.push ⟨-piBounds.hi/2.0,-piBounds.lo/2.0⟩
  for a in qInputs do
    let some r ← sineQuadrants a | throw (IO.userError "supported quadrant cover failed")
    IO.println s!"QUADRANTS {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  let failedCos ← GeneralizedIntervalArithmetic.HardwareCosine.run
    (fun _ => true) add subtract multiply (fun _ _ => pure none) chooseMin 0.0 1.0
    one one one one one
  unless failedCos.isNone do throw (IO.userError "cosine failure accepted")
  let failedCover ← GeneralizedIntervalArithmetic.HardwareQuadrants.run
    (fun _ => true) finiteLt chooseMin chooseMax (fun _ _ => pure none)
    (GeneralizedIntervalArithmetic.HardwareQuadrants.table markFloat) one
  unless failedCover.isNone do throw (IO.userError "cover lost a failed cell")
  let failedLater ← GeneralizedIntervalArithmetic.HardwareQuadrants.run
    (fun _ => true) finiteLt chooseMin chooseMax
    (fun c _ => if c.coefficient == 0.0 then pure (some one) else pure none)
    (GeneralizedIntervalArithmetic.HardwareQuadrants.table markFloat) ⟨0.0,4.0⟩
  unless failedLater.isNone do throw (IO.userError "later failed cell was discarded")
  IO.println "PASS cosine and quadrant failure controls"

def checkGlobal (one : Bounds Float) (nan inf : Float) : IO Unit := do
  let test := checkWith (fun a _ => sineGlobal a)
  test "global sine NaN unknown" ⟨nan,0.0⟩ one none
  test "global sine infinity unknown" ⟨-inf,inf⟩ one none
  test "global sine reversed unknown" ⟨2.0,1.0⟩ one none
  let huge := Float.ofBits 0x7fefffffffffffff
  let mut inputs : Array (Bounds Float) := #[⟨-huge,huge⟩,⟨huge,huge⟩,
    ⟨-huge,-huge⟩,⟨100.0,100.0⟩,⟨-20.0,20.0⟩,⟨0.0,7.0⟩,
    ⟨7.5,8.0⟩,⟨-8.0,-7.5⟩,⟨13.5,14.0⟩,⟨-14.0,-13.5⟩]
  for k in [:129] do
    let x := k.toFloat / 4.0 - 16.0
    inputs := inputs.push ⟨x,x⟩
    if k < 128 then inputs := inputs.push ⟨x,x+0.25⟩
  for I in inputs do
    let some O ← sineGlobal I | throw (IO.userError "finite global sine failed")
    IO.println s!"GLOBAL {I.lo.toBits} {I.hi.toBits} {O.lo.toBits} {O.hi.toBits}"
  let failed ← GeneralizedIntervalArithmetic.HardwareSine.globalFallback
    (fun _ => true) (fun _ => pure none) (-1.0) 1.0 one
  unless failed.map (fun O => (O.lo.toBits,O.hi.toBits)) ==
      some (0xbff0000000000000,0x3ff0000000000000) do
    throw (IO.userError "failed refinement did not return certified global bound")
  IO.println "PASS global fallback and unsupported controls"

def checkDyadic (one : Bounds Float) (nan inf : Float) : IO Unit := do
  let test := checkWith (fun a _ => sineDyadic a)
  test "dyadic NaN unknown" ⟨nan,0.0⟩ one none
  test "dyadic infinity unknown" ⟨0.0,inf⟩ one none
  test "dyadic reversed unknown" ⟨1.0,0.0⟩ one none
  let huge := Float.ofBits 0x7fefffffffffffff
  let mut inputs : Array (Bounds Float) := #[⟨huge,huge⟩,⟨-huge,huge⟩,
    ⟨1000000.0,1000000.0⟩,⟨-1000000.0,-1000000.0⟩,
    ⟨1000000.0,1000000.25⟩,⟨-1000000.25,-1000000.0⟩,
    ⟨0.0,1000000.0⟩,⟨10000000.0,10000000.0⟩]
  for k in [:65] do
    let x := k.toFloat * 32768.0 - 1048576.0
    inputs := inputs.push ⟨x,x⟩
    inputs := inputs.push ⟨x,x+0.25⟩
  for a in inputs do
    let some r ← sineDyadic a | throw (IO.userError "dyadic finite call failed")
    IO.println s!"DYADIC {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  IO.println "PASS dyadic reduction vectors"

def checkSplit (one : Bounds Float) (nan inf : Float) : IO Unit := do
  let test := checkWith (fun a _ => sineSplit a)
  test "split NaN unknown" ⟨nan,0.0⟩ one none
  test "split infinity unknown" ⟨0.0,inf⟩ one none
  test "split reversed unknown" ⟨1.0,0.0⟩ one none
  IO.println s!"PI_TAIL {piTail.lo.toBits} {piTail.hi.toBits}"
  let huge := Float.ofBits 0x7fefffffffffffff
  let mut inputs : Array (Bounds Float) := #[⟨huge,huge⟩,⟨-huge,huge⟩,
    ⟨1000000000000.0,1000000000000.0⟩,⟨-1000000000000.0,-1000000000000.0⟩,
    ⟨1000000000000.0,1000000000000.25⟩,⟨-1000000000000.25,-1000000000000.0⟩,
    ⟨0.0,1000000000000.0⟩,⟨1000000000000000.0,1000000000000000.0⟩]
  for k in [:65] do
    let x := k.toFloat * 34359738368.0 - 1099511627776.0
    inputs := inputs.push ⟨x,x⟩
    inputs := inputs.push ⟨x,x+0.25⟩
  for a in inputs do
    let some r ← sineSplit a | throw (IO.userError "split finite call failed")
    let some old ← sineUnsplit40 a | throw (IO.userError "unsplit comparison failed")
    IO.println s!"SPLIT {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits} {old.lo.toBits} {old.hi.toBits}"
  IO.println "PASS split reduction vectors"

def checkFine (one : Bounds Float) (nan inf : Float) : IO Unit := do
  let test := checkWith (fun a _ => sineSplitFine a)
  test "fine NaN unknown" ⟨nan,0.0⟩ one none
  test "fine infinity unknown" ⟨0.0,inf⟩ one none
  test "fine reversed unknown" ⟨1.0,0.0⟩ one none
  let huge := Float.ofBits 0x7fefffffffffffff
  let mut inputs : Array (Bounds Float) := #[⟨huge,huge⟩,⟨-huge,huge⟩,
    ⟨1000000000000.0,1000000000000.0⟩,⟨-1000000000000.0,-1000000000000.0⟩,
    ⟨1000000000000.0,1000000000000.25⟩,⟨-1000000000000.25,-1000000000000.0⟩,
    ⟨-0.75,0.75⟩,⟨1000000000000000.0,1000000000000000.0⟩]
  for k in [:65] do
    let x := k.toFloat * 34359738368.0 - 1099511627776.0
    inputs := inputs.push ⟨x,x⟩
    inputs := inputs.push ⟨x,x+0.25⟩
  for a in inputs do
    let some r ← sineSplitFine a | throw (IO.userError "fine finite call failed")
    let some old ← sineSplit a | throw (IO.userError "split comparison failed")
    IO.println s!"FINE {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits} {old.lo.toBits} {old.hi.toBits}"
  let failed ← GeneralizedIntervalArithmetic.HardwareHalving.run multiply subtract
    (fun _ _ => pure none) sineEndpoints cosine ⟨2.0,2.0⟩ one 3 one
  unless failed.isNone do throw (IO.userError "halving failure hidden")
  IO.println "PASS angle halving vectors and failure"

namespace AffineNative
open GeneralizedIntervalArithmetic.HardwareAffine

def valid (a : Bounds Float) : Bool :=
  a.lo.isFinite && a.hi.isFinite && decide (a.lo ≤ a.hi)

def validForm (a : Form Float) : Bool := valid a.atZero && valid a.atOne

def binary (op : Bounds Float → Bounds Float → IO (Option (Bounds Float)))
    (a b : Form Float) : IO (Option (Form Float)) := do
  unless validForm a && validForm b do return none
  combine op a b

def scalar (c : Float) (a : Form Float) : IO (Option (Form Float)) := do
  unless c.isFinite && validForm a do return none
  scale multiply ⟨c,c⟩ a

def bits (a : Form Float) : String :=
  s!"{a.atZero.lo.toBits} {a.atZero.hi.toBits} {a.atOne.lo.toBits} {a.atOne.hi.toBits}"

def check : IO Unit := do
  let forms : Array (Form Float) := #[
    ⟨⟨2,2⟩,⟨3,3⟩⟩, ⟨⟨1,1⟩,⟨2,2⟩⟩,
    ⟨⟨-3,-2⟩,⟨4,5⟩⟩, ⟨⟨0.1,0.2⟩,⟨-0.7,-0.6⟩⟩,
    ⟨⟨Float.ofBits 1,Float.ofBits 2⟩,⟨0,Float.ofBits 1⟩⟩,
    ⟨⟨1,Float.ofBits 0x3ff0000000000001⟩,⟨2,2⟩⟩]
  for a in forms do
    for b in forms do
      for (name,op) in [("add",add),("sub",subtract)] do
        let some o ← binary op a b | throw (IO.userError "affine finite operation failed")
        let h := hull chooseMin chooseMax o
        IO.println s!"AFFINE {name} {bits a} {bits b} {bits o} {h.lo.toBits} {h.hi.toBits}"
    for c in #[-2.0,0.0,0.1,1.0,Float.ofBits 1] do
      let some o ← scalar c a | throw (IO.userError "affine scalar failed")
      let h := hull chooseMin chooseMax o
      IO.println s!"AFFINE scale {bits a} {c.toBits} {c.toBits} {c.toBits} {c.toBits} {bits o} {h.lo.toBits} {h.hi.toBits}"
  let a : Form Float := ⟨⟨2,2⟩,⟨3,3⟩⟩
  let b : Form Float := ⟨⟨1,1⟩,⟨2,2⟩⟩
  let some o ← binary subtract a b | throw (IO.userError "cancellation failed")
  let h := hull chooseMin chooseMax o
  let some ordinary ← subtract (hull chooseMin chooseMax a) (hull chooseMin chooseMax b)
    | throw (IO.userError "ordinary subtraction failed")
  unless h.lo == 1 && h.hi == 1 && ordinary.lo == 0 && ordinary.hi == 2 do
    throw (IO.userError "shared cancellation regression")
  let some rounded ← binary add b ⟨⟨Float.ofBits 0x3ca0000000000000,Float.ofBits 0x3ca0000000000000⟩,⟨0,0⟩⟩
    | throw (IO.userError "rounding test failed")
  let some uncertain ← binary subtract rounded rounded | throw (IO.userError "uncertainty test failed")
  unless uncertain.atZero.lo < 0 && 0 < uncertain.atZero.hi do
    throw (IO.userError "rounding uncertainty was erased")
  let huge := Float.ofBits 0x7fefffffffffffff
  let overflow : Form Float := ⟨⟨1,1⟩,⟨huge,huge⟩⟩
  unless (← binary add overflow overflow).isNone && (← scalar 2 overflow).isNone do
    throw (IO.userError "second endpoint overflow accepted")
  for bad in #[⟨⟨2,1⟩,⟨0,0⟩⟩, ⟨⟨0,0⟩,⟨Float.ofBits 0x7ff0000000000000,0⟩⟩,
      ⟨⟨Float.ofBits 0x7ff8000000000000,0⟩,⟨0,0⟩⟩] do
    unless (← binary add bad a).isNone && (← scalar 1 bad).isNone do
      throw (IO.userError "invalid affine input accepted")
  unless (← scalar (Float.ofBits 0x7ff0000000000000) a).isNone do
    throw (IO.userError "nonfinite scalar accepted")
  IO.println "Affine cancellation, uncertainty, invalid inputs and overflow controls passed"
/-- A composable form, not merely its hull. Invalid inputs or failed
intermediates conservatively return unknown. -/
def productForm (a b : Form Float) : IO (Option (Form Float)) := do
  unless validForm a && validForm b do return none
  product subtract multiply ⟨0.0,0.25⟩ a b

def checkProduct : IO Unit := do
  let forms : Array (Form Float) := #[
    ⟨⟨0,0⟩,⟨1,1⟩⟩, ⟨⟨1,1⟩,⟨0,0⟩⟩,
    ⟨⟨-1,-1⟩,⟨1,1⟩⟩, ⟨⟨-3,-2⟩,⟨4,5⟩⟩,
    ⟨⟨0.1,0.2⟩,⟨-0.7,-0.6⟩⟩,
    ⟨⟨Float.ofBits 1,Float.ofBits 2⟩,⟨0,Float.ofBits 1⟩⟩,
    ⟨⟨1,Float.ofBits 0x3ff0000000000001⟩,⟨2,2⟩⟩,
    ⟨⟨-0.25,0.25⟩,⟨0.75,1.25⟩⟩]
  let third : Form Float := ⟨⟨1,1⟩,⟨2,2⟩⟩
  for a in forms do
    for b in forms do
      let some o ← productForm a b | throw (IO.userError "affine product unexpectedly failed")
      let some chained ← productForm o third | throw (IO.userError "affine product composition failed")
      let h := hull chooseMin chooseMax o
      let some ordinary ← multiply (hull chooseMin chooseMax a) (hull chooseMin chooseMax b)
        | throw (IO.userError "ordinary product failed")
      IO.println s!"AFFINE_PRODUCT {bits a} {bits b} {bits o} {h.lo.toBits} {h.hi.toBits} {ordinary.lo.toBits} {ordinary.hi.toBits} {bits chained}"
  let t : Form Float := ⟨⟨0,0⟩,⟨1,1⟩⟩
  let oneMinusT : Form Float := ⟨⟨1,1⟩,⟨0,0⟩⟩
  let some tight ← productForm t oneMinusT | throw (IO.userError "bubble product failed")
  let h := hull chooseMin chooseMax tight
  unless h.lo == 0 && h.hi == 0.25 do throw (IO.userError "bubble tightening lost")
  let huge := Float.ofBits 0x7fefffffffffffff
  let extreme : Form Float := ⟨⟨-huge,-huge⟩,⟨huge,huge⟩⟩
  let zero : Form Float := ⟨⟨0,0⟩,⟨0,0⟩⟩
  unless (← productForm extreme extreme).isNone && (← productForm extreme zero).isNone do
    throw (IO.userError "product or slope overflow accepted")
  for bad in #[⟨⟨2,1⟩,⟨0,0⟩⟩, ⟨⟨0,0⟩,⟨Float.ofBits 0x7ff0000000000000,0⟩⟩,
      ⟨⟨Float.ofBits 0x7ff8000000000000,0⟩,⟨0,0⟩⟩] do
    unless (← productForm bad t).isNone && (← productForm t bad).isNone do
      throw (IO.userError "invalid product input accepted")
  -- Inject a failure at each of the eight interval operations, including the last.
  for failure in [:8] do
    let counter ← IO.mkRef (0 : Nat)
    let gate := fun (op : Bounds Float → Bounds Float → IO (Option (Bounds Float))) a b => do
      let n ← counter.get
      counter.set (n+1)
      if n == failure then return none
      op a b
    let out ← product (gate subtract) (gate multiply) ⟨0,0.25⟩ t oneMinusT
    unless out.isNone && (← counter.get) == failure+1 do
      throw (IO.userError "product failure did not short circuit")
  IO.println "PASS affine product: bubble width 0.25 versus ordinary 1; eight failure stages, overflow and invalid controls"

end AffineNative

namespace EvaluatorNative
open GeneralizedIntervalArithmetic.HardwareEvaluator
open GeneralizedIntervalArithmetic.HardwareAffine

def constant (c : Float) : IO (Option (Bounds Float)) :=
  pure (if c.isFinite then some ⟨c,c⟩ else none)

def constantForm (c : Float) : IO (Option (Form Float)) := do
  let some I ← constant c | return none
  return some ⟨I,I⟩

def ordinary (I : Bounds Float) (e : Polynomial Float) : IO (Option (Bounds Float)) :=
  eval constant (if AffineNative.valid I then some I else none) add subtract multiply e

def affine (I : Bounds Float) (e : Polynomial Float) : IO (Option (Form Float)) :=
  affineEval constantForm (if AffineNative.valid I then some (seed I) else none)
    add subtract multiply ⟨0,0.25⟩ e

def combined (I : Bounds Float) (e : Polynomial Float) : IO (Result Float) :=
  run (ordinary I) (affine I) finiteLt chooseMin chooseMax e

def showBounds : Option (Bounds Float) → String
  | none => "none"
  | some a => s!"{a.lo.toBits}:{a.hi.toBits}"

def showResult : Result Float → String
  | .unknown => "unknown"
  | .conflict => "conflict"
  | .bound a => showBounds (some a)

def expressions : Array (Polynomial Float) := Id.run do
  let x : Polynomial Float := .var
  let one : Polynomial Float := .const 1
  let huge : Polynomial Float := .const (Float.ofBits 0x7fefffffffffffff)
  let bubble := Polynomial.mul x (.sub one x)
  return #[bubble, .mul x x, .sub x x, .mul bubble (.add one x),
    .mul (.add x one) (.sub x one), .mul x (.const 0),
    .sub (.mul x x) (.mul x x), .add x (.const (Float.ofBits 0x3ca0000000000000)),
    .mul huge huge, .mul (.sub x x) huge, .const (Float.ofBits 0x7ff8000000000000)]

def check : IO Unit := do
  let huge := Float.ofBits 0x7fefffffffffffff
  let inputs : Array (Bounds Float) := #[⟨0,1⟩,⟨-1,1⟩,⟨1,2⟩,⟨0.1,0.2⟩,
    ⟨Float.ofBits 1,Float.ofBits 2⟩,⟨-huge,huge⟩]
  for i in [:expressions.size] do
    let e := expressions[i]!
    for I in inputs do
      let o ← ordinary I e
      let a ← affine I e
      let r ← combined I e
      IO.println s!"DUAL {i} {I.lo.toBits} {I.hi.toBits} {showBounds o} {showBounds (a.map (hull chooseMin chooseMax))} {showResult r}"
      match r,o with
      | .bound b,some old =>
        unless old.lo ≤ b.lo && b.hi ≤ old.hi do throw (IO.userError "ordinary result widened")
      | .conflict,_ => throw (IO.userError "sound tracks contradicted")
      | .unknown,some _ => throw (IO.userError "ordinary result lost")
      | _,_ => pure ()
  for bad in #[⟨2,1⟩,⟨0,Float.ofBits 0x7ff0000000000000⟩,⟨Float.ofBits 0x7ff8000000000000,0⟩] do
    match ← combined bad .var with
    | .unknown => pure ()
    | _ => throw (IO.userError "invalid variable input accepted")
  -- This synthetic disagreement is not sent through sound arithmetic contracts.
  match merge finiteLt chooseMin chooseMax (some ⟨0.0,1.0⟩) (some ⟨2.0,3.0⟩) with
  | .conflict => pure ()
  | _ => throw (IO.userError "contradiction masked by fallback")
  IO.println "PASS dual evaluator availability, non-widening, malformed variable and contradiction controls"
  -- Same ASTs/input and compiled adapter, 100 warmups then five alternating
  -- paired runs of 1000 evaluations. No output occurs in a timed loop.
  for index in [0,1,3] do
    let e := expressions[index]!
    let I : Bounds Float := ⟨0,1⟩
    for _ in [:100] do
      let _ ← ordinary I e
      let _ ← combined I e
    for trial in [:5] do
      let plain : IO Nat := do
        let start ← IO.monoNanosNow
        for _ in [:1000] do
          let some _ ← ordinary I e | throw (IO.userError "benchmark ordinary failed")
        return (← IO.monoNanosNow)-start
      let dual : IO Nat := do
        let start ← IO.monoNanosNow
        for _ in [:1000] do
          match ← combined I e with
          | .bound _ => pure ()
          | _ => throw (IO.userError "benchmark combined failed")
        return (← IO.monoNanosNow)-start
      let (p,d) ← if trial % 2 == 0 then do
        let p ← plain
        let d ← dual
        pure (p,d)
        else do
          let d ← dual
          let p ← plain
          pure (p,d)
      IO.println s!"DUAL_TIME {index} {trial} 1000 {p} {d}"
end EvaluatorNative

namespace QuotientNative
open GeneralizedIntervalArithmetic.HardwareEvaluator
open GeneralizedIntervalArithmetic.HardwareQuotient

def leaf (I : Bounds Float) (p : Polynomial Float) : IO (Tracks Float) := do
  let O ← EvaluatorNative.ordinary I p
  let A ← EvaluatorNative.affine I p
  return polynomialTracks finiteLt chooseMin chooseMax O A

def operation : Operation → Bounds Float → Bounds Float → IO (Option (Bounds Float))
  | .add => add
  | .sub => subtract
  | .mul => multiply
  | .div => divide

def evaluate (I : Bounds Float) (e : Expression Float) : IO (Tracks Float) :=
  eval (leaf I) operation finiteLt chooseMin chooseMax e

def expressions : Array (Expression Float) := Id.run do
  let x : Polynomial Float := .var
  let one : Expression Float := .polynomial (.const 1)
  let zero : Expression Float := .polynomial (.const 0)
  let den : Expression Float := .polynomial (.sub (.const 0.5) (.mul x (.sub (.const 1) x)))
  let safe := Expression.binary .div one den
  let pole := Expression.binary .div one (.polynomial (.sub (.const 0.5) x))
  return #[safe,pole,.binary .div one (.binary .sub zero den),
    .binary .add safe one,.binary .div one safe,.binary .sub safe safe,
    .binary .mul safe den,.binary .div one (.polynomial x),
    .binary .div zero zero,
    .binary .div (.polynomial (.const (Float.ofBits 0x7fefffffffffffff)))
      (.polynomial (.const (Float.ofBits 1))),
    .binary .div (.polynomial (.mul x (.const 0))) one,
    .binary .div (.polynomial (.sub x x)) one]

def check : IO Unit := do
  let huge := Float.ofBits 0x7fefffffffffffff
  let inputs : Array (Bounds Float) := #[⟨0,1⟩,⟨0,0⟩,⟨0.5,0.5⟩,⟨1,1⟩,
    ⟨0,0.5⟩,⟨-1,0⟩,⟨-huge,huge⟩]
  for i in [:expressions.size] do
    for I in inputs do
      let out ← evaluate I expressions[i]!
      IO.println s!"QUOTIENT {i} {I.lo.toBits} {I.hi.toBits} {EvaluatorNative.showBounds out.ordinary} {EvaluatorNative.showResult out.refined}"
      match out.refined,out.ordinary with
      | .conflict,_ => throw (IO.userError "certified quotient tracks conflicted")
      | .unknown,some _ => throw (IO.userError "ordinary quotient lost")
      | .bound R,some O =>
        unless O.lo ≤ R.lo && R.hi ≤ O.hi do throw (IO.userError "ordinary quotient widened")
      | _,_ => pure ()
  let accepted ← evaluate ⟨0,1⟩ expressions[0]!
  unless accepted.ordinary.isNone do throw (IO.userError "naive denominator unexpectedly certified")
  match accepted.refined with
  | .bound R => unless R.lo == 2 && R.hi == 4 do throw (IO.userError "acceptance range mismatch")
  | _ => throw (IO.userError "safe quotient not certified")
  let pole ← evaluate ⟨0,1⟩ expressions[1]!
  match pole.refined with
  | .unknown => pure ()
  | _ => throw (IO.userError "pole classified as defined")
  let conflicted : Tracks Float := ⟨some ⟨1,1⟩,.conflict⟩
  let good : Tracks Float := ⟨some ⟨1,1⟩,.bound ⟨1,1⟩⟩
  let c ← step divide finiteLt chooseMin chooseMax conflicted good
  match c.refined with
  | .conflict => pure ()
  | _ => throw (IO.userError "child conflict masked by ordinary quotient")
  let badOp := fun (I _ : Bounds Float) =>
    pure (some (if I.lo == 0 then ⟨0.0,0.0⟩ else ⟨2.0,2.0⟩))
  let c ← step badOp finiteLt chooseMin chooseMax
    ⟨some ⟨0,2⟩,.bound ⟨1,1⟩⟩ good
  match c.refined with
  | .conflict => pure ()
  | _ => throw (IO.userError "contradictory quotient outputs masked")
  IO.println "PASS guarded quotient acceptance [2,4], pole unknown, non-widening and conflict propagation"
end QuotientNative

def checkExisting : IO Unit := do
  EvaluatorNative.check
  AffineNative.check
  AffineNative.checkProduct
  let one : Bounds Float := ⟨1.0, 1.0⟩
  -- 2^-53: halfway between 1 and its next binary64 neighbor when added to 1.
  let half := Float.ofBits 0x3ca0000000000000
  check "halfway positive" one ⟨half, half⟩ (some (0x3ff0000000000000, 0x3ff0000000000001))
  check "halfway negative" ⟨-1.0, -1.0⟩ ⟨-half, -half⟩ (some (0xbff0000000000001, 0xbff0000000000000))
  check "interval corners" ⟨1.0, 2.0⟩ ⟨3.0, 4.0⟩ (some (0x4010000000000000, 0x4018000000000000))
  let tiny := Float.ofBits 1
  check "subnormal addition" ⟨tiny, tiny⟩ ⟨tiny, tiny⟩ (some (2, 2))
  check "signed cancellation" one ⟨-1.0, -1.0⟩ (some (0x8000000000000000, 0))
  let largest := Float.ofBits 0x7fefffffffffffff
  check "overflow unknown" ⟨largest, largest⟩ ⟨largest, largest⟩ none
  let inf := Float.ofBits 0x7ff0000000000000
  check "infinity unknown" ⟨inf, inf⟩ one none
  let nan := Float.ofBits 0x7ff8000000000000
  check "NaN unknown" ⟨nan, nan⟩ one none
  let sub := checkWith subtract
  sub "sub crossed corners" ⟨1.0, 2.0⟩ ⟨3.0, 4.0⟩ (some (0xc008000000000000, 0xbff0000000000000))
  sub "sub halfway positive" one ⟨-half, -half⟩ (some (0x3ff0000000000000, 0x3ff0000000000001))
  sub "sub halfway negative" ⟨-1.0, -1.0⟩ ⟨half, half⟩ (some (0xbff0000000000001, 0xbff0000000000000))
  let quarter := Float.ofBits 0x3c90000000000000
  sub "sub midpoint below one" one ⟨quarter, quarter⟩ (some (0x3fefffffffffffff, 0x3ff0000000000000))
  let twiceTiny := Float.ofBits 2
  sub "sub subnormal" ⟨twiceTiny, twiceTiny⟩ ⟨tiny, tiny⟩ (some (1, 1))
  sub "sub cancellation" one one (some (0x8000000000000000, 0))
  sub "sub overflow unknown" ⟨largest, largest⟩ ⟨-largest, -largest⟩ none
  sub "sub infinity unknown" one ⟨inf, inf⟩ none
  sub "sub NaN unknown" one ⟨nan, nan⟩ none
  let products ← cornerProducts ⟨-2.0, 3.0⟩ ⟨-4.0, 5.0⟩
  let productBits := products.map fun p => p.map fun q => (q.1.toBits, q.2.toBits)
  let expected : Array (Option (UInt64 × UInt64)) := #[
    some (0x4020000000000000, 0x4020000000000000),
    some (0xc024000000000000, 0xc024000000000000),
    some (0xc028000000000000, 0xc028000000000000),
    some (0x402e000000000000, 0x402e000000000000)]
  if productBits != expected then throw (IO.userError "corner product bits differ")
  IO.println "PASS four hardware corner products (8, -10, -12, 15)"
  let sourceProducts ← cornerProducts ⟨-2.0, 3.0⟩ ⟨5.0, 7.0⟩
  let sourceBits := sourceProducts.map fun p => p.map fun q => (q.1.toBits, q.2.toBits)
  let sourceExpected : Array (Option (UInt64 × UInt64)) := #[
    some (0xc024000000000000, 0xc024000000000000),
    some (0xc02c000000000000, 0xc02c000000000000),
    some (0x402e000000000000, 0x402e000000000000),
    some (0x4035000000000000, 0x4035000000000000)]
  if sourceBits != sourceExpected then throw (IO.userError "thesis corner product bits differ")
  IO.println "PASS thesis corner products (-10, -14, 15, 21)"
  let mulCheck := checkWith multiply
  let nextOne := Float.ofBits 0x3ff0000000000001
  mulCheck "mul rounded point" ⟨nextOne, nextOne⟩ ⟨nextOne, nextOne⟩ (some (0x3ff0000000000002, 0x3ff0000000000003))
  mulCheck "mul positive underflow" ⟨tiny, tiny⟩ ⟨0.5, 0.5⟩ (some (0, 1))
  mulCheck "mul negative underflow" ⟨-tiny, -tiny⟩ ⟨0.5, 0.5⟩ (some (0x8000000000000001, 0x8000000000000000))
  mulCheck "mul overflow unknown" ⟨largest, largest⟩ ⟨2.0, 2.0⟩ none
  mulCheck "mul zero infinity unknown" ⟨0.0, 0.0⟩ ⟨inf, inf⟩ none
  mulCheck "mul mixed sign interval" ⟨-2.0, 3.0⟩ ⟨-4.0, 5.0⟩ (some (0xc028000000000000, 0x402e000000000000))
  mulCheck "mul thesis interval" ⟨-2.0, 3.0⟩ ⟨5.0, 7.0⟩ (some (0xc02c000000000000, 0x4035000000000000))
  mulCheck "mul negative intervals" ⟨-3.0, -2.0⟩ ⟨-5.0, -4.0⟩ (some (0x4020000000000000, 0x402e000000000000))
  mulCheck "mul one failed corner unknown" ⟨1.0, largest⟩ ⟨1.0, 2.0⟩ none
  let divCheck := checkWith divide
  divCheck "div positive denominator" ⟨-2.0, 3.0⟩ ⟨1.0, 2.0⟩ (some (0xc000000000000000, 0x4008000000000000))
  divCheck "div negative denominator" ⟨-2.0, 3.0⟩ ⟨-2.0, -1.0⟩ (some (0xc008000000000000, 0x4000000000000000))
  divCheck "div third rounding" one ⟨3.0, 3.0⟩ (some (0x3fd5555555555555, 0x3fd5555555555556))
  divCheck "div crossing zero unknown" one ⟨-1.0, 1.0⟩ none
  divCheck "div touching zero unknown" one ⟨0.0, 1.0⟩ none
  divCheck "div signed zero unknown" one ⟨-0.0, 0.0⟩ none
  divCheck "div positive underflow" ⟨tiny, tiny⟩ ⟨2.0, 2.0⟩ (some (0, 1))
  divCheck "div negative underflow" ⟨-tiny, -tiny⟩ ⟨2.0, 2.0⟩ (some (0x8000000000000001, 0x8000000000000000))
  divCheck "div overflow unknown" ⟨largest, largest⟩ ⟨0.5, 1.0⟩ none
  divCheck "div infinite denominator unknown" one ⟨1.0, inf⟩ none
  divCheck "div NaN numerator unknown" ⟨nan, nan⟩ one none
  let sqrtCheck := checkWith (fun a _ => squareRoot a)
  sqrtCheck "sqrt nonnegative interval" ⟨1.0, 4.0⟩ one (some (0x3ff0000000000000, 0x4000000000000000))
  sqrtCheck "sqrt irrational rounding" ⟨2.0, 2.0⟩ one (some (0x3ff6a09e667f3bcc, 0x3ff6a09e667f3bcd))
  sqrtCheck "sqrt mixed domain" ⟨-1.0, 4.0⟩ one (some (0, 0x4000000000000000))
  sqrtCheck "sqrt negative to zero" ⟨-1.0, 0.0⟩ one (some (0, 0))
  sqrtCheck "sqrt negative unknown" ⟨-4.0, -1.0⟩ one none
  sqrtCheck "sqrt signed zero" ⟨-0.0, 0.0⟩ one (some (0, 0))
  sqrtCheck "sqrt smallest subnormal" ⟨tiny, tiny⟩ one (some (0x1e60000000000000, 0x1e60000000000000))
  sqrtCheck "sqrt largest finite" ⟨largest, largest⟩ one (some (0x5fefffffffffffff, 0x5ff0000000000000))
  sqrtCheck "sqrt infinity unknown" ⟨1.0, inf⟩ one none
  sqrtCheck "sqrt negative infinity unknown" ⟨-inf, 4.0⟩ one none
  sqrtCheck "sqrt NaN lower unknown" ⟨nan, 4.0⟩ one none
  sqrtCheck "sqrt NaN upper unknown" ⟨0.0, nan⟩ one none
  sqrtCheck "sqrt reversed unknown" ⟨4.0, 1.0⟩ one none
  let badRoot ← directedSqrt (-1.0)
  unless badRoot.isNone do throw (IO.userError "negative primitive sqrt accepted")
  IO.println "PASS negative primitive sqrt rejected"
  let sineCheck := checkWith (fun a _ => sine a)
  sineCheck "sine negative input unknown" ⟨-0.1, 0.5⟩ one none
  sineCheck "sine above one unknown" ⟨0.5, nextOne⟩ one none
  sineCheck "sine reversed unknown" ⟨1.0, 0.0⟩ one none
  sineCheck "sine infinity unknown" ⟨0.0, inf⟩ one none
  sineCheck "sine NaN unknown" ⟨nan, 1.0⟩ one none
  sineCheck "sine NaN upper unknown" ⟨0.0, nan⟩ one none
  let failedSine ← GeneralizedIntervalArithmetic.HardwareSine.run
    (fun _ => true) add subtract multiply (fun _ _ => pure none)
    0.0 ⟨6.0, 6.0⟩ ⟨120.0, 120.0⟩ ⟨5040.0, 5040.0⟩ one
  unless failedSine.isNone do throw (IO.userError "sine primitive failure accepted")
  IO.println "PASS sine failed division remains unknown"
  -- Exact binary grids and underflow controls; independent rational checker reads
  -- these observed bit patterns without trusting a library sine implementation.
  let mut inputs : Array (Bounds Float) := #[⟨0.0, 0.0⟩, ⟨-0.0, 0.0⟩,
    ⟨tiny, tiny⟩, ⟨0.0, tiny⟩, ⟨0.0, 1.0⟩, ⟨0.25, 0.75⟩]
  for k in [:17] do
    let x := k.toFloat / 16.0
    inputs := inputs.push ⟨x, x⟩
    if k < 16 then inputs := inputs.push ⟨x, (k+1).toFloat / 16.0⟩
  for a in inputs do
    let some r ← sine a | throw (IO.userError "supported sine returned unknown")
    IO.println s!"SINE {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  IO.println "PASS sine supported native vectors"
  let endpointCheck := checkWith (fun a _ => sineEndpoints a)
  endpointCheck "sine endpoints below minus one unknown" ⟨-nextOne, 0.0⟩ one none
  endpointCheck "sine endpoints above one unknown" ⟨0.0, nextOne⟩ one none
  endpointCheck "sine endpoints reversed unknown" ⟨0.5, -0.5⟩ one none
  endpointCheck "sine endpoints infinity unknown" ⟨-inf, 1.0⟩ one none
  endpointCheck "sine endpoints NaN lower unknown" ⟨nan, 1.0⟩ one none
  endpointCheck "sine endpoints NaN upper unknown" ⟨-1.0, nan⟩ one none
  let failedReflection ← GeneralizedIntervalArithmetic.HardwareSine.signedPoint
    finiteLt 0.0 (fun _ _ => pure none) sine (-1.0)
  unless failedReflection.isNone do throw (IO.userError "failed reflection accepted")
  let failedPositive ← GeneralizedIntervalArithmetic.HardwareSine.signedPoint
    finiteLt 0.0 subtract (fun _ => pure none) (-1.0)
  unless failedPositive.isNone do throw (IO.userError "failed positive evaluator accepted")
  let failedUpper ← GeneralizedIntervalArithmetic.HardwareSine.endpoints
    (fun _ => true) (fun x => if finiteLt x 0.5 then pure (some (⟨0.0, 0.0⟩ : Bounds Float))
      else pure none) (⟨0.0, 1.0⟩ : Bounds Float)
  unless failedUpper.isNone do throw (IO.userError "failed upper endpoint accepted")
  IO.println "PASS sine endpoint reflection, positive and upper failure propagation"
  let mut signedInputs : Array (Bounds Float) := #[⟨-0.0, 0.0⟩, ⟨-tiny, tiny⟩,
    ⟨-tiny, -tiny⟩, ⟨0.0, tiny⟩, ⟨-1.0, 1.0⟩, ⟨-0.75, -0.25⟩,
    ⟨-0.5, 0.75⟩, ⟨0.0, 1.0⟩]
  for k in [:33] do
    let x := k.toFloat / 16.0 - 1.0
    signedInputs := signedInputs.push ⟨x, x⟩
    if k < 32 then signedInputs := signedInputs.push ⟨x, (k+1).toFloat / 16.0 - 1.0⟩
  for a in signedInputs do
    let some r ← sineEndpoints a | throw (IO.userError "supported endpoints returned unknown")
    IO.println s!"SINE_ENDPOINTS {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  IO.println "PASS sine monotone/symmetric native vectors"
  IO.println s!"PI_BOUNDS {piBounds.lo.toBits} {piBounds.hi.toBits}"
  let reducedCheck := checkWith (fun a _ => sineReduced a)
  reducedCheck "reduction near extremum unknown" ⟨1.5, 1.5⟩ one none
  reducedCheck "reduction crosses periods unknown" ⟨0.0, 7.0⟩ one none
  reducedCheck "reduction exhausted unknown" ⟨100.0, 100.0⟩ one none
  reducedCheck "reduction huge finite unknown" ⟨largest, largest⟩ one none
  reducedCheck "reduction infinity unknown" ⟨-inf, inf⟩ one none
  reducedCheck "reduction NaN unknown" ⟨nan, 0.0⟩ one none
  reducedCheck "reduction reversed unknown" ⟨7.0, 6.0⟩ one none
  let failedReduction ← GeneralizedIntervalArithmetic.HardwareSine.searchPeriods
    (fun _ _ => pure none) subtract sineEndpoints piBounds one
    (GeneralizedIntervalArithmetic.HardwareSine.periodCandidates 0.0 2.0 (-2.0) 4.0 (-4.0))
  unless failedReduction.isNone do throw (IO.userError "failed period multiplication accepted")
  IO.println "PASS failed period search remains unknown"
  let mut reducedInputs : Array (Bounds Float) := #[⟨0.0, 0.0⟩, ⟨-1.0, 1.0⟩,
    ⟨-tiny, tiny⟩, ⟨6.0, 6.5⟩, ⟨-6.5, -6.0⟩, ⟨12.25, 12.75⟩, ⟨-12.75, -12.25⟩]
  for center in #[0.0, 6.25, -6.25, 12.5, -12.5] do
    for k in [:9] do
      let x := center + k.toFloat / 8.0 - 0.5
      reducedInputs := reducedInputs.push ⟨x, x⟩
      if k < 8 then reducedInputs := reducedInputs.push ⟨x, x + 0.125⟩
  for a in reducedInputs do
    let some r ← sineReduced a | throw (IO.userError "supported reduction returned unknown")
    IO.println s!"SINE_REDUCED {a.lo.toBits} {a.hi.toBits} {r.lo.toBits} {r.hi.toBits}"
  IO.println "PASS finite whole-period sine reduction vectors"
  checkCosineQuadrants one tiny nan inf nextOne
  checkGlobal one nan inf
  checkDyadic one nan inf
  checkSplit one nan inf
  checkFine one nan inf
  unless (← roundingRestored) do throw (IO.userError "environment restoration failed")
  IO.println "PASS environment restoration"

namespace DotNative
open GeneralizedIntervalArithmetic

/-- Native endpoint validation; conditional soundness still requires decoded
input witnesses. No native Float/Word correspondence is asserted in Lean. -/
def valid (a : Bounds Float) : Bool :=
  a.lo.isFinite && a.hi.isFinite && decide (a.lo ≤ a.hi)

def dot (I J : Fin n → Bounds Float) : IO (Option (Bounds Float)) :=
  DirectedDotProductProgram.run add
    (fun a b => if valid a && valid b then multiply a b else pure none) 0.0 I J

@[extern "gia_dot_environment_begin"]
def environmentBegin (_mode : UInt32) : IO Bool :=
  throw (IO.userError "dot environment harness not linked")
@[extern "gia_dot_environment_end"]
def environmentEnd : IO Bool := throw (IO.userError "dot environment harness not linked")

@[extern "gia_dot_denormal_changed"]
def denormalChanged : IO Bool := throw (IO.userError "dot environment harness not linked")

/-- Same public dot traversal with traced interval operations for qualification.
The trace counts interval multiply/add requests, not individual rounded instructions. -/
def traced (I J : Fin n → Bounds Float) : IO (Option (Bounds Float) × String) := do
  let trace ← IO.mkRef ""
  let a := fun x y => do
    trace.modify (· ++ "A")
    add x y
  let m := fun x y => do
    trace.modify (· ++ "M")
    if valid x && valid y then multiply x y else pure none
  let result ← DirectedDotProductProgram.run a m 0.0 I J
  return (result, ← trace.get)

def parseWord (s : String) : IO Float := do
  let some w := s.toNat? | throw (IO.userError "expected raw word")
  unless w < 2^64 do throw (IO.userError "oversized raw word")
  return Float.ofBits (UInt64.ofNat w)

/-- Line protocol: caller mode followed by groups of four raw endpoint words.
Length is inferred from complete groups; mismatches are rejected before execution. -/
def serve : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let fields := (line.trim.splitOn " ").filter (· != "")
    let mode :: words := fields | throw (IO.userError "missing caller mode")
    let some mode := mode.toNat? | throw (IO.userError "invalid caller mode")
    unless mode < 4 && words.length % 4 == 0 do throw (IO.userError "invalid dot request")
    let mut pairs : Array (Bounds Float × Bounds Float) := #[]
    let mut rest := words
    while !rest.isEmpty do
      let a :: b :: c :: d :: tail := rest | throw (IO.userError "incomplete endpoints")
      pairs := pairs.push (⟨← parseWord a, ← parseWord b⟩, ⟨← parseWord c, ← parseWord d⟩)
      rest := tail
    unless (← environmentBegin (UInt32.ofNat mode)) do throw (IO.userError "cannot set caller environment")
    let (result,trace) ← traced (fun i : Fin pairs.size => (pairs[i]).1)
      (fun i : Fin pairs.size => (pairs[i]).2)
    let restored ← environmentEnd
    let denormal ← denormalChanged
    unless restored do throw (IO.userError "dot caller environment changed")
    -- Exercise the uninstrumented entry point too, with identical input words.
    let plain ← dot (fun i : Fin pairs.size => (pairs[i]).1) (fun i : Fin pairs.size => (pairs[i]).2)
    unless result.map (fun b => (b.lo.toBits,b.hi.toBits)) ==
        plain.map (fun b => (b.lo.toBits,b.hi.toBits)) do
      throw (IO.userError "traced dot disagrees with entry point")
    let rendered := match result with
      | none => "none"
      | some b => s!"{b.lo.toBits}:{b.hi.toBits}"
    output.putStrLn s!"DOT {rendered} {if trace.isEmpty then "empty" else trace} restored {if denormal then "denormal" else "clean"}"

end DotNative

namespace ReluNative
open GeneralizedIntervalArithmetic

private def validLayer {n h : Nat} (W : Fin h → Fin n → Float) (b : Fin h → Float) :
    Bool := Id.run do
  for j in List.finRange h do
    unless (b j).isFinite do return false
    for i in List.finRange n do
      unless (W j i).isFinite do return false
  return true

private def validParams {n h : Nat}
    (W : Fin h → Fin n → Float) (b V : Fin h → Float) (c : Float) : Bool :=
  c.isFinite && validLayer W b && (List.finRange h).all (fun j => (V j).isFinite)

private def validBox {n : Nat} (X : Fin n → Bounds Float) : Bool :=
  (List.finRange n).all (fun i => DotNative.valid (X i))

private def point (w : Float) : Bounds Float := ⟨w,w⟩

/-- Fixed binary64 parameters and an input box. Nonfinite data, reversed inputs,
and any uncertain arithmetic operation return none. -/
def forward {n h : Nat}
    (W : Fin h → Fin n → Float) (b V : Fin h → Float)
    (c : Float) (X : Fin n → Bounds Float) : IO (Option (Bounds Float)) := do
  unless validParams W b V c && validBox X do return none
  DirectedReluProgram.run add multiply chooseMax 0.0
    (fun j i => point (W j i)) (fun j => point (b j)) (fun j => point (V j))
    (point c) X

/-- One training example. Each row supplies dW, db and dv, followed by dc. -/
private def backpropSample {n h : Nat}
    (W : Fin h → Fin n → Float) (b V : Fin h → Float)
    (c : Float) (X : Fin n → Bounds Float) (t : Float) :
    IO (Option ((Fin h → DirectedBackpropProgram.Row Float n) × Bounds Float)) := do
  unless t.isFinite && validBox X do return none
  ExactSignProgram.run add multiply subtract chooseMax finiteLt 0.0
    (fun a => a.toBits.toNat) W b V c X t

def backprop {n h : Nat}
    (W : Fin h → Fin n → Float) (b V : Fin h → Float)
    (c : Float) (X : Fin n → Bounds Float) (t : Float) :
    IO (Option (DirectedBatchProgram.Grad Float n h)) := do
  unless validParams W b V c do return none
  backpropSample W b V c X t

/-- The same parameters are used at every index. Check them even for an empty sum. -/
def batch {n h k : Nat} (average : Bool)
    (W : Fin h → Fin n → Float) (b V : Fin h → Float)
    (c : Float) (X : Fin k → Fin n → Bounds Float) (t : Fin k → Float) :
    IO (Option (DirectedBatchProgram.Grad Float n h)) := do
  unless validParams W b V c do return none
  let sample := fun i => backpropSample W b V c (X i) (t i)
  if average then DirectedBatchProgram.mean add divide 0.0 1.0 sample
  else DirectedBatchProgram.sum add 0.0 sample

def twoHidden {n h k : Nat}
    (W : Fin h → Fin n → Float) (b : Fin h → Float) (U : Fin k → Fin h → Float)
    (d v : Fin k → Float) (c : Float) (X : Fin n → Bounds Float) (t : Float) :
    IO (Option (DirectedTwoHiddenProgram.Grad Float n h k)) := do
  unless t.isFinite && validBox X && validLayer W b && validParams U d v c do return none
  DirectedTwoHiddenProgram.run add multiply subtract chooseMax finiteLt 0.0
    (DirectedTwoHiddenProgram.binary64 (fun a => a.toBits.toNat)) W b U d v c X t

private def engine : DirectedGradient.Engine Float IO where
  add := add
  sub := subtract
  mul := multiply
  mn := chooseMin
  mx := chooseMax
  half := point 0.5
  bubble := ⟨0.0,0.25⟩
  zero := 0.0
  one := 1.0
  lt := finiteLt
  cert := DirectedTwoHiddenProgram.binary64 (fun a => a.toBits.toNat)

/-- Count the interval operations sent through this engine. -/
private def counted (counter : IO.Ref Nat) : DirectedGradient.Engine Float IO :=
  let wrap := fun (op : Bounds Float → Bounds Float → IO (Option (Bounds Float))) a b => do
    counter.modify (· + 1)
    op a b
  { engine with add := wrap add, sub := wrap subtract, mul := wrap multiply }

open GradientOptimal (coordinates)

/-- Called only on validated finite data. These integers affect scheduling
and witness locations only, never enclosures or sign certificates. -/
private def units (x : Float) : Int := (GradientInterior.shiftedUnits x.toBits.toNat).getD 0

/-- Both strategies stop when the full gradient certifies locally. The
baseline splits by directed width, giving overflow priority. -/
private def boxPlan {n h k : Nat} (ops : DirectedGradient.Engine Float IO) (tol : Float)
    (optimal : Option (GradientBox.Box Float n → GradientBox.Table Float (GradientLine.Coord n h k) →
      GradientOptimal.Lookup (GradientLine.Coord n h k) Bool))
    (hint : Option (Vector GradientBox.Influence n)) (X : GradientBox.Box Float n)
    (current : Option (GradientBox.Table Float (GradientLine.Coord n h k))) :
    IO (Option (Fin n)) := do
  if let some G := current then
    let tight := match optimal with
      | some f => (f X G).get
      | none => fun _ => false
    if ← GradientOptimal.done ops tol G tight then
      return none
  if let some f := hint then return ← GradientBox.choose ops units f X
  let mut best := none
  let mut width := 0.0
  for i in List.finRange n do
    let B := X i
    if finiteLt B.lo B.hi && (← GradientBox.cut ops B).isSome then
      let some w ← ops.sub (point B.hi) (point B.lo) | return some i
      if finiteLt width w.hi then
        width := w.hi
        best := some i
  return best

inductive Request where
  | forward | backprop | batchSum | batchMean | twoHidden | refine | uniformCount | adaptive | certify
  | box | guidedBox | interiorBox | affineBox | jointBox | quadraticBox | lowRankBox | witnessBox | optimalBox | rationalBox | completeBox
  deriving BEq

private def Request.interior (r : Request) : Bool :=
  r == .interiorBox || r == .affineBox || r == .jointBox || r == .quadraticBox ||
    r == .lowRankBox || r == .witnessBox || r == .optimalBox || r == .rationalBox

private def Request.guided (r : Request) : Bool := r == .guidedBox || r.interior

private def boxGradient {n h k : Nat} (request : Request) (depth : Nat) (counter : IO.Ref Nat)
    (tol : Float) (flags optimalFlags : IO.Ref (List Bool))
    (W : Fin h → Fin n → Float) (b : Fin h → Float) (U : Fin k → Fin h → Float)
    (d v : Fin k → Float) (c : Float) (X : Fin n → Bounds Float) (t : Float) :
    IO (Option (List (Bounds Float))) := do
  unless tol.isFinite && !finiteLt tol 0.0 && t.isFinite && validBox X &&
      validLayer W b && validParams U d v c do return none
  let ops := counted counter
  let hint := if request.guided then
      some (GradientBox.influences (2^1074) (fun i => units (X i).lo)
        (fun j i => units (W j i)) (fun j => units (b j))
        (fun l j => units (U l j)) (fun l => units (d l)) (fun l => units (v l)))
    else none
  let div := fun a b => do
    counter.modify (· + 1)
    divide a b
  let eval := match request, hint with
    | .lowRankBox, some f | .witnessBox, some f | .optimalBox, some f | .rationalBox, some f =>
      GradientLowRank.evaluate ops div (GradientInterior.axis? units f) W b U d v c t
    | .quadraticBox, some f =>
      GradientQuadratic.evaluate ops div (GradientInterior.axis? units f) W b U d v c t
    | .jointBox, some f => GradientJoint.evaluate ops (GradientInterior.axis? units f) W b U d v c t
    | .affineBox, some f => GradientAffine.evaluate ops (GradientInterior.axis? units f) W b U d v c t
    | _, _ => GradientBox.evaluate ops W b U d v c t
  let bits := fun x : Float => x.toBits.toNat
  let model := GradientOptimal.model bits W b U d v c t
  let word := fun raw => Float.ofBits (UInt64.ofNat raw)
  let eval := if request == .rationalBox then
      GradientRational.evaluate ops bits word model eval
    else eval
  let sides := match hint with
    | none => GradientBox.standard n
    | some f => GradientBox.guided (fun i => decide (0 < f[i].slope))
  let suggest : GradientBox.Suggest Float (GradientLine.Coord n h k) n :=
    match request.interior, hint with
    | true, some f =>
      if request == .witnessBox || request == .optimalBox || request == .rationalBox then
        GradientWitness.suggest model units word f tol
      else GradientInterior.suggest model units word f tol
    | _,_ => fun _ _ => []
  let optimal := if request == .optimalBox || request == .rationalBox then
      some (fun Y => GradientOptimal.verdict bits model Y sides)
    else none
  let some G ← GradientBox.walkSampling ops Float.isFinite suggest sides eval
      (boxPlan ops tol optimal hint) depth X | return none
  if let some f := optimal then
    let tight := (f X G).get
    optimalFlags.set ((coordinates n h k).map tight)
  let mut result := []
  for q in coordinates n h k do
    let cell := G q
    let ok ← GradientBox.certified ops tol cell
    flags.modify (ok :: ·)
    result := cell.box :: result
  return some result.reverse

/-- Each input pair gives the values at t=0 and t=1, in either order.
The output order matches --two-hidden. -/
def refined {n h k : Nat} (depth : Nat) (adaptive : Bool) (counter : Option (IO.Ref Nat))
    (certify : Option (Float × IO.Ref (List Bool)))
    (W : Fin h → Fin n → Float) (b : Fin h → Float) (U : Fin k → Fin h → Float)
    (d v : Fin k → Float) (c : Float) (X : Fin n → Bounds Float) (t : Float) :
    IO (Option (List (Bounds Float))) := do
  unless t.isFinite && validLayer W b && validParams U d v c &&
      (List.finRange n).all (fun i => (X i).lo.isFinite && (X i).hi.isFinite) do return none
  if let some (tol,_) := certify then
    unless tol.isFinite && !finiteLt tol 0.0 do return none
  let line := fun i => (⟨point (X i).lo, point (X i).hi⟩ : HardwareAffine.Form Float)
  let some G ← DirectedGradient.factors engine W b U d v c line t | return none
  let ops := (counter.map counted).getD engine
  let mut result := []
  for q in coordinates n h k do
    let (I,J) := G q
    match certify with
    | some (tol,flags) =>
      let some r ← CertifiedGradient.run ops tol I J depth | return none
      flags.modify (r.certified :: ·)
      result := r.box :: result
    | none =>
      let some R ← (if adaptive then AdaptiveGradient.run ops I J depth
        else DirectedGradient.enclose ops I J depth) | return none
      result := R :: result
  return some result.reverse

private def entries {n h : Nat} (r : Fin h → DirectedBackpropProgram.Row Float n)
    (dc : Bounds Float) : List (Bounds Float) :=
  ((List.finRange h).flatMap fun j =>
    (List.finRange n).map (r j).dw ++ [(r j).db, (r j).dv]) ++ [dc]

/-- Qualification protocol; dimension limits apply only to this test client. -/
def serve (request : Request) : IO Unit := do
  let isBox := request == .box || request.guided
  let withTolerance := request == .certify || isBox
  let profile := request == .adaptive || request == .uniformCount || withTolerance
  let refining := request == .refine || profile
  let deep := request == .twoHidden || request == .completeBox || refining
  let gradients := request != .forward
  let batched := request == .batchSum || request == .batchMean
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mode :: ns :: hs :: words := (line.trim.splitOn " ").filter (· != "") |
      throw (IO.userError "missing network header")
    let some mode := mode.toNat? | throw (IO.userError "invalid caller mode")
    let some n := ns.toNat? | throw (IO.userError "invalid input count")
    let some h := hs.toNat? | throw (IO.userError "invalid hidden count")
    let (size, words) ← if batched || deep then do
      let size :: rest := words | throw (IO.userError "missing size")
      let some k := size.toNat? | throw (IO.userError "invalid size")
      pure (k, rest)
    else pure (1, words)
    let (depth, words) ← if refining then do
      let value :: rest := words | throw (IO.userError "missing refinement depth")
      let some depth := value.toNat? | throw (IO.userError "invalid depth")
      unless depth ≤ 8 do throw (IO.userError "refinement depth exceeds test limit")
      pure (depth, rest)
    else pure (0, words)
    let (certify, words) ← if withTolerance then do
      let raw :: rest := words | throw (IO.userError "missing absolute tolerance")
      let tol ← DotNative.parseWord raw
      let flags ← IO.mkRef ([] : List Bool)
      pure (some (tol, flags), rest)
    else pure (none, words)
    let k := if batched then size else 1
    let tailSize := if deep then h*size + 2*size else h
    unless mode < 4 && n ≤ 64 && h ≤ 64 && k ≤ 256 && (batched || size ≤ 64) &&
        words.length == 2*n*k + n*h + h + tailSize + 1 + k*gradients.toNat do
      throw (IO.userError "invalid network request")
    let a := (← words.mapM DotNative.parseWord).toArray
    let withInput := 2*n*k
    let withRows := withInput + n*h
    unless (← DotNative.environmentBegin (UInt32.ofNat mode)) do
      throw (IO.userError "cannot set caller environment")
    let W := fun (j : Fin h) (i : Fin n) => a[withInput + j.val*n + i.val]!
    let b := fun (j : Fin h) => a[withRows+j.val]!
    let v := fun (j : Fin h) => a[withRows+h+j.val]!
    let outputBias := withRows+h+tailSize
    let c := a[outputBias]!
    let X := fun (q : Nat) (i : Fin n) =>
      let r := 2*(q*n + i.val)
      (⟨a[r]!, a[r+1]!⟩ : Bounds Float)
    let t := fun (q : Nat) => a[outputBias+1+q]!
    let counter ← if profile then pure (some (← IO.mkRef 0)) else pure none
    let optimalFlags ← IO.mkRef ([] : List Bool)
    let result ← if deep then do
      let u0 := withRows+h
      let d0 := u0+h*size
      let U := fun (l : Fin size) (j : Fin h) => a[u0+l.val*h+j.val]!
      let d := fun (l : Fin size) => a[d0+l.val]!
      let V := fun (l : Fin size) => a[d0+size+l.val]!
      if request == .completeBox then do
        if (t 0).isFinite && validBox (X 0) && validLayer W b && validParams U d V c then
          let bits := fun x : Float => x.toBits.toNat
          let model := GradientOptimal.model bits W b U d V c (t 0)
          let r ← GradientRational.direct model (GradientOptimal.box bits (X 0))
          let word := fun raw => Float.ofBits (UInt64.ofNat raw)
          pure (r.map fun ps => ps.map fun p => (⟨word p.lo,word p.hi⟩ : Bounds Float))
        else pure none
      else if isBox then do
        let some (tol,flags) := certify | throw (IO.userError "missing box tolerance")
        let some count := counter | throw (IO.userError "missing box counter")
        boxGradient request depth count tol flags optimalFlags W b U d V c (X 0) (t 0)
      else if refining then
        refined depth (request == .adaptive) counter certify W b U d V c (X 0) (t 0)
      else
        let g ← twoHidden W b U d V c (X 0) (t 0)
        pure (g.map fun (first, r, dc) =>
          let rows := (List.finRange h).flatMap fun j =>
            (List.finRange n).map (first j).dw ++ [(first j).db]
          rows ++ entries r dc)
    else if gradients then do
      let g ← if batched then
        batch (request == .batchMean) W b v c (fun q : Fin k => X q.val) (fun q => t q.val)
      else backprop W b v c (X 0) (t 0)
      pure (g.map fun (r, dc) => entries r dc)
    else do
      pure ((← forward W b v c (X 0)).map fun o => [o])
    unless (← DotNative.environmentEnd) do
      throw (IO.userError "network pass changed caller environment")
    let denormal ← DotNative.denormalChanged
    let rendered := match result with
      | none => "none"
      | some bs => String.intercalate "," (bs.map fun (b : Bounds Float) => s!"{b.lo.toBits}:{b.hi.toBits}")
    let tag := match request with
      | .forward => "RELU"
      | .backprop => "BACKPROP"
      | .batchSum => "BATCH_SUM"
      | .batchMean => "BATCH_MEAN"
      | .twoHidden => "TWO_HIDDEN"
      | .refine | .uniformCount => "REFINE"
      | .adaptive => "ADAPTIVE"
      | .certify => "CERTIFY"
      | .box => "BOX"
      | .guidedBox => "GUIDED_BOX"
      | .optimalBox => "OPTIMAL_BOX"
      | .completeBox => "COMPLETE_BOX"
      | .rationalBox => "RATIONAL_BOX"
      | .witnessBox => "WITNESS_BOX"
      | .lowRankBox => "LOW_RANK_BOX"
      | .quadraticBox => "QUADRATIC_BOX"
      | .jointBox => "JOINT_BOX"
      | .affineBox => "AFFINE_BOX"
      | .interiorBox => "INTERIOR_BOX"
    let suffix ← match counter with
      | none => pure ""
      | some ref => pure s!" {← ref.get}"
    let flags ← match certify, result with
      | some (_,ref), some _ =>
        pure (" " ++ String.mk ((← ref.get).reverse.map fun b => if b then '1' else '0'))
      | some _, none => pure " -"
      | none, _ => pure ""
    let optimal ← if request != .optimalBox && request != .rationalBox then pure ""
      else if result.isNone then pure " -"
      else pure (" " ++ String.mk ((← optimalFlags.get).map fun b => if b then '1' else '0'))
    output.putStrLn s!"{tag} {rendered} restored {if denormal then "denormal" else "clean"}{suffix}{flags}{optimal}"

end ReluNative

def main (args : List String) : IO Unit := do
  if args == ["--dot"] then DotNative.serve
  else if args == ["--relu"] then ReluNative.serve .forward
  else if args == ["--backprop"] then ReluNative.serve .backprop
  else if args == ["--box-complete"] then ReluNative.serve .completeBox
  else if args == ["--box-rational"] then ReluNative.serve .rationalBox
  else if args == ["--box-optimal"] then ReluNative.serve .optimalBox
  else if args == ["--box-witness"] then ReluNative.serve .witnessBox
  else if args == ["--box-low-rank"] then ReluNative.serve .lowRankBox
  else if args == ["--box-quadratic"] then ReluNative.serve .quadraticBox
  else if args == ["--box-joint"] then ReluNative.serve .jointBox
  else if args == ["--box-affine"] then ReluNative.serve .affineBox
  else if args == ["--box-interior"] then ReluNative.serve .interiorBox
  else if args == ["--box-guided"] then ReluNative.serve .guidedBox
  else if args == ["--box"] then ReluNative.serve .box
  else if args == ["--certify"] then ReluNative.serve .certify
  else if args == ["--adaptive"] then ReluNative.serve .adaptive
  else if args == ["--refine-count"] then ReluNative.serve .uniformCount
  else if args == ["--refine"] then ReluNative.serve .refine
  else if args == ["--two-hidden"] then ReluNative.serve .twoHidden
  else if args == ["--batch-sum"] then ReluNative.serve .batchSum
  else if args == ["--batch-mean"] then ReluNative.serve .batchMean
  else
    QuotientNative.check
    checkExisting
