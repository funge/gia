import SigmoidBinary64
import XorHundred
import XorThousandTrace
import XorThousandBoxes

open GeneralizedIntervalArithmetic SigmoidBinary64 SigmoidXor

private def printRow {α : Type} (label : String) (qs : List α)
    (t : GradientOptimal.Lookup α (Option (HardwareAddition.Bounds Binary64.Word))) : IO Unit := do
  let words ← qs.mapM fun q => do
    let some b := t.get q | throw (IO.userError s!"inconclusive coordinate in {label}")
    return s!"{b.lo}:{b.hi}"
  IO.println (String.intercalate " " (label :: words))

private def batch (name : String) (p : SigmoidBackprop.Params ℚ 2 1) : IO Unit := do
  for (label,r) in [("sum",SigmoidBatch.Reduction.sum (k := 4)),("mean",.mean)] do
    for tight in [true,false] do
      let X := if tight then SigmoidXorBatch.inputs else fun i =>
        let uv := SigmoidXorBatch.bits i
        box uv.1 uv.2
      let t := SigmoidBatch.table 24 112 r p X SigmoidXorBatch.targets tight
      let kind := if tight then "point" else "box"
      printRow s!"{name} {kind} {label}" SigmoidXorBatch.entries t

private def printLoss (name : String) (w : SigmoidXorStep.LossWords) : IO Unit := do
  let pairs := [w.1,w.2.1,w.2.2].map fun (l,u) => s!"{l}:{u}"
  IO.println (String.intercalate " " (name :: pairs))

-- The proof checks the word trace. This separately exercises Float
-- multiplication and subtraction on the machine running the example.
private def printUpdate (i : Fin 7) (t : Binary64Step.Trace) : IO Unit := do
  let p := Float.ofBits (UInt64.ofNat t.initial)
  let g := Float.ofBits (UInt64.ofNat t.gradient)
  let scaled := 0.5 * g
  let result := p - scaled
  unless scaled.toBits.toNat == t.scaled && result.toBits.toNat == t.updated do
    throw (IO.userError s!"native update mismatch at {i}")
  IO.println s!"parameter {i} {t.initial} {t.gradient} {t.scaled} {t.updated}"

private def step : IO Unit := do
  let f := SigmoidXorStep.propose 24 112
  for i in List.finRange 7 do
    let t := f i
    unless t == SigmoidXorStep.trace i do
      throw (IO.userError s!"proposal mismatch at {i}")
    printUpdate i t
  printLoss "decimal" SigmoidXorStep.exactWords
  printLoss "binary64" SigmoidXorStep.binaryWords

private def printBounds (degree bits : ℕ) (state : SigmoidIteration.Box 2 1) : IO Unit := do
  let b := SigmoidXorTrajectory.objective degree bits state
  let ps := (List.finRange 7).map fun i =>
    SigmoidBatch.select (.point 0) state.view (SigmoidXorStep.entry i)
  let pairs := (b :: ps).map fun q => s!"{q.lo.num}/{q.lo.den}:{q.hi.num}/{q.hi.den}"
  IO.println (String.intercalate " " ("bounds" :: pairs))

open SigmoidXorTraining in
private def training (n : ℕ) : IO Unit := do
  let (expected, exact, total) := match n with
    | 10 => (ten,SigmoidIteration.words,cumulative)
    | 100 => (XorHundredBinary.records,XorHundredReal.row,XorHundredBinary.total)
    | _ => (XorThousandBinary.records,XorThousandReal.row,XorThousandBinary.total)
  let (degree,bits) := if n == 1000 then (XorThousandReal.degree,XorThousandReal.bits)
    else (19,88)
  let some records := train schedule n start
    | throw (IO.userError s!"could not certify {n} updates at the configured precisions")
  unless records == expected do
    throw (IO.userError "training differs from the kernel-checked trajectory")
  let mut state := start
  let mut intervals := SigmoidIteration.box 0
  for (a,k) in records.zipIdx do
    IO.println s!"step {k+1} {a.1.1} {a.1.2}"
    for i in List.finRange 7 do
      printUpdate i (coordinate state a i)
    printLoss "decimal" (exact k)
    printLoss "binary64" a.2.2
    if n > 10 then
      intervals := SigmoidXorTrajectory.advance degree bits intervals
      if n == 1000 && !decide (intervals = XorThousandReal.box (k+1)) then
        throw (IO.userError s!"parameter box mismatch at step {k+1}")
      printBounds degree bits intervals
    state := advance a
  printLoss "decimal" (exact n)
  printLoss "binary64" total

-- Diagnostic only. Restart from the printed rationals for each precision
-- and distinguish an inconclusive tightness check from a failed descent test.
private def survey (degree bits : ℕ) : IO Unit := do
  let mut state := SigmoidIteration.box 0
  let mut prev := SigmoidXorTrajectory.objective degree bits state
  let mut first := "none"
  let mut missed := 0
  let mut descent := 0
  for k in List.range 1000 do
    state := SigmoidXorTrajectory.advance degree bits state
    let cur := SigmoidXorTrajectory.objective degree bits state
    if cur.hi < prev.lo then descent := descent+1
    unless SigmoidXorStep.checkLoss prev cur (SigmoidXorStep.proposals prev cur) do
      if missed == 0 then first := toString (k+1)
      missed := missed+1
    prev := cur
  IO.println s!"degree {degree} bits {bits} descent {descent} firstMiss {first} misses {missed} width {prev.hi-prev.lo}"

def main (args : List String) : IO Unit := do
  if args == ["survey"] then
    for (degree,bits) in [(19,88),(28,144),(32,160)] do
      survey degree bits
    return
  if args == ["train"] then return ← training 10
  if args == ["train", "100"] then return ← training 100
  if args == ["train", "1000"] then return ← training 1000
  if args == ["step"] then return ← step
  unless args == [] || args == ["batch"] do
    throw (IO.userError "expected no arguments, batch, step, survey, train, train 100 or train 1000")
  let p := SigmoidXorStep.initial
  for (name,params) in [("decimal",parameters),("binary64",p)] do
    if args == ["batch"] then
      batch name params
      continue
    for tight in [true,false] do
      for u in [false,true] do
        for v in [false,true] do
          let X := if tight then pointInput u v else box u v
          let t := table 24 112 params X (target u v) tight
          let label := if tight then "point" else "box"
          let row := s!"{name} {label} {u.toNat}{v.toNat}"
          printRow row coords t
