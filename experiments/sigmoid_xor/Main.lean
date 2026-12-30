import SigmoidBinary64
import SigmoidXorTraining
import SigmoidIteration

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

open SigmoidXorTraining in
private def training : IO Unit := do
  let some records := train schedule 10 start
    | throw (IO.userError "could not certify ten updates at the configured precisions")
  unless records == ten do
    throw (IO.userError "training differs from the kernel-checked trajectory")
  let mut state := start
  for (a,k) in records.zipIdx do
    IO.println s!"step {k+1} {a.1.1} {a.1.2}"
    for i in List.finRange 7 do
      printUpdate i (coordinate state a i)
    printLoss "decimal" (SigmoidIteration.words k)
    printLoss "binary64" a.2.2
    state := advance a
  printLoss "decimal" (SigmoidIteration.words 10)
  printLoss "binary64" cumulative

def main (args : List String) : IO Unit := do
  if args == ["train"] then return ← training
  if args == ["step"] then return ← step
  unless args == [] || args == ["batch"] do
    throw (IO.userError "expected no arguments, batch, step or train")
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
