import SigmoidBinary64
import SigmoidXorBatch

open GeneralizedIntervalArithmetic SigmoidBinary64 SigmoidXor

-- Decode the nearest binary64 representations of the printed decimals.
private def rounded : Option (SigmoidBackprop.Params ℚ 2 1) := do
  let d ← Binary64.decode 0xc010cccccccccccd
  let w ← Binary64.decode 0xc01999999999999a
  let b ← Binary64.decode 0x400199999999999a
  let v ← Binary64.decode 0xc022cccccccccccd
  let c ← Binary64.decode 0x4019333333333333
  return (fun _ => d, fun _ _ => w, fun _ => b, fun _ => v, c)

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

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["batch"] do
    throw (IO.userError "expected no arguments or batch")
  let some p := rounded | throw (IO.userError "nonfinite parameter")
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
