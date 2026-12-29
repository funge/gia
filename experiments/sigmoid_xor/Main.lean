import SigmoidBinary64
import SigmoidXor

open GeneralizedIntervalArithmetic SigmoidBinary64 SigmoidXor

-- Decode the nearest binary64 representations of the printed decimals.
private def rounded : Option (SigmoidBackprop.Params ℚ 2 1) := do
  let d ← Binary64.decode 0xc010cccccccccccd
  let w ← Binary64.decode 0xc01999999999999a
  let b ← Binary64.decode 0x400199999999999a
  let v ← Binary64.decode 0xc022cccccccccccd
  let c ← Binary64.decode 0x4019333333333333
  return (fun _ => d, fun _ _ => w, fun _ => b, fun _ => v, c)

def main : IO Unit := do
  let some p := rounded | throw (IO.userError "nonfinite parameter")
  for (name,params) in [("decimal",parameters),("binary64",p)] do
    for tight in [true,false] do
      for u in [false,true] do
        for v in [false,true] do
          let X := if tight then pointInput u v else box u v
          let t := table 24 112 params X (target u v) tight
          let label := if tight then "point" else "box"
          let row := s!"{name} {label} {u.toNat}{v.toNat}"
          let words ← coords.mapM fun q => do
            let some b := t.get q | throw (IO.userError s!"inconclusive coordinate in {row}")
            return s!"{b.lo}:{b.hi}"
          IO.println (String.intercalate " " (row :: words))
