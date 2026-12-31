import XorRate

open GeneralizedIntervalArithmetic.XorRate

/-- Calculate both certified total step counts for one positive tolerance. -/
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected NUMERATOR DENOMINATOR")
  let some p := a.toNat? | throw (IO.userError "expected a positive integer numerator")
  let some q := b.toNat? | throw (IO.userError "expected a positive integer denominator")
  if p == 0 || q == 0 then throw (IO.userError "both integers must be positive")
  let ε := (p:ℚ) / q
  IO.println s!"exact-real XOR, tolerance {ε}, total updates"
  IO.println s!"summed loss {lossSteps ε}"
  IO.println s!"maximum absolute prediction error {predictionSteps ε}"
