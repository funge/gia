import GradientBoundary

open GeneralizedIntervalArithmetic
open HardwareAddition GradientInterior GradientBoundary

/-- Small reference requests in decimal binary64 words. Bound only the
experimental driver because clipping can generate many diagonals. -/
private def run (line : String) : Option String := do
  let n::h::k::words ← ((line.trim.splitOn " ").filter (· != "")).mapM String.toNat? | none
  guard (n ≤ 2 && h+k ≤ 4)
  let w0 := 2*n
  let b0 := w0+n*h
  let u0 := b0+h
  let d0 := u0+h*k
  let c0 := d0+2*k
  guard (words.length == c0+2)
  guard (words.all fun w => (shiftedUnits w).isSome)
  let a := words.toArray
  let X := GradientOptimal.box id (fun i : Fin n => ⟨a[2*i.val]!,a[2*i.val+1]!⟩)
  guard ((List.finRange n).all fun i => decide ((X i).lo ≤ (X i).hi))
  let m := GradientOptimal.model id (fun (j : Fin h) (i : Fin n) => a[w0+j.val*n+i.val]!)
    (fun j => a[b0+j.val]!) (fun (l : Fin k) j => a[u0+l.val*h+j.val]!)
    (fun l => a[d0+l.val]!) (fun l => a[d0+k+l.val]!) a[c0]! a[c0+1]!
  let table ← evaluate m X
  return String.intercalate "," (table.map fun r => s!"{r.lo}:{r.hi}")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((run line).getD "none")
