import MixedDotProductProgram
open GeneralizedIntervalArithmetic
open HardwareAddition

@[extern "gia_mixed_product"] opaque product (a b : UInt32) : IO (Option UInt32)
@[extern "gia_mixed_add"] opaque add (a b : UInt32) : IO (Option (UInt32 × UInt32))
@[extern "gia_mixed_begin"] opaque beginEnv (mode : UInt32) : IO Bool
@[extern "gia_mixed_end"] opaque endEnv : IO Bool

def parseWords (s : String) : Option (Array UInt32) := do
  if s == "-" then return #[]
  let ns ← (s.splitOn ",").mapM String.toNat?
  if ns.all (· < 2^32) then return (ns.map UInt32.ofNat).toArray else none

def showPair (r : Option (Bounds UInt32)) : String :=
  match r with | none => "none" | some b => s!"{b.lo.toNat},{b.hi.toNat}"

def runLine (line : String) : IO String := do
  let [op, modeS, as, bs] := line.trim.splitOn " " | return "parse"
  let some mode := modeS.toNat? | return "parse"
  let some a := parseWords as | return "parse"
  let some b := parseWords bs | return "parse"
  if mode ≥ 4 then return "parse"
  let trace ← IO.mkRef ([] : List String)
  let prod := fun (x y : UInt32) => do
    trace.modify (· ++ [s!"p:{x.toNat}:{y.toNat}"])
    product x y
  let scalarAdd := fun (x y : UInt32) => do
    trace.modify (· ++ [s!"a:{x.toNat}:{y.toNat}"])
    add x y
  let plus := MixedDotProductProgram.addBounds scalarAdd
  unless ← beginEnv mode.toUInt32 do return "environment"
  let r ← if op == "dot" then do
      if h : a.size = b.size then
        have hb : ∀ i : Fin a.size, i.val < b.size := fun i => h ▸ i.isLt
        MixedDotProductProgram.run prod plus (0 : UInt32)
          (fun i : Fin a.size => a[i]) (fun i : Fin a.size => b[i.val]'(hb i))
      else pure none
    else if op == "add" && a.size == 1 && b.size == 1 then do
      let r ← add a[0]! b[0]!
      pure (r.map fun p => (⟨p.1,p.2⟩ : Bounds UInt32))
    else if op == "product" && a.size == 1 && b.size == 1 then do
      let r ← product a[0]! b[0]!
      pure (r.map fun p => (⟨p,p⟩ : Bounds UInt32))
    else pure none
  let restored ← endEnv
  return s!"{showPair r}|{restored}|{String.intercalate ";" (← trace.get)}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let s ← stdin.getLine
    if s.isEmpty then break
    stdout.putStrLn (← runLine s)
