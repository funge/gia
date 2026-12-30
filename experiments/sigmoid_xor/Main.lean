import XorLongSeeds
import XorGridBlocks
import XorGridStep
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

open XorGrid in
private def gridSurvey (p : ℕ) : IO Unit := do
  let mut m := initial p
  let mut a := XorGrid.batch p m
  let mut first := "none"
  let mut missed := 0
  for k in List.range 10000 do
    m := exactNext m a.2
    let b := XorGrid.batch p m
    unless b.1.2 < a.1.1 do
      IO.println s!"bits {p} degree {degree p} firstMiss {first} firstDescentMiss {k+1}"
      return
    unless losses p a.1 b.1 do
      if missed == 0 then first := toString (k+1)
      missed := missed+1
    a := b
  IO.println s!"bits {p} degree {degree p} firstMiss {first} misses {missed} width {a.1.2-a.1.1}/{scale p}"

open XorGrid in
private def gridLoss (name : String) (p : ℕ) (a b : I) : IO Unit :=
  printLoss name (XorGrid.report p a b)

open XorGrid in
private def gridTraining : IO Unit := do
  let mut s := start
  let mut a := realBatch s
  let mut b := wordBatch s
  for k in List.range 10000 do
    IO.println s!"step {k+1} {degree wordBits} {wordBits}"
    let traces := XorGrid.zip (XorGrid.trace wordBits) s.2 b.2
    for i in List.finRange 7 do
      printUpdate i (seven traces i)
    s := (exactNext s.1 a.2,XorGrid.map (·.updated) traces)
    if (k+1)%10 == 0 && !decide (s = checkpoint ((k+1)/10)) then
      throw (IO.userError s!"checkpoint mismatch at {k+1}")
    let c := realBatch s
    let d := wordBatch s
    gridLoss "decimal" realBits a.1 c.1
    gridLoss "binary64" wordBits b.1 d.1
    let ps := c.1 :: (List.finRange 7).map (seven s.1)
    let bounds := ps.map fun i => s!"{i.1}/{scale realBits}:{i.2}/{scale realBits}"
    IO.println (String.intercalate " " ("bounds" :: bounds))
    a := c
    b := d
  gridLoss "decimal" realBits (realBatch start).1 a.1
  gridLoss "binary64" wordBits (wordBatch start).1 b.1

-- Each entry is a proposal. XorLongReplay joins the eighteen segments
-- by kernel reductions, independently of these runtime comparisons.
open XorFast in
private def seeds := #[seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,
  seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18]

open XorGrid XorFast in
private def longSegment (j : ℕ) : IO Unit := do
  unless j < 18 do throw (IO.userError "segment index must be in 0..17")
  let mut s := (seeds[j]?).getD XorFast.init
  let mut a := rb s
  let mut b := wb s
  for k in List.range (if j == 17 then 4800 else 5600) do
    let step := 5600*j+k+1
    IO.println s!"step {step} {deg Q} {Q}"
    let traces := XorGrid.zip (XorFast.trace Q) s.2 b.2
    for i in List.finRange 7 do
      printUpdate i (seven traces i)
    s := (exactNext s.1 a.2,XorGrid.map (·.updated) traces)
    let c := rb s
    let d := wb s
    gridLoss "decimal" Q (shrink a.1) (shrink c.1)
    gridLoss "binary64" Q b.1 d.1
    let intervals := c.1 :: (List.finRange 7).map (seven s.1)
    let bounds := intervals.map fun i => s!"{i.1}:{i.2}"
    IO.println (String.intercalate " " (s!"grid {P}" :: bounds))
    a := c
    b := d
  unless s = (seeds[j+1]?).getD XorFast.init do throw (IO.userError s!"bad segment {j}")
  if j == 17 then
    gridLoss "decimal" Q (shrink (rb XorFast.init).1) (shrink a.1)
    gridLoss "binary64" Q (wb XorFast.init).1 b.1

open XorGrid XorFast in
private def longSurvey (p : ℕ) : IO Unit := do
  unless 144 ≤ p && p ≤ 704 do throw (IO.userError "expected 144..704 bits")
  let mut m := XorGrid.initial p
  let mut a := evalBatch p m
  let mut first := "none"
  let mut missed := 0
  let div := (scale (p-Q) : ℤ)
  let reportAt := fun x : I => (x.1 / div,-(-x.2 / div))
  let startTime ← IO.monoMsNow
  for k in List.range 100000 do
    m := exactNext m a.2
    let b := evalBatch p m
    unless b.1.2 < a.1.1 do
      IO.println s!"bits {p} firstMiss {first} firstDescentMiss {k+1}"
      return
    unless XorFast.losses Q (reportAt a.1) (reportAt b.1) do
      if missed == 0 then first := toString (k+1)
      missed := missed+1
    a := b
    if (k+1)%10000 == 0 then
      let ms := (← IO.monoMsNow) - startTime
      IO.println s!"step {k+1} bits {p} firstMiss {first} misses {missed} ms {ms} width {a.1.2-a.1.1}/{scale p}"
      (← IO.getStdout).flush

-- Recreate the proposal declarations by iterating from step zero.
-- This takes no parameter values or words from the saved segments.
open XorGrid XorFast in
private def printSeeds : IO Unit := do
  let mut state := XorFast.init
  for j in List.range 18 do
    for _ in List.range (if j == 17 then 4800 else 5600) do
      state := adv state
    let a := state.1
    let b := state.2
    let pairs := [a.d,a.w,a.b,a.v,a.c].map fun x => s!"({x.1},\n     {x.2})"
    let ws := [b.d,b.w,b.b,b.v,b.c].map toString
    IO.println s!"\ndef seed{j+1} : State :="
    IO.println ("  (⟨" ++ String.intercalate ",\n    " pairs ++ "⟩,")
    IO.println ("   ⟨" ++ String.intercalate "," ws ++ "⟩)")
    (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if args == ["seeds100000"] then return ← printSeeds
  if let ["survey100000",p] := args then
    if let some bits := p.toNat? then return ← longSurvey bits
  if args == ["train","100000"] then
    for j in List.range 18 do longSegment j
    return
  if let ["train","100000",partIndex] := args then
    if let some j := partIndex.toNat? then return ← longSegment j
  if let ["survey10000",p] := args then
    if let some bits := p.toNat? then return ← gridSurvey bits
  if args == ["survey"] then
    for (degree,bits) in [(19,88),(28,144),(32,160)] do
      survey degree bits
    return
  if args == ["train", "10000"] then return ← gridTraining
  if args == ["train"] then return ← training 10
  if args == ["train", "100"] then return ← training 100
  if args == ["train", "1000"] then return ← training 1000
  if args == ["step"] then return ← step
  unless args == [] || args == ["batch"] do
    throw (IO.userError "expected no arguments, batch, step, survey, survey10000 BITS, survey100000 BITS, seeds100000 or train [100|1000|10000|100000 [SEGMENT]]")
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
