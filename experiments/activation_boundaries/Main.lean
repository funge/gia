import GradientSubtree

open GeneralizedIntervalArithmetic
open HardwareAddition GradientInterior GradientBoundary

/-- Gather work counts while evaluating each coefficient once. The
profile is observational and does not enter either pruning test. -/
private def profiled {n h k : ℕ} (cs : List (Cell n h k)) :=
  let qs := GradientOptimal.coordinates n h k
  let states := qs.map fun q => GradientPruning.search (GradientPruning.regions cs q)
  let possible := qs.length * (cs.map fun c =>
    c.vertices.length * (c.vertices.length - 1) / 2).sum
  let counts := states.filterMap id
  let skips := (counts.map (·.skipped)).sum
  let tests := (counts.map (·.tested)).sum
  let solves := (counts.map (·.solved)).sum
  let table := states.mapM fun s =>
    GradientRational.rounded id id (GradientPruning.endpoints s)
  (s!"{cs.length}:{skips}:{possible}:{tests}:{solves}",table)

/-- Small reference requests in decimal binary64 words. Bound only the
experimental driver because clipping can generate many diagonals. -/
private def run (mode : String) (profile : Bool) (line : String)
    (order : String := "") (selection : String := "") (early : Bool := false)
    (zeros : Bool := false) (reuse : Bool := false)
    (weights : Bool := false) : Option String := do
  let adaptive := mode != ""
  let prune := mode == "--pruned"
  let choose := mode == "--adaptive-pruning"
  let selective := choose || mode == "--selective" || mode == "--affine" || mode == "--quadratic"
  let n::h::k::words ← ((line.trim.splitOn " ").filter (· != "")).mapM String.toNat? | none
  guard (n ≤ 2 && h+k ≤ (if adaptive then 24 else 4))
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
  let (tag, result) := if selective || mode == "--subtree" then
      let policy : GradientSubtree.Mode :=
        if choose then .adaptive else if mode == "--quadratic" then .quadratic
        else if mode == "--affine" then .affine
        else if selective then .selective else .whole
      let priority : GradientSubtree.Priority n h k :=
        if order == "--active-first" then GradientSubtree.activeFirst
        else if order == "--active-seed" then GradientSubtree.activeSeed
        else GradientSubtree.inactiveFirst
      let pick : GradientSubtree.Selector n h k :=
        if selection == "--witness-aware" then GradientSubtree.witnessAware
        else if selection == "--balanced" then GradientSubtree.balanced
        else GradientSubtree.descending
      if !profile then ("",GradientSubtree.evaluate m X policy priority pick early zeros reuse weights)
      else
        let p := GradientSubtree.plan (M := Id) m X policy priority pick early zeros reuse weights
        let tag := match p with
          | .stable _ => "stable"
          | .divided b =>
            let counts := s!"{b.leaves}:{b.splits}:{b.skipped}"
            let jobs := if selective || early || zeros || reuse || weights then counts ++ s!":{b.requested}:{b.solved}" else counts
            let stats := if choose then jobs ++ s!":{b.work.eligible}:{b.work.tried}:{b.work.retired}"
              else jobs
            let leads := if order.isEmpty then stats else stats ++ s!":{b.activeLeads}"
            let cuts := if selection.isEmpty then leads else leads ++ s!":{b.reordered}"
            let retired := if early then cuts ++ s!":{b.zeroRetired}:{b.finished}" else cuts
            let direct := if zeros then retired ++ s!":{b.directZeros}:{b.seedZeros}" else retired
            let biases := if reuse then direct ++ s!":{b.scaledBiases}:{b.residualScans}" else direct
            if weights then biases ++ s!":{b.scaledWeights}:{b.columnSearches}" else biases
        (tag,finish (GradientSubtree.source X p))
    else if prune && !profile then ("",GradientPruning.evaluate m X)
    else if adaptive then
      let plan := GradientSubdivision.plan (M := Id) m X
      match plan with
      | .stable _ => ("stable",finish (GradientSubdivision.source X plan))
      | .divided cs =>
        if prune then profiled cs else (toString cs.length,finish (candidates cs))
    else ("reference",evaluate m X)
  let pairs := match result with
    | none => "none"
    | some table => String.intercalate "," (table.map fun r => s!"{r.lo}:{r.hi}")
  return if profile then tag ++ " " ++ pairs else pairs

def main (args : List String) : IO Unit := do
  let mode := args.head?.getD ""
  let subtree := ["--subtree","--selective","--affine","--quadratic","--adaptive-pruning"].contains mode
  let known := subtree || mode == "--adaptive" || mode == "--pruned"
  let order := if subtree && ["--active-first","--active-seed"].contains (args[1]?.getD "")
    then args[1]?.getD "" else ""
  let rest := args.drop (if order.isEmpty then 1 else 2)
  let selection := if subtree && ["--balanced","--witness-aware"].contains (rest.head?.getD "")
    then rest.head?.getD "" else ""
  let rest := if selection.isEmpty then rest else rest.drop 1
  let early := subtree && rest.head? == some "--retire-inactive"
  let rest := if early then rest.drop 1 else rest
  let zeros := subtree && rest.head? == some "--zero-leaves"
  let rest := if zeros then rest.drop 1 else rest
  let reuse := subtree && rest.head? == some "--reuse-biases"
  let rest := if reuse then rest.drop 1 else rest
  let weights := subtree && rest.head? == some "--reuse-weights"
  let rest := if weights then rest.drop 1 else rest
  let profile := rest == ["--profile"]
  unless args.isEmpty || (known && (rest.isEmpty || profile)) do
    throw (IO.userError "expected a mode, optional subtree flags [--active-first|--active-seed] [--balanced|--witness-aware] [--retire-inactive] [--zero-leaves] [--reuse-biases] [--reuse-weights], then optional --profile")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println ((run mode profile line order selection early zeros reuse weights).getD (if profile then "invalid none" else "none"))
