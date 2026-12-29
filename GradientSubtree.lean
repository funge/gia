import GradientSubtreeQuadratic

namespace GeneralizedIntervalArithmetic.GradientSubtree
open HardwareAddition GradientRational GradientClip GradientBox GradientInterior
open GradientBoundary (Pattern signed gate first second planes forms regular ratio finish)
open GradientLine (Coord)
open GradientOptimal (scale model Represents decode Lookup)
open GradientSubdivision (constraints cuts)
open GradientZonotope (Vec)
open GradientWitness (Factor)
open Binary64 (Word)

variable {n h k r : ℕ} {I : Box Int n} {m : Model n h k}
  {θ : ReluTwoHidden.Params n h k} {t : ℝ} {D : Set (Vec n)}
  {x : Vec n} {ps : List (Point n)} {s : Pattern h k}

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

abbrev Table (n h k : ℕ) := Lookup (Coord n h k) QInterval

/-- Materialize all coordinates once at a leaf. Retaining a chain of
unevaluated searches would repeat them at every later split. -/
@[inline]
def cache {α : Type} (f : Coord n h k → α) : Lookup (Coord n h k) α :=
  let w := Vector.ofFn fun j => Vector.ofFn fun i => f (.weight₁ j i)
  let b := Vector.ofFn fun j => f (.bias₁ j)
  let u := Vector.ofFn fun l => Vector.ofFn fun j => f (.weight₂ l j)
  let d := Vector.ofFn fun l => f (.bias₂ l)
  let v := Vector.ofFn fun l => f (.output l)
  let c := f .bias
  ⟨fun
    | .weight₁ j i => w[j][i]
    | .bias₁ j => b[j]
    | .weight₂ l j => u[l][j]
    | .bias₂ l => d[l]
    | .output l => v[l]
    | .bias => c⟩

private theorem cache_get {α : Type} (f : Coord n h k → α) (q : Coord n h k) :
    (cache f).get q = f q := by cases q <;> simp only [cache,get]

/-- Coordinate decisions, including separate uses of a cached product. -/
structure Work where
  eligible : ℕ := 0
  tried : ℕ := 0
  retired : ℕ := 0

structure State (n h k : ℕ) where
  best : Option (Table n h k) := none
  leaves : ℕ := 0
  splits : ℕ := 0
  activeLeads : ℕ := 0
  reordered : ℕ := 0
  skipped : ℕ := 0
  zeroRetired : ℕ := 0
  finished : ℕ := 0
  requested : ℕ := 0
  solved : ℕ := 0
  directZeros : ℕ := 0
  seedZeros : ℕ := 0
  scaledBiases : ℕ := 0
  residualScans : ℕ := 0
  scaledWeights : ℕ := 0
  columnSearches : ℕ := 0
  work : Work := {}

inductive Mode where
  | whole
  | selective
  | affine
  | quadratic
  | adaptive
  deriving DecidableEq

/-- Branch-local work. The incumbent in State is shared by siblings. -/
abbrev Mask (n h k : ℕ) := Lookup (Coord n h k) Bool

@[inline]
def full : Mask n h k := ⟨fun _ => true⟩

def jobs (live : Mask n h k) :=
  (GradientOptimal.coordinates n h k).countP live.get

def contained (i j : QInterval) : Bool := decide (j.lo ≤ i.lo ∧ i.hi ≤ j.hi)

def dominated (m : Model n h k) (ps : List (Point n)) (b : State n h k) : Bool :=
  match b.best with
  | none => false
  | some t =>
    let box := envelope m ps
    (GradientOptimal.coordinates n h k).all fun q =>
      contained (box.get q) (t.get q)

@[inline]
private def screenBounds (mode : Mode) (m : Model n h k) (ps : List (Point n))
    (t : Table n h k) : Table n h k :=
  if mode = .quadratic then quadraticEnvelope m ps (fun q old => contained old (t.get q))
  else envelope m ps (decide (mode = .affine))

private theorem screenBounds_sound (mode : Mode) (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (t : Table n h k) (q : Coord n h k) :
    ((screenBounds mode m ps t).get q).Contains (objective m s x q) := by
  unfold screenBounds
  split
  · exact quadratic_sound hx hs q _
  exact envelope_sound hx hs q _

/-- A scheduling heuristic only. For products touching zero, the
quarter-width threshold includes the canonical x(1-x) improvement.
Away from zero a nearly constant product can have arbitrarily small
relative width, so allow any positive overlap there. -/
def worthwhile (old best : QInterval) : Bool :=
  let l := max old.lo best.lo
  let u := min old.hi best.hi
  decide (l < u) && (decide (0 < old.lo) || decide (old.hi < 0) ||
    decide (old.hi - old.lo ≤ 4 * (u - l)))

private structure Decision where
  live : Bool
  eligible : Bool := false
  tried : Bool := false

private def decideTrial (t : Trial) (best : QInterval) : Decision :=
  if contained t.old best then {live := false}
  else if !t.eligible then {live := true}
  else if !worthwhile t.old best then {live := true, eligible := true}
  else {live := !contained (t.choose false) best, eligible := true, tried := true}

private theorem decideTrial_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (q : Coord n h k) (best : QInterval)
    (hd : (decideTrial ((trials m ps).get q) best).live ≠ true) :
    best.Contains (objective m s x q) := by
  have weaken {a : QInterval} (h : contained a best = true)
      (hv : a.Contains (objective m s x q)) : best.Contains (objective m s x q) := by
    obtain ⟨l,u⟩ := of_decide_eq_true h
    exact ⟨(Rat.cast_le.mpr l).trans hv.1,hv.2.trans (Rat.cast_le.mpr u)⟩
  unfold decideTrial at hd
  split at hd
  · exact weaken (by assumption) (envelope_sound hx hs q true)
  split at hd
  · contradiction
  split at hd
  · contradiction
  exact weaken (by simpa using hd) (trial_sound hx hs q false)

private def Work.record (w : Work) (d : Decision) : Work :=
  if d.tried then ⟨w.eligible+1,w.tried+1,w.retired + if d.live then 0 else 1⟩
  else if d.eligible then {w with eligible := w.eligible+1}
  else w

/-- A disabled test is the identity. At a crossing any mode may
retire the entire subtree. All coordinate-selective modes check
coordinates before starting a leaf solve. -/
@[inline]
private def screenPass (mode : Mode) (test : Bool) (m : Model n h k) (ps : List (Point n))
    (b : State n h k) (live : Mask n h k) : Mask n h k × Work :=
  if !test then (live,b.work) else
  if mode = .whole then (if dominated m ps b then ⟨fun _ => false⟩ else live,b.work)
  else
    match b.best with
    | none => (live,b.work)
    | some t =>
      if mode = .adaptive then
        let ts := trials m ps
        let ds := cache fun q => if live.get q then decideTrial (ts.get q) (t.get q)
          else {live := false}
        (⟨fun q => (ds.get q).live⟩,
          (GradientOptimal.coordinates n h k).foldl (fun w q => w.record (ds.get q)) b.work)
      else
        let box := screenBounds mode m ps t
        (cache fun q => live.get q && !contained (box.get q) (t.get q),b.work)

@[inline]
def screen (mode : Mode) (test : Bool) (m : Model n h k) (ps : List (Point n))
    (b : State n h k) (live : Mask n h k) : Mask n h k :=
  (screenPass mode test m ps b live).1

def solve (c : GradientBoundary.Cell n h k) (q : Coord n h k) :=
  match GradientPruning.search (GradientPruning.regions [c] q) with
  | none => fixed 0
  | some r => r.best

/-- Check the exact integer coefficients of both affine factors. A zero
at one vertex or a rounded zero is insufficient. -/
def zeroProduct (ab : Factor n × Factor n) : Bool :=
  let vanishes := fun a : Factor n => a.base == 0 && decide (a.change = Vector.replicate n 0)
  vanishes ab.1 || vanishes ab.2

theorem zeroProduct_iff (ab : Factor n × Factor n) :
    zeroProduct ab = true ↔ ab.1 = constant 0 ∨ ab.2 = constant 0 := by
  rcases ab with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [zeroProduct,constant]

theorem zeroProduct_sound {ab : Factor n × Factor n} (hz : zeroProduct ab = true)
    (x : Vec n) : val ab.1 x * val ab.2 x = 0 := by
  rcases (zeroProduct_iff _).mp hz with e | e <;> simp [e,const_val]

/-- With a fixed activation pattern, each row of a hidden weight
matrix has one signed coefficient. The column supplies the other
factor. These integers include the scale needed for S⁷ products. -/
def secondCoeff (m : Model n h k) (s : Pattern h k) (l : Fin k) : Int :=
  if s.2 l then m.v l else 0

def firstCoeff (m : Model n h k) (s : Pattern h k) (j : Fin h) : Int :=
  if s.1 j then GradientOptimal.dot (fun l => m.U l j) (secondCoeff m s) else 0

theorem first_product (m : Model n h k) (s : Pattern h k) (j : Fin h) (i : Fin n) (x : Vec n) :
    let f := forms m s (.weight₁ j i)
    val f.1 x * val f.2 x =
      firstCoeff m s j * (val (forms m s .bias).1 x * val (axis i) x) := by
  dsimp only
  rw [← mul_assoc]
  congr 1
  cases h : s.1 j <;>
    simp only [forms,blocks,blockTable,get,gate,h,Bool.false_eq_true,if_false,if_true,
      firstCoeff,const_val,linear_val,Int.cast_zero,GradientOptimal.dot_eq,add_zero]
  · simp
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold secondCoeff
  cases s.2 l <;> simp [times_val,const_val,linear_val,mul_assoc]

theorem second_product (m : Model n h k) (s : Pattern h k) (l : Fin k) (j : Fin h) (x : Vec n) :
    let f := forms m s (.weight₂ l j)
    val f.1 x * val f.2 x =
      secondCoeff m s l * (val (forms m s .bias).1 x * val (gate (s.1 j) (first m j)).2 x) := by
  cases h : s.2 l <;>
    simp [forms,blocks,blockTable,get,gate,h,secondCoeff,const_val,times_val,mul_assoc]

/-- The residual has scale S⁴. These signed multipliers put every
bias gradient in the same S⁷ units as the ordinary product search. -/
def biasScale (m : Model n h k) (s : Pattern h k) : Coord n h k → Option Int
  | .bias₁ j => some (if s.1 j then scale * GradientOptimal.dot (fun l => m.U l j)
      (fun l => if s.2 l then m.v l else 0) else 0)
  | .bias₂ l => some (if s.2 l then scale^2 * m.v l else 0)
  | .bias => some (scale^3)
  | _ => none

theorem biasScale_spec (m : Model n h k) (s : Pattern h k) (q : Coord n h k)
    {w : Int} (hw : biasScale m s q = some w) (x : Vec n) :
    val (forms m s q).1 x * val (forms m s q).2 x =
      w * val (forms m s .bias).1 x := by
  cases q <;> simp only [biasScale,Option.some.injEq,reduceCtorEq] at hw
  all_goals subst w
  case bias₁ j =>
    cases h : s.1 j <;>
      simp only [forms,blocks,blockTable,get,gate,h,Bool.false_eq_true,if_false,if_true,
        const_val,linear_val,Int.cast_zero,Int.cast_mul,GradientOptimal.dot_eq,add_zero]
    · simp
    rw [mul_assoc,mul_comm _ (scale : ℝ),Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    cases s.2 l <;> simp [times_val,const_val,linear_val,mul_assoc]
  case bias₂ l =>
    cases h : s.2 l <;>
      simp [forms,blocks,blockTable,get,gate,h,const_val,times_val]
    ring
  case bias =>
    simp only [forms,blocks,blockTable,const_val]
    exact mul_comm _ _

/-- Take both scaled endpoints so a negative multiplier reverses them. -/
def rescale (w : Int) (e : QInterval) : QInterval :=
  (QInterval.point (w * e.lo)).hull (.point (w * e.hi))

private theorem rescale_mem {e : QInterval} {y : ℝ} (h : e.Contains y) (w : Int) :
    (rescale w e).Contains (w*y) := by
  simp only [rescale,QInterval.hull,QInterval.point,QInterval.Contains,Rat.cast_min,
    Rat.cast_max,Rat.cast_mul,Rat.cast_intCast]
  rcases le_total 0 (w : ℝ) with hw | hw
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hw),
      (mul_le_mul_of_nonneg_left h.2 hw).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hw),
    (mul_le_mul_of_nonpos_left h.1 hw).trans (le_max_left _ _)⟩

/-- Cache the decision once for each job surviving the leaf screen. -/
@[inline]
private def directMask (enabled : Bool) (live : Mask n h k)
    (cell : GradientBoundary.Cell n h k) : Mask n h k :=
  if enabled then cache fun q => live.get q && zeroProduct (cell.factors q)
  else ⟨fun _ => false⟩

/-- Keep evaluation inside the live branch. The first complete
region initializes every coordinate before any pruning is possible. -/
@[inline]
private def mergeLeaf (old : Option (Table n h k)) (live : Mask n h k)
    (value : Coord n h k → QInterval) (q : Coord n h k) : QInterval :=
  match old with
  | none => value q
  | some t =>
    if live.get q then (t.get q).hull (value q) else t.get q

def update (old : Option (Table n h k)) (live : Mask n h k)
    (cell : GradientBoundary.Cell n h k) (q : Coord n h k) : QInterval :=
  mergeLeaf old live (solve cell) q

/-- Share the affine forms across all surviving jobs, leaving the table
unbuilt when screening has already discharged the entire leaf. -/
private def leafCell (m : Model n h k) (s : Pattern h k) (ps : List (Point n))
    (pending : ℕ) : GradientBoundary.Cell n h k :=
  if pending = 0 then ⟨ps,forms m s⟩ else
    let tab := blockTable m (fun j => gate (s.1 j) (first m j))
      (fun l => gate (s.2 l) (second m s l))
    ⟨ps,tab.get⟩

private theorem leafCell_eq (m : Model n h k) (s : Pattern h k) (ps : List (Point n))
    (pending : ℕ) : leafCell m s ps pending = ⟨ps,forms m s⟩ := by
  unfold leafCell
  split <;> rfl

/-- Count remaining biases without constructing their multipliers.
The zero shortcut, when enabled, takes precedence. -/
private def biasJobs (todo direct : Mask n h k) : ℕ :=
  let needs := fun q => todo.get q && !direct.get q
  (List.finRange h).countP (fun j => needs (.bias₁ j)) +
    (List.finRange k).countP (fun l => needs (.bias₂ l)) +
    (if needs .bias then 1 else 0)

private structure Column where
  uses : ℕ := 0
  result : Option QInterval := none

private structure WeightProducts (n h k : ℕ) where
  scaled : ℕ := 0
  searches : ℕ := 0
  get : Coord n h k → Option QInterval := fun _ => none

/-- A single ordinary product search on the leaf's own vertices.
The coordinate is immaterial because every lookup returns this pair. -/
private def columnCell (c : GradientBoundary.Cell n h k) (a : Factor n) :
    GradientBoundary.Cell n h k :=
  ⟨c.vertices,fun _ => ((c.factors .bias).1,a)⟩

private def column (c : GradientBoundary.Cell n h k) (uses : ℕ) (a : Unit → Factor n) :
    Column :=
  if uses < 2 then {} else ⟨uses,some (solve (columnCell c (a ())) .bias)⟩

/-- Materialize one search per column with at least two remaining
jobs. Direct zeros and retired coordinates do not create demand.
Singletons and readout weights keep the ordinary search. -/
private def weightProducts (enabled : Bool) (m : Model n h k) (s : Pattern h k)
    (c : GradientBoundary.Cell n h k) (todo direct : Mask n h k) : WeightProducts n h k :=
  if !enabled then {} else
  let needs := fun q => todo.get q && !direct.get q
  let xs := Vector.ofFn fun i : Fin n =>
    column c ((List.finRange h).countP fun j => needs (.weight₁ j i)) (fun _ => axis i)
  let as' := Vector.ofFn fun j : Fin h =>
    column c ((List.finRange k).countP fun l => needs (.weight₂ l j))
      (fun _ => (gate (s.1 j) (first m j)).2)
  let add := fun (t : ℕ × ℕ) (a : Column) =>
    (t.1 + a.uses, t.2 + if a.result.isSome then 1 else 0)
  let counts := as'.foldl add (xs.foldl add (0,0))
  ⟨counts.1,counts.2,fun
    | .weight₁ j i => xs[i].result.map fun z => rescale (firstCoeff m s j) z
    | .weight₂ l j => as'[j].result.map fun z => rescale (secondCoeff m s l) z
    | _ => none⟩

/-- Compute the residual extent at most once outside the coordinate
loop. Inlining here keeps the extent outside the lambdas generated
by `cache` in the compiled evaluator. -/
@[inline]
private def leafValues (m : Model n h k) (s : Pattern h k)
    (cell : GradientBoundary.Cell n h k) (direct : Mask n h k) (biases : ℕ)
    (shared : WeightProducts n h k) :
    Lookup (Coord n h k) QInterval :=
  let err := if biases = 0 then none else some (extent (cell.factors .bias).1 cell.vertices)
  ⟨fun q =>
    if direct.get q then fixed 0 else
    if let some z := shared.get q then z else
    match err with
    | none => solve cell q
    | some e =>
      match biasScale m s q with
      | none => solve cell q
      | some w => rescale w e⟩

def recordLeaf (mode : Mode) (m : Model n h k) (s : Pattern h k) (ps : List (Point n))
    (live : Mask n h k) (b : State n h k) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) : State n h k :=
  let (todo,work) := screenPass mode (decide (mode ≠ .whole)) m ps b live
  let pending := jobs todo
  let cell := leafCell m s ps pending
  let direct := directMask zeros todo cell
  let biases := if reuse then biasJobs todo direct else 0
  let shared := weightProducts weights m s cell todo direct
  let values := leafValues m s cell direct biases shared
  let t := cache (mergeLeaf b.best todo values.get)
  let count := if zeros then jobs direct else 0
  {b with
    work := work, best := some t, leaves := b.leaves+1
    requested := b.requested + jobs live
    solved := b.solved + (pending - count - biases - shared.scaled) + shared.searches
    scaledWeights := b.scaledWeights + shared.scaled
    columnSearches := b.columnSearches + shared.searches
    scaledBiases := b.scaledBiases + biases
    residualScans := b.residualScans + if biases = 0 then 0 else 1
    directZeros := b.directZeros + count
    seedZeros := if b.best.isNone then count else b.seedZeros}

abbrev Visit (n h k r : ℕ) :=
  (Fin r → Bool) → List (Point n) → Mask n h k → State n h k → State n h k

/-- A priority chooses just one bit at a surviving two-sided split.
It may inspect the cut, parent geometry, remaining jobs and incumbent.
It cannot supply bounds, change the mask or discard the other side. -/
abbrev Priority (n h k : ℕ) :=
  Factor n → List (Point n) → Mask n h k → State n h k → Bool

def inactiveFirst : Priority n h k := fun _ _ _ _ => false

/-- Try the active side first to expose nonzero derivative blocks early. -/
def activeFirst : Priority n h k := fun _ _ _ _ => true

/-- Prefer active branches until a feasible strict region has actually
supplied witnesses. An infeasible path does not end this preference. -/
def activeSeed : Priority n h k := fun _ _ _ b => b.best.isNone

/-- Original neuron identity survives deletion of earlier cuts, even
when distinct rows define exactly the same plane. -/
abbrev Neuron (h k : ℕ) := Fin h ⊕ Fin k

/-- At each node choose an index from the remaining boundaries of
the current layer. The list is nonempty by construction. -/
abbrev Selector (n h k : ℕ) := (r : ℕ) → (Fin (r+1) → Neuron h k) →
  (Fin (r+1) → Factor n) →
  List (Point n) → Mask n h k → State n h k → Fin (r+1)

def descending : Selector n h k := fun r _ _ _ _ _ => Fin.last r

/-- Process an identically zero plane first (no strict child), then
forced signs. For crossings prefer comparable margins on both sides.
The ratio measures balance in preactivation, not volume. -/
def boundaryScore (z : QInterval) : ℚ :=
  if z.lo = 0 ∧ z.hi = 0 then 3
  else if 0 ≤ z.lo ∨ z.hi ≤ 0 then 2
  else min (-z.lo) z.hi / max (-z.lo) z.hi

/-- Keep the winning score to evaluate each extent just once. -/
private def best (score : Fin (r+1) → ℚ) (i : Fin (r+1)) (s : ℚ) :
    List (Fin r) → Fin (r+1)
  | [] => i
  | j :: js =>
    let t := score j.castSucc
    if s < t then best score j.castSucc t js else best score i s js

private theorem best_max (score : Fin (r+1) → ℚ) (i k : Fin (r+1)) (js : List (Fin r))
    (h : score k ≤ score i ∨ ∃ j ∈ js, k = j.castSucc) :
    score k ≤ score (best score i (score i) js) := by
  induction js generalizing i with
  | nil => simpa [best] using h
  | cons j js ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left] at h
    rw [best]
    split
    · rename_i lt
      apply ih
      rcases h with le | ⟨rfl⟩ | mem
      · exact .inl (le.trans lt.le)
      · exact .inl le_rfl
      · exact .inr mem
    · rename_i ge
      apply ih
      rcases h with le | ⟨rfl⟩ | mem
      · exact .inl le
      · exact .inl (le_of_not_gt ge)
      · exact .inr mem

/-- Recompute on each clipped region. Break ties by descending index. -/
def balanced : Selector n h k := fun r _ a ps _ _ =>
  let score := fun i => boundaryScore (extent (a i) ps)
  if r = 0 then Fin.last r else
  best score (Fin.last r) (score (Fin.last r)) (List.finRange r).reverse

theorem balanced_max (ids : Fin (r+1) → Neuron h k) (a : Fin (r+1) → Factor n) (ps : List (Point n))
    (live : Mask n h k) (b : State n h k) (i : Fin (r+1)) :
    boundaryScore (extent (a i) ps) ≤
      boundaryScore (extent (a (balanced r ids a ps live b)) ps) := by
  unfold balanced
  dsimp only
  split
  · subst r
    have eq : i = Fin.last 0 := by omega
    rw [eq]
  apply best_max (fun j => boundaryScore (extent (a j) ps))
  cases i using Fin.lastCases <;> simp

/-- Coordinates forced to zero by an inactive unit. The first layer
also gates the corresponding column of the second weight matrix. -/
def gated : Neuron h k → List (Coord n h k)
  | .inl j => .bias₁ j :: (List.finRange n).map (.weight₁ j) ++
      (List.finRange k).map (fun l => .weight₂ l j)
  | .inr l => .bias₂ l :: .output l :: (List.finRange h).map (.weight₂ l)

/-- The coefficient test recognizes every structurally inactive
coordinate, even when both ends of a second-layer weight are off. -/
theorem inactive_zeroProduct (m : Model n h k) (u : Neuron h k)
    (off : Sum.elim s.1 s.2 u = false) {q : Coord n h k} (hq : q ∈ gated u) :
    zeroProduct (forms m s q) = true := by
  rw [zeroProduct_iff]
  cases u with
  | inl j =>
    change s.1 j = false at off
    simp only [gated,List.mem_append,List.mem_cons,List.mem_map] at hq
    rcases hq with (rfl | ⟨i,_,rfl⟩) | ⟨l,_,rfl⟩ <;>
      simp [forms,blocks,blockTable,gate,get,off]
  | inr l =>
    change s.2 l = false at off
    simp only [gated,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨j,_,rfl⟩ <;>
      simp [forms,blocks,blockTable,gate,get,off]

theorem inactive_zero (m : Model n h k) (x : Vec n) (u : Neuron h k)
    (off : Sum.elim s.1 s.2 u = false) {q : Coord n h k} (hq : q ∈ gated u) :
    objective m s x q = 0 := by
  unfold objective
  exact zeroProduct_sound (inactive_zeroProduct m u off hq) x

theorem gated_nodup (u : Neuron h k) : (gated (n := n) u).Nodup := by
  cases u with
  | inl j =>
    simp only [gated,List.nodup_append,List.nodup_cons]
    refine ⟨⟨by simp, List.Nodup.map (by intro i l h; injection h) (List.nodup_finRange _)⟩,
      List.Nodup.map (by intro i l h; injection h) (List.nodup_finRange _),?_⟩
    simp [List.disjoint_left]
  | inr l =>
    simp only [gated,List.nodup_cons]
    exact ⟨by simp,by simp,List.Nodup.map (by intro i j h; injection h) (List.nodup_finRange _)⟩

/-- Live coordinates whose forced zero is already in the incumbent.
This predicts an opportunity on the inactive side. It never retires
a coordinate or asserts that the side has a strict completion. -/
def witnessedZeros (live : Mask n h k) (t : Table n h k) (u : Neuron h k) :=
  (gated u).filter fun q => live.get q && contained (fixed 0) (t.get q)

theorem mem_witnessedZeros (m : Model n h k) (x : Vec n) (u : Neuron h k)
    (off : Sum.elim s.1 s.2 u = false) (live : Mask n h k) (t : Table n h k)
    (q : Coord n h k) :
    q ∈ witnessedZeros live t u ↔ q ∈ gated u ∧ live.get q = true ∧
      (t.get q).Contains (objective m s x q) := by
  by_cases hg : q ∈ gated u
  · rw [inactive_zero m x u off hg]
    simp [witnessedZeros,hg,contained,fixed,QInterval.point,QInterval.Contains]
  simp [witnessedZeros,hg]

/-- Favor the unit with the most live, already witnessed zeros.
Until the first table exists, and on ties, keep descending order.
There is no speculative clipping or extra gradient evaluation. -/
def witnessAware : Selector n h k := fun r ids _ _ live b =>
  if r = 0 then Fin.last r else
  match b.best with
  | none => Fin.last r
  | some t =>
    let score := fun i => ((witnessedZeros live t (ids i)).length : ℚ)
    best score (Fin.last r) (score (Fin.last r)) (List.finRange r).reverse

theorem witnessAware_max (ids : Fin (r+1) → Neuron h k) (a : Fin (r+1) → Factor n)
    (ps : List (Point n)) (live : Mask n h k) (b : State n h k)
    {t : Table n h k} (ht : b.best = some t) (i : Fin (r+1)) :
    (witnessedZeros live t (ids i)).length ≤
      (witnessedZeros live t (ids (witnessAware r ids a ps live b))).length := by
  simp only [witnessAware,ht]
  split
  · subst r
    rw [show i = Fin.last 0 by omega]
  rw [← Nat.cast_le (α := ℚ)]
  apply best_max (fun j => ((witnessedZeros live t (ids j)).length : ℚ))
  cases i using Fin.lastCases <;> simp

/-- Constant-time membership in the block gated by this neuron.
Avoid scanning a list of coordinates at every mask lookup. -/
private def gates : Neuron h k → Coord n h k → Bool
  | .inl j, .weight₁ i _ | .inl j, .bias₁ i | .inl j, .weight₂ _ i => j == i
  | .inr l, .weight₂ i _ | .inr l, .bias₂ i | .inr l, .output i => l == i
  | _, _ => false

private theorem gates_iff (u : Neuron h k) (q : Coord n h k) :
    gates u q = true ↔ q ∈ gated u := by
  cases u <;> cases q <;> simp [gates,gated] <;> exact eq_comm

/-- Drop only live coordinates forced to zero inside the current table.
This mask belongs to the inactive child alone. -/
@[inline]
def inactiveMask (u : Neuron h k) (t : Table n h k) (live : Mask n h k) : Mask n h k :=
  ⟨fun q => live.get q && !(gates u q && contained (fixed 0) (t.get q))⟩

theorem inactiveMask_iff (u : Neuron h k) (t : Table n h k) (live : Mask n h k)
    (q : Coord n h k) :
    (inactiveMask u t live).get q = true ↔
      live.get q = true ∧ q ∉ witnessedZeros live t u := by
  by_cases g : q ∈ gated u
  · cases e : live.get q <;> simp [inactiveMask,witnessedZeros,e,g,(gates_iff u q).mpr g]
  have ne := mt (gates_iff u q).mp g
  simp [inactiveMask,witnessedZeros,g,Bool.eq_false_iff.mpr ne]

/-- Run after clipping but before the next selector, bound or leaf.
Use the incoming table, which may have grown in the first sibling.
With no table the first strict leaf must initialize every coordinate. -/
private def enter (early : Bool) (u : Neuron h k) (v : Bool) (ps : List (Point n))
    (go : Mask n h k → State n h k → State n h k)
    (live : Mask n h k) (b : State n h k) : State n h k :=
  if !early || v || ps.isEmpty then go live b else
  match b.best with
  | none => go live b
  | some t =>
    let count := (witnessedZeros live t u).length
    if count == 0 then go live b else
    let keep := inactiveMask u t live
    let c := {b with zeroRetired := b.zeroRetired + count}
    if (GradientOptimal.coordinates n h k).any keep.get then go keep c
    else {c with finished := c.finished + 1}

/-- Test a genuine split before clipping either child. One-sided
steps keep the same geometry and need no interval pass. -/
private def branch (early : Bool) (u : Neuron h k) (priority : Priority n h k) (mode : Mode) (m : Model n h k)
    (a : Factor n) (changed : Bool)
    (visit : Bool → List (Point n) → Mask n h k → State n h k → State n h k)
    (ps : List (Point n)) (live : Mask n h k) (b : State n h k) : State n h k :=
  let both := ps.any (fun p => decide (0 < GradientClip.eval a p)) &&
    ps.any (fun p => decide (GradientClip.eval a p < 0))
  let (todo,work) := screenPass mode both m ps b live
  if both && !(GradientOptimal.coordinates n h k).any todo.get then {b with work := work, skipped := b.skipped+1}
  else
    let lead := both && priority a ps todo b
    let start := {b with
      work := work
      reordered := b.reordered + if both && changed then 1 else 0
      splits := b.splits + if both then 1 else 0
      activeLeads := b.activeLeads + if lead then 1 else 0}
    let child := fun v c =>
      let pts := advance (signed v a) ps
      enter early u v pts (visit v pts) todo c
    let mid := child lead start
    child (!lead) mid

/-- Delete the chosen boundary before descending. Insert its sign at
the same index when reassembling the mask for the next layer. Each
child can choose its own next cut using its own clipped points. -/
def explore (early : Bool) (pick : Selector n h k) (priority : Priority n h k) (mode : Mode) (m : Model n h k) :
    {r : ℕ} → (Fin r → Neuron h k) → (Fin r → Factor n) → Visit n h k r →
    List (Point n) → Mask n h k → State n h k → State n h k
  | 0, _, _, visit, ps, live, b => if ps.isEmpty then b else visit (fun _ => false) ps live b
  | r+1, ids, a, visit, ps, live, b =>
    if ps.isEmpty then b else
    let i := pick r ids a ps live b
    branch early (ids i) priority mode m (a i) (i != Fin.last r) (fun v =>
      explore early pick priority mode m (r := r) (i.removeNth ids) (fun j => a (i.succAbove j))
        (fun u => visit (i.insertNth v u))) ps live b

def search (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) : State n h k :=
  explore early pick priority mode m Sum.inl (first m) (fun u ps live b =>
    explore early pick priority mode m Sum.inr (GradientSubdivision.next m u)
      (fun v => recordLeaf mode m (u,v) (zeros := zeros) (reuse := reuse) (weights := weights)) ps live b) (points I []) full {}

variable {mode : Mode} {live : Mask n h k} {test : Bool} {b c d : State n h k} {fs : List (Factor n)}

def Found (m : Model n h k) (I : Box Int n) (q : Coord n h k) (v : ℚ) : Prop :=
  ∃ s fs, region I fs = region I (planes m s) ∧
    v ∈ extrema (points I fs) (forms m s q).1 (forms m s q).2

def Valid (m : Model n h k) (I : Box Int n) (b : State n h k) : Prop :=
  ∀ table, b.best = some table → ∀ q,
    Found m I q (table.get q).lo ∧ Found m I q (table.get q).hi

def Includes (b : State n h k) (q : Coord n h k) (v : ℝ) : Prop :=
  ∃ table, b.best = some table ∧ (table.get q).Contains v

def Covered (m : Model n h k) (b : State n h k) (s : Pattern h k) (x : Vec n) :=
  ∀ q, Includes b q (objective m s x q)

def CoveredOn (live : Mask n h k) (m : Model n h k) (b : State n h k)
    (s : Pattern h k) (x : Vec n) :=
  ∀ q, live.get q = true → Includes b q (objective m s x q)

private structure Step (m : Model n h k) (I : Box Int n) (b c : State n h k) : Prop where
  valid : Valid m I c
  grows : ∀ q v, Includes b q v → Includes c q v

private theorem Step.keep (hb : Valid m I b) (he : c.best = b.best) : Step m I b c := by
  exact ⟨by unfold Valid; rw [he]; exact hb,by unfold Includes; rw [he]; exact fun _ _ h => h⟩

private theorem Step.trans (h : Step m I b c) (g : Step m I c d) : Step m I b d :=
  ⟨g.valid,fun q v hv => g.grows q v (h.grows q v hv)⟩

theorem dominated_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    (hd : dominated m ps b = true) : Covered m b s x := by
  unfold dominated at hd
  split at hd <;> try contradiction
  rename_i table he
  intro q
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp hd q (GradientOptimal.mem_coordinates q))
  have h := envelope_sound hx hs q
  exact ⟨table,he,(Rat.cast_le.mpr hl).trans h.1,h.2.trans (Rat.cast_le.mpr hu)⟩

/-- No descendant can reactivate a coordinate retired by an ancestor. -/
theorem screen_subset (q : Coord n h k)
    (h : (screen mode test m ps b live).get q = true) : live.get q = true := by
  unfold screen screenPass at h
  split at h
  · exact h
  split at h
  · split at h <;> first | exact h | contradiction
  cases he : b.best with
  | none => simpa [he] using h
  | some t =>
    by_contra hn
    by_cases hm : mode = .adaptive <;> simp [he,hm,cache_get,hn] at h

/-- With the same incoming mask and witnesses, adaptive screening
retains every job retained by the full quadratic screen and only jobs
that the affine screen would retain. This compares a single node. -/
theorem screen_between (q : Coord n h k) :
    let kept := fun mode => (screen mode test m ps b live).get q = true
    (kept .quadratic → kept .adaptive) ∧ (kept .adaptive → kept .affine) := by
  cases test
  · exact ⟨id,id⟩
  cases he : b.best with
  | none => simp [screen,screenPass,he]
  | some t =>
    by_cases hq : live.get q = true
    · simp [screen,screenPass,he,hq,cache_get,screenBounds,quadraticEnvelope]
      let z := (trials m ps).get q
      change (contained (z.choose (contained z.old (t.get q))) (t.get q) = false →
          (decideTrial z (t.get q)).live = true) ∧
        ((decideTrial z (t.get q)).live = true → contained z.old (t.get q) = false)
      cases h : contained z.old (t.get q)
      · simp only [decideTrial,h,Bool.false_eq_true,if_false,implies_true,and_true]
        intro miss
        split
        · rfl
        split
        · rfl
        simp [miss]
      simp [Trial.choose,decideTrial,h]
    simp [screen,screenPass,he,hq,cache_get]

/-- Every retirement is justified by existing witnesses, including
when other coordinates still require a split. -/
theorem screen_sound (hx : Supported ps x) (hs : x ∈ region I (planes m s))
    {q : Coord n h k} (hq : live.get q = true)
    (hd : (screen mode test m ps b live).get q ≠ true) :
    Includes b q (objective m s x q) := by
  unfold screen screenPass at hd
  split at hd
  · contradiction
  split at hd
  · split at hd
    · rename_i h
      exact dominated_sound hx hs h q
    contradiction
  cases he : b.best with
  | none => simp [he,hq] at hd
  | some table =>
    by_cases hm : mode = .adaptive
    · simp only [he,hm,if_true,cache_get,hq] at hd
      exact ⟨table,he,decideTrial_sound hx hs q (table.get q) hd⟩
    simp [he,hm,cache_get,hq,contained] at hd
    have h := screenBounds_sound mode hx hs table q
    exact ⟨table,he,(Rat.cast_le.mpr hd.1).trans h.1,h.2.trans (Rat.cast_le.mpr hd.2)⟩

private theorem solve_spec (cell : GradientBoundary.Cell n h k) (q : Coord n h k)
    (hn : cell.vertices ≠ []) :
    let xs := extrema cell.vertices (cell.factors q).1 (cell.factors q).2
    let v := solve cell q
    v.lo ∈ xs ∧ v.hi ∈ xs ∧ ∀ z ∈ xs, v.lo ≤ z ∧ z ≤ v.hi := by
  have eq (z : ℚ) : GradientPruning.Witness (GradientPruning.regions [cell] q) z ↔
      z ∈ extrema cell.vertices (cell.factors q).1 (cell.factors q).2 := by
    simp [GradientPruning.Witness,GradientPruning.regions,GradientPruning.segment,
      extrema,along]
    constructor
    · rintro ⟨_,_,⟨p,hp,rfl,rfl⟩,_,_,⟨q,hq,rfl,rfl⟩,hz⟩
      exact ⟨p,hp,q,hq,hz⟩
    rintro ⟨p,hp,q,hq,hz⟩
    exact ⟨_,_,⟨p,hp,rfl,rfl⟩,_,_,⟨q,hq,rfl,rfl⟩,hz⟩
  unfold solve
  split
  · rename_i he
    unfold GradientPruning.search at he
    split at he <;> try contradiction
    rename_i hem
    simp [GradientPruning.regions,hn] at hem
  rename_i st he
  obtain ⟨ok,h⟩ := GradientPruning.search_spec he
  exact ⟨(eq _).mp ok.lower,(eq _).mp ok.upper,fun z hz => h z ((eq z).mpr hz)⟩

/-- The shortcut gives exactly the result of the ordinary segment
search. A nonempty leaf is required to supply endpoint witnesses. -/
theorem solve_zero (cell : GradientBoundary.Cell n h k) (q : Coord n h k)
    (hn : cell.vertices ≠ []) (hz : zeroProduct (cell.factors q) = true) :
    solve cell q = fixed 0 := by
  have h := zeroProduct_sound hz
  obtain ⟨l,u,_⟩ := solve_spec cell q hn
  have lo := extrema_zero h l
  have hi := extrema_zero h u
  generalize solve cell q = z at *
  cases z
  simp_all only [fixed,QInterval.point,Int.cast_zero]

/-- The extrema of any product search bound every segment value,
and each endpoint is a value on some segment. -/
private theorem solve_contains (c : GradientBoundary.Cell n h k) (q : Coord n h k)
    (hn : c.vertices ≠ []) {p r : Point n} (hp : p ∈ c.vertices) (hr : r ∈ c.vertices)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let y := mix (real p) (real r) t
    (solve c q).Contains (val (c.factors q).1 y * val (c.factors q).2 y) := by
  obtain ⟨_,_,h⟩ := solve_spec c q hn
  have seg := (GradientClip.segment_exact (c.factors q).1 (c.factors q).2 p r).encloses t ht
  exact ⟨(Rat.cast_le.mpr (h _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr
    ⟨r,hr,List.mem_cons_self⟩⟩)).1).trans seg.1,
    seg.2.trans (Rat.cast_le.mpr (h _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr
      ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)).2)⟩

private theorem attained {a b : Factor n} {z : ℚ} (hz : z ∈ extrema ps a b) :
    ∃ p ∈ ps, ∃ r ∈ ps, ∃ t ∈ Set.Icc (0:ℝ) 1,
      let y := mix (real p) (real r) t
      val a y * val b y = z := by
  obtain ⟨p,hp,h₁⟩ := List.mem_flatMap.mp hz
  obtain ⟨r,hr,h₂⟩ := List.mem_flatMap.mp h₁
  refine ⟨p,hp,r,hr,?_⟩
  have seg := GradientClip.segment_exact a b p r
  rcases List.mem_cons.mp h₂ with rfl | h₂
  · exact seg.lower
  cases List.mem_singleton.mp h₂
  exact seg.upper

/-- Scaling a full product by a signed row coefficient preserves all
interior witnesses, even when the two extrema exchange roles. -/
theorem solve_product (c d : GradientBoundary.Cell n h k) (q : Coord n h k)
    (hn : c.vertices ≠ []) (same : d.vertices = c.vertices) (w : Int)
    (he : ∀ x, val (c.factors q).1 x * val (c.factors q).2 x =
      w * (val (d.factors .bias).1 x * val (d.factors .bias).2 x)) :
    solve c q = rescale w (solve d .bias) := by
  have hd : d.vertices ≠ [] := same ▸ hn
  obtain ⟨hl,hu,_⟩ := solve_spec c q hn
  obtain ⟨dl,du,_⟩ := solve_spec d .bias hd
  have inside (z : ℚ) (hz : z ∈ extrema c.vertices (c.factors q).1 (c.factors q).2) :
      (rescale w (solve d .bias)).Contains z := by
    obtain ⟨p,hp,r,hr,t,ht,eq⟩ := attained hz
    rw [← eq,he]
    exact rescale_mem (solve_contains d .bias hd (same ▸ hp) (same ▸ hr) ht) _
  have hit (z : ℚ) (hz : z ∈ extrema d.vertices (d.factors .bias).1 (d.factors .bias).2) :
      (solve c q).Contains ((w:ℚ)*z : ℚ) := by
    obtain ⟨p,hp,r,hr,t,ht,eq⟩ := attained hz
    rw [Rat.cast_mul,Rat.cast_intCast,← eq,← he]
    exact solve_contains c q hn (same ▸ hp) (same ▸ hr) ht
  have l := hit _ dl
  have r := hit _ du
  have lo := le_antisymm (le_min (Rat.cast_le.mp l.1) (Rat.cast_le.mp r.1))
    (Rat.cast_le.mp (inside _ hl).1)
  have hi := le_antisymm (Rat.cast_le.mp (inside _ hu).2)
    (max_le (Rat.cast_le.mp l.2) (Rat.cast_le.mp r.2))
  generalize solve c q = b at *
  cases b
  simp only [rescale,QInterval.hull,QInterval.point,QInterval.mk.injEq]
  exact ⟨lo,hi⟩

/-- On a nonempty leaf a scaled affine objective has exactly the
extrema given by its listed vertices, including negative scales. -/
theorem solve_scaled (cell : GradientBoundary.Cell n h k) (q : Coord n h k)
    (hn : cell.vertices ≠ []) (a : Factor n) (w : Int)
    (he : ∀ x, val (cell.factors q).1 x * val (cell.factors q).2 x = w * val a x) :
    solve cell q = rescale w (extent a cell.vertices) := by
  obtain ⟨hl,hu,h⟩ := solve_spec cell q hn
  let u := (cell.factors q).1
  let v := (cell.factors q).2
  have mem (p : Point n) (hp : p ∈ cell.vertices) :
      (extent a cell.vertices).Contains (val a (real p)) := by
    rw [← eval_eq]
    exact spanOf_mem _ hp
  have inside (z : ℚ) (hz : z ∈ extrema cell.vertices u v) :
      (rescale w (extent a cell.vertices)).Contains z := by
    obtain ⟨p,hp,r,hr,t,ht,eq⟩ := attained hz
    rw [← eq,he]
    apply rescale_mem
    rw [mix_val]
    exact convex_Icc _ _ (mem p hp) (mem r hr) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have vertex (p : Point n) (hp : p ∈ cell.vertices) :
      (solve cell q).Contains ((w:ℝ) * (GradientClip.eval a p:ℝ)) := by
    rw [eval_eq,← he,← show mix (real p) (real p) 0 = real p by ext i; simp [mix]]
    exact solve_contains cell q hn hp hp (by simp)
  obtain ⟨⟨p,hp,ep⟩,⟨r,hr,er⟩⟩ := extent_witness a hn
  have l := vertex p hp
  have r' := vertex r hr
  rw [ep,← Rat.cast_intCast,← Rat.cast_mul] at l
  rw [er,← Rat.cast_intCast,← Rat.cast_mul] at r'
  have lo := le_antisymm (le_min (Rat.cast_le.mp l.1) (Rat.cast_le.mp r'.1))
    (Rat.cast_le.mp (inside _ hl).1)
  have hi := le_antisymm (Rat.cast_le.mp (inside _ hu).2)
    (max_le (Rat.cast_le.mp l.2) (Rat.cast_le.mp r'.2))
  generalize solve cell q = b at *
  cases b
  simp only [rescale,QInterval.hull,QInterval.point,QInterval.mk.injEq]
  exact ⟨lo,hi⟩

private theorem weightProducts_correct (m : Model n h k) (s : Pattern h k)
    (hn : ps ≠ []) (todo direct : Mask n h k) (weights : Bool) (q : Coord n h k) {z : QInterval} :
    let c : GradientBoundary.Cell n h k := ⟨ps,forms m s⟩
    (weightProducts weights m s c todo direct).get q = some z → z = solve c q := by
  intro c hz
  cases weights
  · simp [weightProducts] at hz
  cases q <;> simp [weightProducts,get] at hz
  case weight₁ j i =>
    unfold column at hz
    split at hz <;> simp at hz
    subst z
    exact (solve_product c (columnCell c (axis i)) _ hn rfl _ (first_product m s j i)).symm
  case weight₂ l j =>
    unfold column at hz
    split at hz <;> simp at hz
    subst z
    exact (solve_product c (columnCell c (gate (s.1 j) (first m j)).2) _ hn rfl _
      (second_product m s l j)).symm

private theorem leafValues_eq (m : Model n h k) (s : Pattern h k)
    (hn : ps ≠ []) (todo : Mask n h k) (zeros : Bool) (biases : ℕ) (weights : Bool) :
    let cell : GradientBoundary.Cell n h k := ⟨ps,forms m s⟩
    (leafValues m s cell (directMask zeros todo cell) biases
      (weightProducts weights m s cell todo (directMask zeros todo cell))).get = solve cell := by
  intro cell
  funext q
  simp only [leafValues]
  split
  · rename_i hit
    apply (solve_zero cell q hn _).symm
    cases zeros <;> simp [directMask,cache_get] at hit
    exact hit.2
  split
  · rename_i z hz
    exact weightProducts_correct m s hn todo _ weights q hz
  by_cases noBias : biases = 0
  · simp [noBias]
  simp only [noBias,if_false]
  split
  · rfl
  rename_i w hw
  exact (solve_scaled cell q hn _ w (biasScale_spec m s q hw)).symm

theorem recordLeaf_best (mode : Mode) (m : Model n h k) (s : Pattern h k)
    (hn : ps ≠ []) (live : Mask n h k) (b : State n h k) (zeros : Bool) (reuse : Bool := false) (weights : Bool := false) :
    (recordLeaf mode m s ps live b zeros reuse weights).best =
      (recordLeaf mode m s ps live b).best := by
  let cell : GradientBoundary.Cell n h k := ⟨ps,forms m s⟩
  let todo := screen mode (decide (mode ≠ .whole)) m ps b live
  let biases := if reuse then biasJobs todo (directMask zeros todo cell) else 0
  have eq := (leafValues_eq m s hn todo zeros biases weights).trans
    (leafValues_eq m s hn todo false 0 false).symm
  simp only [recordLeaf,leafCell_eq]
  exact congrArg (fun f => some (cache (mergeLeaf b.best todo f))) eq

private theorem leaf_spec (zeros reuse weights : Bool) (hb : Valid m I b) (same : region I fs = region I (planes m s))
    (hn : points I fs ≠ []) :
    let out := recordLeaf mode m s (points I fs) live b zeros reuse weights
    Step m I b out ∧ ∀ x ∈ region I fs, CoveredOn live m out s x := by
  let cell : GradientBoundary.Cell n h k := ⟨points I fs,forms m s⟩
  have hs (q) := solve_spec cell q hn
  let todo := screen mode (decide (mode ≠ .whole)) m (points I fs) b live
  let f := update b.best todo cell
  let out := recordLeaf mode m s (points I fs) live b zeros reuse weights
  have ho : out.best = some (cache f) := by
    unfold out
    rw [recordLeaf_best mode m s hn live b zeros reuse weights]
    simp only [recordLeaf,leafCell_eq]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro tab ht q
    cases Option.some.inj (ht.symm.trans ho)
    rw [cache_get]
    have lo : Found m I q (solve cell q).lo := ⟨s,fs,same,(hs q).1⟩
    have hi : Found m I q (solve cell q).hi := ⟨s,fs,same,(hs q).2.1⟩
    unfold f update mergeLeaf
    split
    · exact ⟨lo,hi⟩
    rename_i old he
    obtain ⟨l,u⟩ := hb old he q
    split
    case isFalse => exact ⟨l,u⟩
    simp only [QInterval.hull]
    exact ⟨(min_choice (old.get q).lo (solve cell q).lo).elim
      (fun e => e.symm ▸ l) (fun e => e.symm ▸ lo),
      (max_choice (old.get q).hi (solve cell q).hi).elim
      (fun e => e.symm ▸ u) (fun e => e.symm ▸ hi)⟩
  · rintro q v ⟨tab,ht,hv⟩
    refine ⟨_,ho,?_⟩
    rw [cache_get]
    simp only [f,update,mergeLeaf,ht]
    split
    · exact hull_encloses (.inl hv)
    exact hv
  intro y hy q hq
  by_cases keep : todo.get q = true
  case neg =>
    have hp := hy
    rw [same] at hp
    obtain ⟨tab,ht,hv⟩ := screen_sound (support hy) hp hq keep
    refine ⟨_,ho,?_⟩
    rw [cache_get]
    simpa only [f,update,mergeLeaf,ht,if_neg keep] using hv
  obtain ⟨l,hl,u,hu,a,g⟩ := extrema_cover hy (forms m s q).1 (forms m s q).2
  have hv : (solve cell q).Contains (objective m s y q) :=
    ⟨(Rat.cast_le.mpr ((hs q).2.2 l hl).1).trans a,g.trans (Rat.cast_le.mpr ((hs q).2.2 u hu).2)⟩
  refine ⟨_,ho,?_⟩
  rw [cache_get]
  unfold f update mergeLeaf
  split
  · exact hv
  rw [if_pos keep]
  exact hull_encloses (.inr hv)

/-- The continuation must be correct for every nonempty completion,
including any incoming incumbent produced by an earlier sibling. -/
private def Ready (m : Model n h k) (I : Box Int n) (fs : List (Factor n))
    (a : Fin r → Factor n) (visit : Visit n h k r)
    (P : Pattern h k → Vec n → Prop) (route : Pattern h k → Fin r → Bool) : Prop :=
  ∀ u gs live b, Valid m I b →
    region I gs = region I (constraints a u ++ fs) →
    points I gs ≠ [] →
    let out := visit u (points I gs) live b
    Step m I b out ∧ ∀ s x, P s x → route s = u → CoveredOn live m out s x

private theorem region_append_eq {gs : List (Factor n)} (same : region I fs = region I gs)
    (ls : List (Factor n)) : region I (ls ++ fs) = region I (ls ++ gs) := by
  have eq (ys : List (Factor n)) (y : Vec n) :
      y ∈ region I (ls ++ ys) ↔ y ∈ region I ys ∧ ∀ f ∈ ls, 0 < val f y := by
    simp [region,List.mem_append,or_imp,forall_and,and_assoc,and_comm,and_left_comm]
  ext y
  rw [eq,eq,same]

/-- Insert a selected sign back into its original coordinate. The
strict region is unchanged even if clipping lists differ. -/
theorem insert_region (a : Fin (r+1) → Factor n) (i : Fin (r+1)) (v : Bool)
    (u : Fin r → Bool) :
    region I (constraints (fun j => a (i.succAbove j)) u ++ signed v (a i) :: fs) =
      region I (constraints a (i.insertNth v u) ++ fs) := by
  have mem {l : ℕ} (z : Fin l → Factor n) (w : Fin l → Bool) (ds : List (Factor n)) (y : Vec n) :
      y ∈ region I (constraints z w ++ ds) ↔ y ∈ region I ds ∧
        ∀ j, 0 < val (signed (w j) (z j)) y := by
    simp [region,constraints,List.mem_append,or_imp,forall_and,and_assoc,and_comm,and_left_comm]
  ext y
  rw [mem,mem]
  simp only [Fin.forall_iff_succAbove i,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  simp [region,and_comm,and_assoc,and_left_comm]

theorem inactiveMask_sound (u : Neuron h k) (off : Sum.elim s.1 s.2 u = false)
    {t : Table n h k} (ht : b.best = some t) {q : Coord n h k}
    (hq : live.get q = true) (hd : (inactiveMask u t live).get q ≠ true) :
    Includes b q (objective m s x q) := by
  have mem : q ∈ witnessedZeros live t u := by
    by_contra no
    exact hd ((inactiveMask_iff u t live q).mpr ⟨hq,no⟩)
  exact ⟨t,ht,((mem_witnessedZeros m x u off live t q).mp mem).2.2⟩

private theorem enter_spec (early : Bool) (u : Neuron h k) (v : Bool) (ps : List (Point n))
    (go : Mask n h k → State n h k → State n h k) (P : Pattern h k → Vec n → Prop)
    (sign : ∀ s x, P s x → Sum.elim s.1 s.2 u = v) (hb : Valid m I b)
    (run : ∀ l c, Valid m I c → Step m I c (go l c) ∧
      ∀ s x, P s x → CoveredOn l m (go l c) s x) :
    let out := enter early u v ps go live b
    Step m I b out ∧ ∀ s x, P s x → CoveredOn live m out s x := by
  unfold enter
  split
  · exact run live b hb
  rename_i h
  have off : v = false := by cases v <;> simp_all
  split
  · exact run live b hb
  · rename_i t ht
    simp only
    split
    · exact run live b hb
    let keep := inactiveMask u t live
    let c := {b with zeroRetired := b.zeroRetired + (witnessedZeros live t u).length}
    have init : Step m I b c := .keep hb rfl
    have covered (s x) (hs : P s x) (q) (hq : live.get q = true)
        (hd : keep.get q ≠ true) : Includes b q (objective m s x q) :=
      inactiveMask_sound u ((sign s x hs).trans off) ht hq hd
    split
    · have r := run keep c init.valid
      have step := init.trans r.1
      refine ⟨step,?_⟩
      intro s x hs q hq
      by_cases keepq : keep.get q = true
      · exact r.2 s x hs q keepq
      exact step.grows q _ (covered s x hs q hq keepq)
    · rename_i done
      refine ⟨.keep hb rfl,?_⟩
      intro s x hs q hq
      apply covered s x hs q hq
      intro yes
      exact done (List.any_eq_true.mpr ⟨q,GradientOptimal.mem_coordinates q,yes⟩)

private theorem explore_spec (early : Bool) (pick : Selector n h k) (priority : Priority n h k) (mode : Mode)
    (ids : Fin r → Neuron h k) (a : Fin r → Factor n) (visit : Visit n h k r)
    (P : Pattern h k → Vec n → Prop) (route : Pattern h k → Fin r → Bool)
    (tags : ∀ s j, Sum.elim s.1 s.2 (ids j) = route s j)
    (hp : ∀ s x, P s x → x ∈ region I (planes m s) ∧
      x ∈ region I (constraints a (route s) ++ fs))
    (hv : Ready m I fs a visit P route) (hb : Valid m I b) :
    let out := explore early pick priority mode m ids a visit (points I fs) live b
    Step m I b out ∧ ∀ s x, P s x → CoveredOn live m out s x := by
  induction r generalizing fs live b P with
  | zero =>
    have eq (u : Fin 0 → Bool) : constraints a u ++ fs = fs := by simp [constraints]
    rw [explore]
    split
    · rename_i he
      refine ⟨.keep hb rfl,?_⟩
      intro s x hs
      have hx := (hp s x hs).2
      rw [eq] at hx
      obtain ⟨_,hm,_⟩ := support hx 0
      exact (List.ne_nil_of_mem hm (List.isEmpty_iff.mp he)).elim
    rename_i hn
    have h := hv (fun _ => false) fs live b hb (by rw [eq]) (by simpa using hn)
    exact ⟨h.1,fun s x hs => h.2 s x hs (funext fun i => Fin.elim0 i)⟩
  | succ r ih =>
    let qs := points I fs
    let i := pick r ids a qs live b
    let rest := fun j => a (i.succAbove j)
    let tail := fun s => i.removeNth (route s)
    have sub (s x) (hs : P s x) : x ∈ region I fs :=
      ⟨(hp s x hs).2.1,fun f hf => (hp s x hs).2.2 f (List.mem_append.mpr (.inr hf))⟩
    let next := fun v => explore early pick priority mode m (i.removeNth ids) rest
      (fun u => visit (i.insertNth v u))
    have child (v : Bool) (jobs : Mask n h k) (c : State n h k) (hc : Valid m I c) :
        let out := next v (advance (signed v (a i)) qs) jobs c
        Step m I c out ∧ ∀ s x, P s x → route s i = v → CoveredOn jobs m out s x := by
      let Q := fun s x => P s x ∧ route s i = v
      let ds := signed v (a i) :: fs
      have path (s x) (hs : Q s x) : x ∈ region I (planes m s) ∧
          x ∈ region I (constraints rest (tail s) ++ ds) := by
        have e : i.insertNth v (tail s) = route s :=
          Fin.insertNth_eq_iff.mpr ⟨hs.2.symm,rfl⟩
        rw [show region I (constraints rest (tail s) ++ ds) = _ from
          insert_region a i v (tail s),e]
        exact hp s x hs.1
      have ready : Ready m I ds rest (fun u => visit (i.insertNth v u)) Q tail := by
        intro u gs l t ht eq hn
        have h := hv (i.insertNth v u) gs l t ht (eq.trans (insert_region a i v u)) hn
        exact ⟨h.1,fun s x hs he => h.2 s x hs.1 (Fin.eq_insertNth_iff.mpr ⟨hs.2,he⟩)⟩
      have h := ih (live := jobs) (i.removeNth ids) rest _ Q tail
        (fun s j => tags s (i.succAbove j)) path ready hc
      exact ⟨h.1,fun s x hs he => h.2 s x ⟨hs,he⟩⟩
    rw [explore]
    split
    · rename_i he
      refine ⟨.keep hb rfl,?_⟩
      intro s x hs
      obtain ⟨_,hm,_⟩ := support (sub s x hs) 0
      exact (List.ne_nil_of_mem hm (List.isEmpty_iff.mp he)).elim
    let both := qs.any (fun p => decide (0 < GradientClip.eval (a i) p)) &&
      qs.any (fun p => decide (GradientClip.eval (a i) p < 0))
    let todo := screen mode both m qs b live
    have dropped (s x) (hs : P s x) (q) (hq : live.get q = true)
        (hd : todo.get q ≠ true) : Includes b q (objective m s x q) :=
      screen_sound (support (sub s x hs)) (hp s x hs).1 hq hd
    simp only [branch]
    split
    · rename_i stop
      refine ⟨.keep hb rfl,?_⟩
      intro s x hs q hq
      apply dropped s x hs q hq
      intro he
      have yes : (GradientOptimal.coordinates n h k).any todo.get = true :=
        List.any_eq_true.mpr ⟨q,GradientOptimal.mem_coordinates q,he⟩
      rw [Bool.and_eq_true] at stop
      have no : (!(GradientOptimal.coordinates n h k).any todo.get) = true := stop.2
      simp [yes] at no
    let lead := both && priority (a i) qs todo b
    let start := {b with
      work := (screenPass mode both m qs b live).2
      reordered := b.reordered + if both && (i != Fin.last r) then 1 else 0
      splits := b.splits + if both then 1 else 0
      activeLeads := b.activeLeads + if lead then 1 else 0}
    have init : Step m I b start := .keep hb rfl
    have descend (v : Bool) (c : State n h k) (hc : Valid m I c) :=
      enter_spec (live := todo) early (ids i) v (advance (signed v (a i)) qs)
        (next v (advance (signed v (a i)) qs)) (fun s x => P s x ∧ route s i = v)
        (fun s _ hs => (tags s i).trans hs.2) hc (fun l t ht =>
          let h := child v l t ht
          ⟨h.1,fun s x hs => h.2 s x hs.1 hs.2⟩)
    have firstChild := descend lead start init.valid
    have late := descend (!lead) _ firstChild.1.valid
    have step := init.trans (firstChild.1.trans late.1)
    refine ⟨step,?_⟩
    intro s x hs q hq
    by_cases keep : todo.get q = true
    case neg => exact step.grows q _ (dropped s x hs q hq keep)
    by_cases he : route s i = lead
    · exact late.1.grows q _ (firstChild.2 s x ⟨hs,he⟩ q keep)
    exact late.2 s x ⟨hs,Bool.eq_not_of_ne he⟩ q keep


/-- Every retained endpoint comes from a complete feasible pattern.
Every strict input is covered, including those below skipped nodes. -/
theorem search_spec (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    Valid m I (search m I mode priority pick early zeros reuse weights) ∧
    ∀ s x, x ∈ region I (planes m s) → Covered m (search m I mode priority pick early zeros reuse weights) s x := by
  have path (s : Pattern h k) (x : Vec n) (hs : x ∈ region I (planes m s)) :
      x ∈ region I (constraints (first m) s.1 ++ []) := by
    rw [List.append_nil]
    exact ⟨hs.1,fun f hf => hs.2 f (List.mem_append.mpr (.inl hf))⟩
  let visit : Visit n h k h := fun u ps live b => explore early pick priority mode m Sum.inr (GradientSubdivision.next m u)
    (fun v => recordLeaf mode m (u,v) (zeros := zeros) (reuse := reuse) (weights := weights)) ps live b
  have hv : Ready m I [] (first m) visit (fun s x => x ∈ region I (planes m s)) Prod.fst := by
    intro u gs live b hb same _
    rw [List.append_nil] at same
    let P := fun s x => x ∈ region I (planes m s) ∧ s.1 = u
    have hp (s x) (hs : P s x) : x ∈ region I (planes m s) ∧
        x ∈ region I (constraints (GradientSubdivision.next m u) s.2 ++ gs) := by
      rw [region_append_eq same]
      refine ⟨hs.1,?_⟩
      rw [← hs.2]
      exact (GradientSubdivision.same_region s).symm ▸ hs.1
    have ready : Ready m I gs (GradientSubdivision.next m u)
        (fun v => recordLeaf mode m (u,v) (zeros := zeros) (reuse := reuse) (weights := weights)) P Prod.snd := by
      intro v ls active c hc eq hn
      rw [region_append_eq same] at eq
      have final : region I ls = region I (planes m (u,v)) :=
        eq.trans (GradientSubdivision.same_region (u,v))
      have h := leaf_spec (mode := mode) (live := active) zeros reuse weights hc final hn
      refine ⟨h.1,?_⟩
      rintro ⟨w,z⟩ x ⟨hs,rfl⟩ rfl
      exact h.2 _ (by rw [final]; exact hs)
    have h := explore_spec (live := live) early pick priority mode Sum.inr _ _ P _ (fun _ _ => rfl) hp ready hb
    exact ⟨h.1,fun s x hs he => h.2 s x ⟨hs,he⟩⟩
  have h := explore_spec (live := full) early pick priority mode Sum.inl _ _ _ _
    (fun _ _ => rfl) (fun s x hs => ⟨hs,path s x hs⟩) hv
    (b := {}) (by simp [Valid])
  exact ⟨h.1.valid,fun s x hs q => h.2 s x hs q rfl⟩

def endpoints (b : State n h k) (q : Coord n h k) : List Ratio :=
  match b.best with
  | none => []
  | some tab => [ratio (tab.get q).lo,ratio (tab.get q).hi]

theorem exact_search (hi : InputBox D I) (hm : Represents scale m θ t) (q : Coord n h k)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    ExactList (endpoints (search m I mode priority pick early zeros reuse weights) q) (closure (rangeOf (regular θ D) θ t q)) := by
  obtain ⟨ok,h⟩ := search_spec m I mode priority pick early zeros reuse weights
  constructor
  · intro z hz
    unfold endpoints at hz
    split at hz <;> try contradiction
    rename_i tab ht
    obtain ⟨l,u⟩ := ok tab ht q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · obtain ⟨s,_,same,h⟩ := l
      exact GradientBoundary.candidate_limit hi hm q s same h
    obtain ⟨s,_,same,h⟩ := u
    exact GradientBoundary.candidate_limit hi hm q s same h
  apply GradientBoundary.close_bounds
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨s,hs⟩ := GradientBoundary.pattern_cover hi hm hy
  obtain ⟨tab,ht,hv⟩ := h s _ hs q
  unfold endpoints
  rw [ht]
  refine ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  rw [GradientBoundary.ratio_val,GradientBoundary.ratio_val,
    ← (GradientBoundary.pattern_sound hm hy.1 hs).2 q]
  exact hv

inductive Plan (n h k : ℕ) where
  | stable (f : Coord n h k → Factor n × Factor n)
  | divided (result : State n h k)

@[nospecialize]
def plan {M : Type → Type} [Monad M] (m : Model n h k) (I : Box Int n)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) : M (Plan n h k) := do
  let some f ← factors m I | return .divided (search m I mode priority pick early zeros reuse weights)
  return .stable f

def source (I : Box Int n) : Plan n h k → Coord n h k → List Ratio
  | .stable f => GradientSubdivision.source I (.stable f)
  | .divided b => endpoints b

def evaluate (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    Option (List (Bounds Word)) :=
  finish (source I (plan (M := Id) m I mode priority pick early zeros reuse weights))

private theorem includes_found (hi : low I ≤ high I) {q : Coord n h k} {v : ℚ}
    (hv : Found m I q v) (mode : Mode) (priority : Priority n h k)
    (pick : Selector n h k) (early zeros reuse weights : Bool) : Includes (search m I mode priority pick early zeros reuse weights) q v := by
  obtain ⟨s,_,same,hs⟩ := hv
  have h := extrema_limit hi hs
  rw [same] at h
  have closed : IsClosed {z | Includes (search m I mode priority pick early zeros reuse weights) q z} := by
    unfold Includes
    cases (search m I mode priority pick early zeros reuse weights).best with
    | none => simp
    | some tab =>
      simp
      change IsClosed (Set.Icc ((tab.get q).lo : ℝ) ((tab.get q).hi : ℝ))
      exact isClosed_Icc
  refine closure_minimal ?_ closed h
  rintro _ ⟨x,hx,rfl⟩
  exact (search_spec m I mode priority pick early zeros reuse weights).2 s x hx q

/-- All traversals return identical rational extrema, even when
the strict domain is empty or an extremum would overflow binary64. -/
theorem endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (q : Coord n h k)
    (mode : Mode := .selective) (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    endpoints (search m I mode priority pick early zeros reuse weights) q = endpoints (search m I .whole) q := by
  have compare (a b : Mode) (p r : Priority n h k) (f g : Selector n h k)
      (ea eb za zb ra rb wa wb : Bool) (ta : Table n h k)
      (ha : (search m I a p f ea za ra wa).best = some ta) :
      ∃ tb, (search m I b r g eb zb rb wb).best = some tb ∧
        (tb.get q).lo ≤ (ta.get q).lo ∧ (ta.get q).hi ≤ (tb.get q).hi := by
    obtain ⟨l,u⟩ := (search_spec m I a p f ea za ra wa).1 ta ha q
    obtain ⟨tb,hb,hl⟩ := includes_found hi l b r g eb zb rb wb
    obtain ⟨tc,hc,hu⟩ := includes_found hi u b r g eb zb rb wb
    cases Option.some.inj (hb.symm.trans hc)
    exact ⟨_,hb,Rat.cast_le.mp hl.1,Rat.cast_le.mp hu.2⟩
  unfold endpoints
  cases ha : (search m I mode priority pick early zeros reuse weights).best with
  | none =>
    cases hb : (search m I .whole).best with
    | none => rfl
    | some tb =>
      obtain ⟨_,he,_⟩ := compare .whole mode inactiveFirst priority descending pick false early false zeros false reuse false weights tb hb
      rw [ha] at he
      contradiction
  | some ta =>
    obtain ⟨tb,hb,l,u⟩ := compare mode .whole priority inactiveFirst pick descending early false zeros false reuse false weights false ta ha
    obtain ⟨tc,hc,l',u'⟩ := compare .whole mode inactiveFirst priority descending pick false early false zeros false reuse false weights tb hb
    cases Option.some.inj (ha.symm.trans hc)
    simp only [hb,le_antisymm l' l,le_antisymm u u']

/-- Compare priorities before any rounding, including when both
traversals have an empty strict domain. -/
theorem priority_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (p r : Priority n h k) (q : Coord n h k) :
    endpoints (search m I mode p) q = endpoints (search m I mode r) q :=
  (endpoints_eq m hi q mode p).trans (endpoints_eq m hi q mode r).symm

/-- The order of clipping may affect the point lists, but each
coordinate has the same rational endpoints before rounding. -/
theorem selector_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (f g : Selector n h k) (q : Coord n h k) :
    endpoints (search m I mode priority f) q = endpoints (search m I mode priority g) q :=
  (endpoints_eq m hi q mode priority f).trans (endpoints_eq m hi q mode priority g).symm

/-- Exact agreement of the returned words, including the encoding of zero. -/
theorem mode_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    evaluate m I mode priority pick early zeros reuse weights = evaluate m I .whole := by
  simp only [evaluate,plan,Bind.bind,Pure.pure]
  cases factors (M := Id) m I with
  | some _ => rfl
  | none => exact congrArg finish (funext (fun q => endpoints_eq m hi q mode priority pick early zeros reuse weights))

/-- Scheduling is independent of the pruning mode. Even a priority
depending on the evolving incumbent preserves every returned word. -/
theorem priority_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (p r : Priority n h k) : evaluate m I mode p = evaluate m I mode r :=
  (mode_eq m hi mode p).trans (mode_eq m hi mode r).symm

theorem selector_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (f g : Selector n h k) :
    evaluate m I mode priority f = evaluate m I mode priority g :=
  (mode_eq m hi mode priority f).trans (mode_eq m hi mode priority g).symm

theorem retirement_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (q : Coord n h k) :
    endpoints (search m I mode priority pick true) q = endpoints (search m I mode priority pick) q :=
  (endpoints_eq m hi q mode priority pick true).trans (endpoints_eq m hi q mode priority pick).symm

theorem retirement_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) :
    evaluate m I mode priority pick true = evaluate m I mode priority pick :=
  (mode_eq m hi mode priority pick true).trans (mode_eq m hi mode priority pick).symm

theorem zero_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early : Bool) (q : Coord n h k) :
    endpoints (search m I mode priority pick early true) q =
      endpoints (search m I mode priority pick early) q :=
  (endpoints_eq m hi q mode priority pick early true).trans
    (endpoints_eq m hi q mode priority pick early).symm

theorem zero_leaves_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early : Bool) :
    evaluate m I mode priority pick early true = evaluate m I mode priority pick early :=
  (mode_eq m hi mode priority pick early true).trans (mode_eq m hi mode priority pick early).symm

/-- One residual scan per leaf preserves every exact endpoint, even
when the output bias itself has already been screened out. -/
theorem reuse_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early zeros : Bool) (q : Coord n h k) :
    endpoints (search m I mode priority pick early zeros true) q =
      endpoints (search m I mode priority pick early zeros) q :=
  (endpoints_eq m hi q mode priority pick early zeros true).trans
    (endpoints_eq m hi q mode priority pick early zeros).symm

theorem reuse_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early zeros : Bool) :
    evaluate m I mode priority pick early zeros true = evaluate m I mode priority pick early zeros :=
  (mode_eq m hi mode priority pick early zeros true).trans
    (mode_eq m hi mode priority pick early zeros).symm

theorem weight_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early zeros reuse : Bool)
    (q : Coord n h k) :
    endpoints (search m I mode priority pick early zeros reuse true) q =
      endpoints (search m I mode priority pick early zeros reuse) q :=
  (endpoints_eq m hi q mode priority pick early zeros reuse true).trans
    (endpoints_eq m hi q mode priority pick early zeros reuse).symm

theorem weight_reuse_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k) (pick : Selector n h k) (early zeros reuse : Bool) :
    evaluate m I mode priority pick early zeros reuse true =
      evaluate m I mode priority pick early zeros reuse :=
  (mode_eq m hi mode priority pick early zeros reuse true).trans
    (mode_eq m hi mode priority pick early zeros reuse).symm

theorem selective_eq (m : Model n h k) (hi : low I ≤ high I) :
    evaluate m I .selective = evaluate m I .whole := mode_eq m hi .selective

theorem affine_eq (m : Model n h k) (hi : low I ≤ high I) :
    evaluate m I .affine = evaluate m I .selective :=
  (mode_eq m hi .affine).trans (selective_eq m hi).symm

theorem quadratic_eq (m : Model n h k) (hi : low I ≤ high I) :
    evaluate m I .quadratic = evaluate m I .affine :=
  (mode_eq m hi .quadratic).trans (mode_eq m hi .affine).symm

theorem adaptive_eq (m : Model n h k) (hi : low I ≤ high I) :
    evaluate m I .adaptive = evaluate m I .quadratic :=
  (mode_eq m hi .adaptive).trans (mode_eq m hi .quadratic).symm

theorem exact_candidates (hi : InputBox D I) (hm : Represents scale m θ t) (q : Coord n h k)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    ExactList (source I (plan (M := Id) m I mode priority pick early zeros reuse weights) q) (closure (rangeOf (regular θ D) θ t q)) := by
  have h := GradientSubdivision.exact_candidates hi hm q
  simp only [plan,GradientSubdivision.plan,Bind.bind,Pure.pure] at h ⊢
  cases hf : factors (M := Id) m I <;> rw [hf] at h
  · exact exact_search hi hm q mode priority pick early zeros reuse weights
  exact h

theorem evaluate_iff (hi : InputBox D I) (hm : Represents scale m θ t)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    (∃ R, evaluate m I mode priority pick early zeros reuse weights = some R) ↔ (regular θ D).Nonempty ∧ AllFit (regular θ D) θ t :=
  GradientBoundary.finish_iff (fun q => exact_candidates hi hm q mode priority pick early zeros reuse weights)

theorem evaluate_optimal (hi : InputBox D I) (hm : Represents scale m θ t)
    {R : List (Bounds Word)} {mode : Mode} {priority : Priority n h k} {pick : Selector n h k} {early zeros reuse weights : Bool}
    (hr : evaluate m I mode priority pick early zeros reuse weights = some R) :
    (∀ y ∈ regular θ D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ D) θ t R :=
  GradientBoundary.finish_optimal (fun q => exact_candidates hi hm q mode priority pick early zeros reuse weights) hr

/-- Pruning during construction of either hidden layer preserves the
least finite binary64 enclosure across all strict inputs. -/
theorem binary64_subtree {F : Type} {bits : F → Word} {X : Box F n}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F}
    (hm : GradientAffine.Model (decode bits) θ t W b U d v c T)
    (hne : (regular θ (domain (decode bits) X)).Nonempty)
    (hf : AllFit (regular θ (domain (decode bits) X)) θ t) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) (pick : Selector n h k := descending)
    (early : Bool := false) (zeros : Bool := false) (reuse : Bool := false) (weights : Bool := false) :
    ∃ R, evaluate (model bits W b U d v c T) (GradientOptimal.box bits X) mode priority pick early zeros reuse weights = some R ∧
      (∀ y ∈ regular θ (domain (decode bits) X), HasFDerivAt (ReluTwoHidden.loss y t)
        (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ (domain (decode bits) X)) θ t R := by
  have hi := input_box (X := X) (bits := bits) (hne.mono (fun _ h => h.1))
  have hr := GradientOptimal.model_rep hm
  obtain ⟨R,hR⟩ := (evaluate_iff hi hr mode priority pick early zeros reuse weights).mpr ⟨hne,hf⟩
  exact ⟨R,hR,evaluate_optimal hi hr hR⟩

end GeneralizedIntervalArithmetic.GradientSubtree
