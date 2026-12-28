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
  skipped : ℕ := 0
  requested : ℕ := 0
  solved : ℕ := 0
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

/-- Keep the solve inside the live branch. The first complete
region initializes every coordinate before any pruning is possible. -/
def update (old : Option (Table n h k)) (live : Mask n h k)
    (cell : GradientBoundary.Cell n h k) (q : Coord n h k) : QInterval :=
  match old with
  | none => solve cell q
  | some t =>
    if live.get q then (t.get q).hull (solve cell q) else t.get q

def recordLeaf (mode : Mode) (m : Model n h k) (s : Pattern h k) (ps : List (Point n))
    (live : Mask n h k) (b : State n h k) : State n h k :=
  let (todo,work) := screenPass mode (decide (mode ≠ .whole)) m ps b live
  let t := cache (update b.best todo ⟨ps,forms m s⟩)
  {b with
    work := work, best := some t, leaves := b.leaves+1
    requested := b.requested + jobs live, solved := b.solved + jobs todo}

abbrev Visit (n h k r : ℕ) :=
  (Fin r → Bool) → List (Point n) → Mask n h k → State n h k → State n h k

def nonempty (visit : Visit n h k r) (u : Fin r → Bool) (ps : List (Point n))
    (live : Mask n h k) (b : State n h k) := if ps.isEmpty then b else visit u ps live b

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

/-- Test a genuine split before clipping either child. One-sided
steps keep the same geometry and need no interval pass. -/
def branch (priority : Priority n h k) (mode : Mode) (m : Model n h k)
    (a : Factor n) (visit : Visit n h k (r+1))
    (u : Fin r → Bool) (ps : List (Point n)) (live : Mask n h k) (b : State n h k) : State n h k :=
  let both := ps.any (fun p => decide (0 < GradientClip.eval a p)) &&
    ps.any (fun p => decide (GradientClip.eval a p < 0))
  let (todo,work) := screenPass mode both m ps b live
  if both && !(GradientOptimal.coordinates n h k).any todo.get then {b with work := work, skipped := b.skipped+1}
  else
    let lead := both && priority a ps todo b
    let start := {b with
      work := work
      splits := b.splits + if both then 1 else 0
      activeLeads := b.activeLeads + if lead then 1 else 0}
    let mid := nonempty visit (Fin.cons lead u) (advance (signed lead a) ps) todo start
    nonempty visit (Fin.cons (!lead) u) (advance (signed (!lead) a) ps) todo mid

/-- The first child's exact witnesses are available before constructing
the second child. Both inherit the same parent mask. -/
def explore (priority : Priority n h k) (mode : Mode) (m : Model n h k) :
    {r : ℕ} → (Fin r → Factor n) → Visit n h k r →
    List (Point n) → Mask n h k → State n h k → State n h k
  | 0, _, visit, ps, live, b => nonempty visit (fun _ => false) ps live b
  | r+1, a, visit, ps, live, b =>
    explore priority mode m (r := r) (fun i => a i.succ) (branch priority mode m (a 0) visit) ps live b

def search (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) : State n h k :=
  explore priority mode m (first m) (fun u ps live b => explore priority mode m (GradientSubdivision.next m u)
    (fun v => recordLeaf mode m (u,v)) ps live b) (points I []) full {}

variable {mode : Mode} {live : Mask n h k} {test : Bool} {b c d : State n h k} {fs : List (Factor n)}

def Found (m : Model n h k) (I : Box Int n) (q : Coord n h k) (v : ℚ) : Prop :=
  ∃ s, v ∈ extrema (points I (cuts m s)) (forms m s q).1 (forms m s q).2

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

private theorem leaf_spec (hb : Valid m I b) (hn : points I (cuts m s) ≠ []) :
    let out := recordLeaf mode m s (points I (cuts m s)) live b
    Step m I b out ∧ ∀ x ∈ region I (cuts m s), CoveredOn live m out s x := by
  let cell : GradientBoundary.Cell n h k := ⟨points I (cuts m s),forms m s⟩
  have hs (q) := solve_spec cell q hn
  let todo := screen mode (decide (mode ≠ .whole)) m (points I (cuts m s)) b live
  let f := update b.best todo cell
  let out := recordLeaf mode m s (points I (cuts m s)) live b
  have ho : out.best = some (cache f) := rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro tab ht q
    cases Option.some.inj (ht.symm.trans ho)
    rw [cache_get]
    have lo : Found m I q (solve cell q).lo := ⟨s,(hs q).1⟩
    have hi : Found m I q (solve cell q).hi := ⟨s,(hs q).2.1⟩
    unfold f update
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
    simp only [f,update,ht]
    split
    · exact hull_encloses (.inl hv)
    exact hv
  intro y hy q hq
  by_cases keep : todo.get q = true
  case neg =>
    have hp := hy
    rw [GradientSubdivision.same_region] at hp
    obtain ⟨tab,ht,hv⟩ := screen_sound (support hy) hp hq keep
    refine ⟨_,ho,?_⟩
    rw [cache_get]
    simpa only [f,update,ht,if_neg keep] using hv
  obtain ⟨l,hl,u,hu,a,g⟩ := extrema_cover hy (forms m s q).1 (forms m s q).2
  have hv : (solve cell q).Contains (objective m s y q) :=
    ⟨(Rat.cast_le.mpr ((hs q).2.2 l hl).1).trans a,g.trans (Rat.cast_le.mpr ((hs q).2.2 u hu).2)⟩
  refine ⟨_,ho,?_⟩
  rw [cache_get]
  unfold f update
  split
  · exact hv
  rw [if_pos keep]
  exact hull_encloses (.inr hv)

/-- The continuation must be correct for every nonempty completion,
including any incoming incumbent produced by an earlier sibling. -/
private def Ready (m : Model n h k) (I : Box Int n) (fs : List (Factor n))
    (a : Fin r → Factor n) (visit : Visit n h k r)
    (P : Pattern h k → Vec n → Prop) (route : Pattern h k → Fin r → Bool) : Prop :=
  ∀ u live b, Valid m I b →
    let ps := points I (constraints a u ++ fs)
    ps ≠ [] →
    let out := visit u ps live b
    Step m I b out ∧ ∀ s x, P s x → route s = u → CoveredOn live m out s x

private theorem run_child {a : Fin r → Factor n} {visit : Visit n h k r}
    {P : Pattern h k → Vec n → Prop} {route : Pattern h k → Fin r → Bool}
    (hv : Ready m I fs a visit P route) (hb : Valid m I b) (u : Fin r → Bool) :
    let qs := points I (constraints a u ++ fs)
    let out := nonempty visit u qs live b
    Step m I b out ∧ ∀ s x, P s x → route s = u → Supported qs x → CoveredOn live m out s x := by
  simp only [nonempty,List.isEmpty_iff]
  split
  · rename_i he
    refine ⟨.keep hb rfl,?_⟩
    intro s x _ _ hx
    obtain ⟨p,hp,_⟩ := hx 0
    exact (List.ne_nil_of_mem hp he).elim
  rename_i hn
  obtain ⟨step,h⟩ := hv u live b hb hn
  exact ⟨step,fun s x hp hu _ => h s x hp hu⟩

private theorem explore_spec (priority : Priority n h k) (mode : Mode)
    (a : Fin r → Factor n) (visit : Visit n h k r)
    (P : Pattern h k → Vec n → Prop) (route : Pattern h k → Fin r → Bool)
    (hp : ∀ s x, P s x → x ∈ region I (planes m s) ∧
      x ∈ region I (constraints a (route s) ++ fs))
    (hv : Ready m I fs a visit P route) (hb : Valid m I b) :
    let out := explore priority mode m a visit (points I fs) live b
    Step m I b out ∧ ∀ s x, P s x → CoveredOn live m out s x := by
  induction r with
  | zero =>
    have hc : constraints a (fun _ => false) = [] := by simp [constraints]
    have h := run_child (live := live) hv hb (fun _ => false)
    simp only [hc,List.nil_append] at h
    rw [explore]
    refine ⟨h.1,fun s x hs => h.2 s x hs (funext fun i => Fin.elim0 i) ?_⟩
    simpa [constraints] using support (hp s x hs).2
  | succ r ih =>
    let tail : Fin r → Factor n := fun i => a i.succ
    let path : Pattern h k → Fin r → Bool := fun s => Fin.tail (route s)
    have cons (v : Bool) (u : Fin r → Bool) :
        constraints a (Fin.cons v u) = signed v (a 0) :: constraints tail u := by
      simp [constraints,List.finRange_succ,tail,Function.comp_def]
    have full (s) : constraints a (route s) =
        signed (route s 0) (a 0) :: constraints tail (path s) := by
      simpa only [path,Fin.cons_self_tail] using cons (route s 0) (path s)
    have sub (s x) (hs : P s x) :
        x ∈ region I (constraints tail (path s) ++ fs) := by
      have h := (hp s x hs).2
      rw [full,List.cons_append] at h
      exact ⟨h.1,fun f hf => h.2 f (List.mem_cons_of_mem _ hf)⟩
    rw [explore]
    apply ih tail _ path (fun s x hs => ⟨(hp s x hs).1,sub s x hs⟩)
    intro u active c hc _ _
    let qs := points I (constraints tail u ++ fs)
    let both := qs.any (fun p => decide (0 < GradientClip.eval (a 0) p)) &&
      qs.any (fun p => decide (GradientClip.eval (a 0) p < 0))
    let todo := screen mode both m qs c active
    have dropped (s x) (hs : P s x) (hu : path s = u) (q) (hq : active.get q = true)
        (hd : todo.get q ≠ true) : Includes c q (objective m s x q) := by
      have hx := sub s x hs
      rw [hu] at hx
      exact screen_sound (support hx) (hp s x hs).1 hq hd
    simp only [branch]
    split
    · rename_i stop
      refine ⟨.keep hc rfl,?_⟩
      intro s x hs hu q hq
      apply dropped s x hs hu q hq
      intro he
      have yes : (GradientOptimal.coordinates n h k).any todo.get = true :=
        List.any_eq_true.mpr ⟨q,GradientOptimal.mem_coordinates q,he⟩
      rw [Bool.and_eq_true] at stop
      have no : (!(GradientOptimal.coordinates n h k).any todo.get) = true := stop.2
      simp [yes] at no
    let lead := both && priority (a 0) qs todo c
    let start := {c with
      work := (screenPass mode both m qs c active).2
      splits := c.splits + if both then 1 else 0
      activeLeads := c.activeLeads + if lead then 1 else 0}
    have init : Step m I c start := .keep hc rfl
    have early := run_child (live := todo) hv init.valid (Fin.cons lead u)
    have late := run_child (live := todo) hv early.1.valid (Fin.cons (!lead) u)
    simp only [cons,List.cons_append,points] at early late
    have step := init.trans (early.1.trans late.1)
    refine ⟨step,?_⟩
    intro s x hs hu q hq
    by_cases keep : todo.get q = true
    case neg => exact step.grows q _ (dropped s x hs hu q hq keep)
    have eq : route s = Fin.cons (route s 0) u := by rw [← hu]; exact (Fin.cons_self_tail _).symm
    have hx := support (hp s x hs).2
    rw [eq,cons,List.cons_append,points] at hx
    by_cases he : route s 0 = lead
    · rw [he] at eq hx
      exact late.1.grows q _ (early.2 s x hs eq hx q keep)
    rw [Bool.eq_not_of_ne he] at eq hx
    exact late.2 s x hs eq hx q keep

/-- Every retained endpoint comes from a complete feasible pattern.
Every strict input is covered, including those below skipped nodes. -/
theorem search_spec (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) :
    Valid m I (search m I mode priority) ∧
    ∀ s x, x ∈ region I (planes m s) → Covered m (search m I mode priority) s x := by
  have path (s : Pattern h k) (x : Vec n) (hs : x ∈ region I (planes m s)) :
      x ∈ region I (constraints (first m) s.1 ++ []) := by
    rw [List.append_nil]
    exact ⟨hs.1,fun f hf => hs.2 f (List.mem_append.mpr (.inl hf))⟩
  let visit : Visit n h k h := fun u ps live b => explore priority mode m (GradientSubdivision.next m u)
    (fun v => recordLeaf mode m (u,v)) ps live b
  have hv : Ready m I [] (first m) visit (fun s x => x ∈ region I (planes m s)) Prod.fst := by
    intro u live b hb
    simp only [List.append_nil]
    intro _
    let P := fun s x => x ∈ region I (planes m s) ∧ s.1 = u
    have hp (s x) (hs : P s x) : x ∈ region I (planes m s) ∧
        x ∈ region I (constraints (GradientSubdivision.next m u) s.2 ++ constraints (first m) u) := by
      refine ⟨hs.1,?_⟩
      rw [← hs.2]
      exact (GradientSubdivision.same_region s).symm ▸ hs.1
    have ready : Ready m I (constraints (first m) u) (GradientSubdivision.next m u)
        (fun v => recordLeaf mode m (u,v)) P Prod.snd := by
      intro v active c hc
      dsimp only
      intro hn
      have h := leaf_spec (mode := mode) (live := active) (s := (u,v)) hc hn
      refine ⟨h.1,?_⟩
      rintro ⟨w,z⟩ x ⟨hs,rfl⟩ rfl
      exact h.2 _ (by rw [GradientSubdivision.same_region]; exact hs)
    have h := explore_spec (live := live) priority mode _ _ P _ hp ready hb
    exact ⟨h.1,fun s x hs he => h.2 s x ⟨hs,he⟩⟩
  have h := explore_spec (live := full) priority mode _ _ _ _ (fun s x hs => ⟨hs,path s x hs⟩) hv
    (b := {}) (by simp [Valid])
  exact ⟨h.1.valid,fun s x hs q => h.2 s x hs q rfl⟩

def endpoints (b : State n h k) (q : Coord n h k) : List Ratio :=
  match b.best with
  | none => []
  | some tab => [ratio (tab.get q).lo,ratio (tab.get q).hi]

theorem exact_search (hi : InputBox D I) (hm : Represents scale m θ t) (q : Coord n h k)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) :
    ExactList (endpoints (search m I mode priority) q) (closure (rangeOf (regular θ D) θ t q)) := by
  obtain ⟨ok,h⟩ := search_spec m I mode priority
  constructor
  · have all := GradientBoundary.exact_candidates_of hi hm q (cuts m)
      (fun s => GradientSubdivision.same_region s) (GradientSubdivision.mem_candidates hi.le)
    intro z hz
    apply all.attained
    apply (GradientSubdivision.mem_candidates hi.le).mpr
    unfold endpoints at hz
    split at hz <;> try contradiction
    rename_i tab ht
    obtain ⟨⟨l,hl⟩,⟨u,hu⟩⟩ := ok tab ht q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hz.elim (fun e => ⟨l,_,hl,e.symm⟩) (fun e => ⟨u,_,hu,e.symm⟩)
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
    (priority : Priority n h k := inactiveFirst) : M (Plan n h k) := do
  let some f ← factors m I | return .divided (search m I mode priority)
  return .stable f

def source (I : Box Int n) : Plan n h k → Coord n h k → List Ratio
  | .stable f => GradientSubdivision.source I (.stable f)
  | .divided b => endpoints b

def evaluate (m : Model n h k) (I : Box Int n) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) :
    Option (List (Bounds Word)) :=
  finish (source I (plan (M := Id) m I mode priority))

private theorem includes_found (hi : low I ≤ high I) {q : Coord n h k} {v : ℚ}
    (hv : Found m I q v) (mode : Mode) (priority : Priority n h k) : Includes (search m I mode priority) q v := by
  obtain ⟨s,hs⟩ := hv
  have h := extrema_limit hi hs
  rw [GradientSubdivision.same_region] at h
  have closed : IsClosed {z | Includes (search m I mode priority) q z} := by
    unfold Includes
    cases (search m I mode priority).best with
    | none => simp
    | some tab =>
      simp
      change IsClosed (Set.Icc ((tab.get q).lo : ℝ) ((tab.get q).hi : ℝ))
      exact isClosed_Icc
  refine closure_minimal ?_ closed h
  rintro _ ⟨x,hx,rfl⟩
  exact (search_spec m I mode priority).2 s x hx q

/-- All traversals return identical rational extrema, even when
the strict domain is empty or an extremum would overflow binary64. -/
theorem endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (q : Coord n h k)
    (mode : Mode := .selective) (priority : Priority n h k := inactiveFirst) :
    endpoints (search m I mode priority) q = endpoints (search m I .whole) q := by
  have compare (a b : Mode) (p r : Priority n h k) (ta : Table n h k)
      (ha : (search m I a p).best = some ta) :
      ∃ tb, (search m I b r).best = some tb ∧
        (tb.get q).lo ≤ (ta.get q).lo ∧ (ta.get q).hi ≤ (tb.get q).hi := by
    obtain ⟨l,u⟩ := (search_spec m I a p).1 ta ha q
    obtain ⟨tb,hb,hl⟩ := includes_found hi l b r
    obtain ⟨tc,hc,hu⟩ := includes_found hi u b r
    cases Option.some.inj (hb.symm.trans hc)
    exact ⟨_,hb,Rat.cast_le.mp hl.1,Rat.cast_le.mp hu.2⟩
  unfold endpoints
  cases ha : (search m I mode priority).best with
  | none =>
    cases hb : (search m I .whole).best with
    | none => rfl
    | some tb =>
      obtain ⟨_,he,_⟩ := compare .whole mode inactiveFirst priority tb hb
      rw [ha] at he
      contradiction
  | some ta =>
    obtain ⟨tb,hb,l,u⟩ := compare mode .whole priority inactiveFirst ta ha
    obtain ⟨tc,hc,l',u'⟩ := compare .whole mode inactiveFirst priority tb hb
    cases Option.some.inj (ha.symm.trans hc)
    simp only [hb,le_antisymm l' l,le_antisymm u u']

/-- Compare priorities before any rounding, including when both
traversals have an empty strict domain. -/
theorem priority_endpoints_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (p r : Priority n h k) (q : Coord n h k) :
    endpoints (search m I mode p) q = endpoints (search m I mode r) q :=
  (endpoints_eq m hi q mode p).trans (endpoints_eq m hi q mode r).symm

/-- Exact agreement of the returned words, including the encoding of zero. -/
theorem mode_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (priority : Priority n h k := inactiveFirst) :
    evaluate m I mode priority = evaluate m I .whole := by
  simp only [evaluate,plan,Bind.bind,Pure.pure]
  cases factors (M := Id) m I with
  | some _ => rfl
  | none => exact congrArg finish (funext (fun q => endpoints_eq m hi q mode priority))

/-- Scheduling is independent of the pruning mode. Even a priority
depending on the evolving incumbent preserves every returned word. -/
theorem priority_eq (m : Model n h k) (hi : low I ≤ high I) (mode : Mode)
    (p r : Priority n h k) : evaluate m I mode p = evaluate m I mode r :=
  (mode_eq m hi mode p).trans (mode_eq m hi mode r).symm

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
    (priority : Priority n h k := inactiveFirst) :
    ExactList (source I (plan (M := Id) m I mode priority) q) (closure (rangeOf (regular θ D) θ t q)) := by
  have h := GradientSubdivision.exact_candidates hi hm q
  simp only [plan,GradientSubdivision.plan,Bind.bind,Pure.pure] at h ⊢
  cases hf : factors (M := Id) m I <;> rw [hf] at h
  · exact exact_search hi hm q mode priority
  exact h

theorem evaluate_iff (hi : InputBox D I) (hm : Represents scale m θ t)
    (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) :
    (∃ R, evaluate m I mode priority = some R) ↔ (regular θ D).Nonempty ∧ AllFit (regular θ D) θ t :=
  GradientBoundary.finish_iff (fun q => exact_candidates hi hm q mode priority)

theorem evaluate_optimal (hi : InputBox D I) (hm : Represents scale m θ t)
    {R : List (Bounds Word)} {mode : Mode} {priority : Priority n h k}
    (hr : evaluate m I mode priority = some R) :
    (∀ y ∈ regular θ D, HasFDerivAt (ReluTwoHidden.loss y t)
      (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ D) θ t R :=
  GradientBoundary.finish_optimal (fun q => exact_candidates hi hm q mode priority) hr

/-- Pruning during construction of either hidden layer preserves the
least finite binary64 enclosure across all strict inputs. -/
theorem binary64_subtree {F : Type} {bits : F → Word} {X : Box F n}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F}
    (hm : GradientAffine.Model (decode bits) θ t W b U d v c T)
    (hne : (regular θ (domain (decode bits) X)).Nonempty)
    (hf : AllFit (regular θ (domain (decode bits) X)) θ t) (mode : Mode := .whole)
    (priority : Priority n h k := inactiveFirst) :
    ∃ R, evaluate (model bits W b U d v c T) (GradientOptimal.box bits X) mode priority = some R ∧
      (∀ y ∈ regular θ (domain (decode bits) X), HasFDerivAt (ReluTwoHidden.loss y t)
        (ReluTwoHidden.pairing (ReluTwoHidden.gradient θ y t)) θ) ∧
      OptimalTable (regular θ (domain (decode bits) X)) θ t R := by
  have hi := input_box (X := X) (bits := bits) (hne.mono (fun _ h => h.1))
  have hr := GradientOptimal.model_rep hm
  obtain ⟨R,hR⟩ := (evaluate_iff hi hr mode priority).mpr ⟨hne,hf⟩
  exact ⟨R,hR,evaluate_optimal hi hr hR⟩

end GeneralizedIntervalArithmetic.GradientSubtree
