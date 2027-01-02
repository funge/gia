import XorBlockRound

namespace GeneralizedIntervalArithmetic.XorBlocks
open Binary64 (Word)
open Binary64Step (NearestEven value)
open XorTerminal (train run roundWord roundWord_spec model batch val Rounded)
open XorGrid (Five seven words all)
open SigmoidXorTraining (State)

abbrev Point := Five Word

/-- The length and five integer displacements are proposals. The checker
derives the parameter rectangle and every gradient enclosure itself. -/
structure Block where
  count : ℕ
  ticks : Five ℕ

namespace Block
def lanes (b : Block) (p : Point) := XorGrid.zip Lane.mk p b.ticks
def path (b : Block) (p : Point) (j : ℕ) :=
  XorGrid.map (fun a => a.atStep j) (b.lanes p)
def finish (b : Block) (p : Point) := b.path p b.count

def forms (b : Block) (p : Point) :=
  XorGrid.map (fun a => a.line b.count) (b.lanes p)

def check (b : Block) (p : Point) : Bool :=
  decide (0 < b.count) && all (XorGrid.zip
    (fun a z => a.test b.count (z.range (b.count-1)))
    (b.lanes p) (slopes (b.forms p)))

variable {p : Point} {b : Block} {j : ℕ}

theorem start (b : Block) (p : Point) : b.path p 0 = p := by
  simp [path,lanes,XorGrid.map,XorGrid.zip,Lane.atStep]

private theorem same {a z : Point} (d : a.d = z.d) (w : a.w = z.w) (h : a.b = z.b)
    (v : a.v = z.v) (c : a.c = z.c) : a = z := by
  cases a; cases z
  simp_all

theorem step {R : ℝ → Word} (rn : ∀ z, NearestEven z (R z))
    (ok : b.check p = true) (lt : j < b.count) :
    train R (seven (b.path p j)) = seven (b.path p (j+1)) := by
  simp only [check,all,XorGrid.zip,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hn,⟨⟨⟨d,w⟩,h⟩,v⟩,c⟩ := ok
  have inputs : Tracks j (b.forms p) (model (seven (b.path p j))) := by
    refine ⟨?_,?_,Lane.tracks (Lane.test_valid h) hn lt.le,
      Lane.tracks (Lane.test_valid v) hn lt.le,Lane.tracks (Lane.test_valid c) hn lt.le⟩
    · intro i; fin_cases i <;> exact Lane.tracks (Lane.test_valid d) hn lt.le
    · intro i; fin_cases i <;> exact Lane.tracks (Lane.test_valid w) hn lt.le
  obtain ⟨gd,gw,gb,gv,gc⟩ := slopes_sound inputs
  have le : j ≤ b.count-1 := by omega
  rw [XorTerminal.seven_step]
  apply congrArg seven
  exact same (Lane.step rn d lt ((gd 0).enclose le))
    (Lane.step rn w lt ((gw 0).enclose le)) (Lane.step rn h lt (gb.enclose le))
    (Lane.step rn v lt (gv.enclose le)) (Lane.step rn c lt (gc.enclose le))

/-- Every skipped word vector, including the right endpoint. -/
theorem replay (ok : b.check p = true) {initial : State} {n : ℕ}
    (atStart : run initial n = seven p) (hj : j ≤ b.count) :
    run initial (n+j) = seven (b.path p j) := by
  induction j with
  | zero => rw [Nat.add_zero,start,atStart]
  | succ i ih =>
    rw [Nat.add_succ,run,ih (Nat.le_of_succ_le hj),step roundWord_spec ok hj]

end Block

-- The certified prefix supplies traces. Equality of decoded values is
-- sufficient to compare the next steps, even if a signed zero intervenes.
private theorem transfer {s t u : State} (h : Rounded s t)
    (eq : ∀ i, value (s i) = value (u i)) (i : Fin 7) :
    NearestEven (val (u i) - val (roundWord (SigmoidXorStep.read (batch u) i))/2) (t i) := by
  have params : SigmoidXorTraining.params s = SigmoidXorTraining.params u :=
    congrArg SigmoidXorStep.assemble (funext eq)
  have same : batch s = batch u := by unfold batch model; rw [params]
  obtain ⟨g,hg,hu⟩ := h i
  rw [same] at hg
  have e : val (s i) = val (u i) := by unfold val; rw [eq]
  rw [e,XorTerminal.unique_value hg (roundWord_spec _)] at hu
  exact hu

theorem Block.nonzero {p : Point} {b : Block} (ok : b.check p = true)
    {j : ℕ} (hj : j ≤ b.count) (i : Fin 7) : val (seven (b.path p j) i) ≠ 0 := by
  simp only [Block.check,all,XorGrid.zip,Bool.and_eq_true] at ok
  obtain ⟨_,⟨⟨⟨d,w⟩,h⟩,v⟩,c⟩ := ok
  fin_cases i
  · exact Lane.nonzero d hj
  · exact Lane.nonzero d hj
  · exact Lane.nonzero w hj
  · exact Lane.nonzero w hj
  · exact Lane.nonzero h hj
  · exact Lane.nonzero v hj
  · exact Lane.nonzero c hj

/-- Independent nearest-even witnesses at each update give the same
words as the affine path. Only updates inside the block are required. -/
theorem Block.trace {p : Point} {b : Block} (ok : b.check p = true)
    (s : ℕ → State) (n : ℕ) (entry : s n = seven p)
    (steps : ∀ i < b.count, Rounded (s (n+i)) (s (n+i+1)))
    {j : ℕ} (hj : j ≤ b.count) : s (n+j) = seven (b.path p j) := by
  induction j with
  | zero => rw [Nat.add_zero,Block.start,entry]
  | succ i ih =>
    have e := ih (Nat.le_of_succ_le hj)
    have actual := steps i hj
    rw [e] at actual
    have next := Block.step roundWord_spec ok hj
    funext k
    have u := transfer (u:=seven (b.path p i)) actual (fun _ => rfl) k
    have nz := Block.nonzero ok hj k
    rw [← next] at nz ⊢
    exact XorTerminal.unique_word u (roundWord_spec _) nz

def nonzero (p : Point) := all (XorGrid.map (fun w => decide (value w ≠ 0)) p)

theorem nonzero_sound {p : Point} (h : nonzero p = true) (i : Fin 7) :
    val (seven p i) ≠ 0 := by
  simp only [nonzero,all,XorGrid.map,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d,w⟩,b⟩,v⟩,c⟩ := h
  unfold val
  suffices value (seven p i) ≠ 0 by exact_mod_cast this
  fin_cases i
  · exact d
  · exact d
  · exact w
  · exact w
  · exact b
  · exact v
  · exact c

open XorHundredThousand (history)
open SigmoidXorTraining (start)

private theorem prefix_step (n : ℕ) (hn : n < 100000) :
    Rounded (words (history n)) (words (history (n+1))) :=
  XorTerminal.of_trace (XorFast.updates (history n)) (XorHundredThousand.transition n hn)

theorem prefix_values (n : ℕ) (hn : n ≤ 100000) (i : Fin 7) :
    value (words (history n) i) = value (run start n i) := by
  induction n generalizing i with
  | zero =>
    have init : words (history 0) = start := by funext k; fin_cases k <;> decide +kernel
    rw [init,run]
  | succ n ih =>
    have h := transfer (prefix_step n hn) (ih (Nat.le_of_succ_le hn)) i
    have v := XorTerminal.unique_value h (roundWord_spec _)
    unfold val at v
    rw [run]
    exact Rat.cast_injective (α := ℝ) v

theorem checkpoint : run start 100000 = seven XorFast.seed18.2 := by
  have h := prefix_step 99999 (by decide)
  rw [show 99999+1 = 100000 by rfl,XorHundredThousand.linked] at h
  funext i
  have last := transfer h (prefix_values 99999 (by decide)) i
  exact XorTerminal.unique_word (roundWord_spec _) last
    (nonzero_sound (p:=XorFast.seed18.2) (by decide +kernel) i)

/-- Fall back to a verified single transition at a midpoint or binade
crossing. Its output words are proposals, checked against the old state. -/
inductive Chunk where
  | block (b : Block)
  | single (next : Point)

namespace Chunk
def count : Chunk → ℕ
  | .block b => b.count
  | .single _ => 1

def finish (p : Point) : Chunk → Point
  | .block b => b.finish p
  | .single q => q

def check (p : Point) : Chunk → Bool
  | .block b => b.check p
  | .single q => XorRounding.check (XorRounding.state p) (XorRounding.state q) && nonzero q

theorem sound {p : Point} {s : Chunk} (ok : check p s = true)
    {initial : State} {n : ℕ} (hs : run initial n = seven p) :
    run initial (n+s.count) = seven (finish p s) := by
  cases s with
  | block b => exact Block.replay ok hs le_rfl
  | single q =>
    obtain ⟨test,nz⟩ := Bool.and_eq_true_iff.mp ok
    have h : Rounded (seven p) (seven q) :=
      XorTerminal.of_trace (XorFast.updates (XorRounding.state p)) (XorRounding.sound test)
    rw [count,run,hs]
    funext i
    have last := transfer (u:=seven p) h (fun _ => rfl) i
    exact XorTerminal.unique_word (roundWord_spec _) last (nonzero_sound nz i)

end Chunk

/-- Thread the checked output into the next chunk. Both the final state
and the total step count must match the requested endpoint. -/
def verify : List Chunk → Point → ℕ → Point → Bool
  | [],p,n,q => decide (n = 0 ∧ p = q)
  | s::ss,p,n,q => Chunk.check p s && decide (s.count ≤ n) &&
      verify ss (Chunk.finish p s) (n-s.count) q

theorem verify_sound {ss : List Chunk} {p q : Point} {steps : ℕ}
    (ok : verify ss p steps q = true) {initial : State} {n : ℕ}
    (hs : run initial n = seven p) : run initial (n+steps) = seven q := by
  induction ss generalizing p n steps with
  | nil =>
    simp only [verify,decide_eq_true_eq] at ok
    rw [ok.1,Nat.add_zero,hs,ok.2]
  | cons s ss ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨test,le⟩,tail⟩ := ok
    have h := ih tail (Chunk.sound test hs)
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at h

end GeneralizedIntervalArithmetic.XorBlocks
