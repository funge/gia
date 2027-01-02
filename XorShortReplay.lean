import XorShort
import XorBlockReplay

namespace GeneralizedIntervalArithmetic.XorShort
open XorBlocks (Point Chunk Block)
open XorGrid (seven Five)
open XorTerminal (run)
open SigmoidXorTraining (State start)

-- These instances allow eval% to quote the proposed data. The proofs
-- below check the resulting literals by kernel reduction.
deriving instance Lean.ToExpr for Five
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Chunk
deriving instance Lean.ToExpr for Window

inductive Piece where
  | window (w : Window)
  | prior (c : Chunk)
  deriving Lean.ToExpr

namespace Piece
def count : Piece → ℕ
  | .window w => w.count
  | .prior c => c.count

def check (p : Point) : Piece → Bool
  | .window w => w.check p
  | .prior c => c.check p

def finish (p : Point) : Piece → Point
  | .window w => w.path p w.count
  | .prior c => c.finish p

theorem sound {p : Point} {c : Piece} (ok : check p c = true)
    {s : State} {n : ℕ} (entry : run s n = seven p) :
    run s (n+c.count) = seven (finish p c) := by
  cases c with
  | window w => exact Window.replay ok entry le_rfl
  | prior c => exact Chunk.sound ok entry
end Piece

def verify : List Piece → Point → ℕ → Point → Bool
  | [],p,n,q => decide (n = 0 ∧ p = q)
  | c::cs,p,n,q => c.check p && decide (c.count ≤ n) &&
      verify cs (c.finish p) (n-c.count) q

theorem verify_sound {cs : List Piece} {p q : Point} {steps : ℕ}
    (ok : verify cs p steps q = true) {s : State} {n : ℕ}
    (entry : run s n = seven p) : run s (n+steps) = seven q := by
  induction cs generalizing p n steps with
  | nil =>
    simp only [verify,decide_eq_true_eq] at ok
    rw [ok.1,Nat.add_zero,entry,ok.2]
  | cons c cs ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨test,le⟩,tail⟩ := ok
    have h := ih tail (Piece.sound test entry)
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at h

/-- Untrusted proposal generation. Given the starting point and successive
outputs, try the full range of observed increments, bisect on failure,
and use existing individual checks for small or difficult pieces. -/
def fit (p : Point) (qs : List Point) : Window := Id.run do
  let mut prev := p
  let mut lo := XorGrid.map (fun _ => 2^64) p
  let mut hi := XorGrid.map (fun _ => 0) p
  for q in qs do
    let k := XorGrid.zip Nat.sub q prev
    lo := XorGrid.zip min lo k
    hi := XorGrid.zip max hi k
    prev := q
  return ⟨qs.length,lo,hi⟩

def singles (qs : List Point) := qs.map fun q => Piece.prior (.single q)

def plan (p : Point) (qs : List Point) : ℕ → List Piece
  | 0 => singles qs
  | fuel+1 =>
    if qs.length < 4 then singles qs else
    let w := fit p qs
    let last := qs.getLast?.getD p
    let b : Block := ⟨w.count,w.lo⟩
    if w.lo == w.hi && b.check p && b.finish p == last then [.prior (.block b)]
    else if w.check p && w.path p w.count == last then [.window w]
    else
      let k := qs.length / 2
      let left := qs.take k
      plan p left fuel ++ plan (left.getLast?.getD p) (qs.drop k) fuel

def samples (p : Point) (n : ℕ) : List Point := Id.run do
  let mut q := p
  let mut out := []
  for _ in List.range n do
    let grad := (XorFast.wb (XorRounding.state q)).2
    q := XorGrid.zip (fun w g => (XorFast.trace XorFast.Q w g).updated) q grad
    out := q :: out
  return out.reverse

def generate (p : Point) (n : ℕ) := plan p (samples p n) (Nat.log2 n + 1)


-- Limit the length of a single kernel reduction when a region needs
-- many individual checks. Each page checks its own two boundaries.
def pages (p : Point) (width count : ℕ) : List (Point × List Piece) := Id.run do
  let mut q := p
  let mut acc := []
  for _ in List.range count do
    let qs := samples q width
    acc := (q,plan q qs (Nat.log2 width + 1)) :: acc
    q := qs.getLast?.getD q
  return acc.reverse

def atPage (p q : Point) (xs : List (Point × List Piece)) (i : ℕ) :=
  if i = 0 then p else (xs.getD i (q,[])).1

def Linked (p q : Point) (width count : ℕ) : Prop :=
  ∃ xs : List (Point × List Piece), xs.length = count ∧ ∀ i : Fin count,
    let f := atPage p q xs
    verify (xs.getD i.val (q,[])).2 (f i.val) width (f (i.val+1)) = true

theorem Linked.replay {p q : Point} {width count : ℕ} (h : Linked p q width count)
    (hc : 0 < count) {s : State} {n : ℕ} (entry : run s n = seven p) :
    run s (n+count*width) = seven q := by
  obtain ⟨xs,len,ok⟩ := h
  have link (i : ℕ) (hi : i ≤ count) :
      run s (n+i*width) = seven (atPage p q xs i) := by
    induction i with
    | zero => simpa [atPage] using entry
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact verify_sound (ok ⟨i,hi⟩) (ih (Nat.le_of_succ_le hi))
  have last := link count le_rfl
  simpa [atPage,hc.ne',List.getD,List.getElem?_eq_none (show xs.length ≤ count from len.le)] using last

end GeneralizedIntervalArithmetic.XorShort
