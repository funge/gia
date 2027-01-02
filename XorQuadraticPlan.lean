import XorQuadraticReplay

namespace GeneralizedIntervalArithmetic.XorQuadratic
open XorBlocks (Point)
open XorGrid (seven Five)
open XorTerminal (run)
open SigmoidXorTraining (State)

inductive Piece where
  | curve (q : Point) (fit : Five Fit) (words : List Point)
  | prior (c : XorShort.Piece)
  deriving Lean.ToExpr

namespace Piece
def count : Piece → ℕ
  | .curve _ _ xs => xs.length
  | .prior c => c.count

def finish (p : Point) : Piece → Point
  | .curve q _ _ => q
  | .prior c => c.finish p

def valid (p : Point) : Piece → Bool
  | .curve q f xs => check p q xs.length f xs
  | .prior c => c.check p

theorem sound {c : Piece} {p : Point} (ok : c.valid p = true)
    {s : State} {k : ℕ} (entry : run s k = seven p) :
    run s (k+c.count) = seven (finish p c) := by
  cases c with
  | curve q f xs => exact (replay ok entry).1
  | prior c => exact XorShort.Piece.sound ok entry
end Piece

def verify : List Piece → Point → ℕ → Point → Bool
  | [],p,n,q => decide (n = 0 ∧ p = q)
  | c::cs,p,n,q => c.valid p && decide (c.count ≤ n) &&
      verify cs (c.finish p) (n-c.count) q

theorem verify_sound {cs : List Piece} {p q : Point} {steps : ℕ}
    (ok : verify cs p steps q = true) {s : State} {k : ℕ}
    (entry : run s k = seven p) : run s (k+steps) = seven q := by
  induction cs generalizing p k steps with
  | nil =>
    simp only [verify,decide_eq_true_eq] at ok
    rw [ok.1,Nat.add_zero,entry,ok.2]
  | cons c cs ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨test,le⟩,tail⟩ := ok
    have h := ih tail (Piece.sound test entry)
    rwa [Nat.add_assoc,Nat.add_sub_of_le le] at h

-- Untrusted search over decreasing even lengths. Avoid expensive setup
-- for very short tails. Inconclusive proposals fall back to exact steps.
def propose (p : Point) (xs : List Point) (sizes : List ℕ) : Piece := Id.run do
  for n in sizes do
    if 0 < n && n ≤ xs.length then
      let ys := xs.take n
      let q := ys.getLast?.getD p
      let f := fit p ys
      if check p q n f ys then return .curve q f ys
  return .prior (.prior (.single (xs.headD p)))

def plan (p : Point) (xs : List Point) (sizes : List ℕ) : List Piece := Id.run do
  let mut acc := []
  let mut s := p
  let mut rest := xs
  for _ in List.range xs.length do
    if rest.isEmpty then break
    let piece := propose s rest sizes
    acc := piece :: acc
    s := piece.finish s
    rest := rest.drop piece.count
  return acc.reverse

def generate (p : Point) (n : ℕ) (sizes : List ℕ) :=
  plan p (XorShort.samples p n) sizes

-- Limit the length of a single kernel reduction when a region needs
-- many individual checks. Each page checks its own two boundaries.
def pages (p : Point) (width count : ℕ) (sizes : List ℕ) : List (Point × List Piece) := Id.run do
  let mut q := p
  let mut acc := []
  for _ in List.range count do
    let qs := XorShort.samples q width
    acc := (q,plan q qs sizes) :: acc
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

end GeneralizedIntervalArithmetic.XorQuadratic
