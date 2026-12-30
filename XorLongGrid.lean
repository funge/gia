import XorGridBlocks

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

-- Evaluate the Taylor polynomial on the magnitude only. The negative
-- half of the real line uses sigmoid(-x) = 1 - sigmoid(x).
def N (x d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => N x d j*d*(j+1)+x^(j+1)
def deg (p : ℕ) := if p ≤ 160 then 5 else 23
def quot (u : Bool) (x d : ℕ) := if u then (x+(d-1))/d else x/d
def small (p : ℕ) (u : Bool) (x : ℕ) :=
  let d := scale p * 2^32
  let n := deg p
  let k := n+1
  let t := N x d n*d*k*k
  let r := x^k*(k+1)
  quot u ((if u then t+r else t-r)*scale p) (d^k*k.factorial*k)
def posSig (p : ℕ) (u : Bool) (x : ℕ) :=
  let f := fun b : ℕ => quot u (b^16) ((scale p)^15)
  let t := (f (f (f (f (f (f (f (small p u x))))))))^16
  quot u (t*scale p) ((scale p)^16+t)
def ep (p : ℕ) (u : Bool) (a : ℤ) : ℤ :=
  if a.natAbs ≤ scale p * 2^32 then
    if a < 0 then (scale p : ℤ) - posSig p (!u) a.natAbs
    else posSig p u a.natAbs
  else if u then scale p else 0
def act (p : ℕ) (a : I) : I := (ep p false a.1,ep p true a.2)
def evalRow (p : ℕ) (v h o : I) (t : ℤ) : Row :=
  let a := act p h
  let y := act p (add o (mul p v a))
  let e := sub y (pt t)
  let δ := mul p e (slope p y)
  ⟨half (mul p e e),δ,mul p (mul p δ v) (slope p a),mul p δ a⟩

def evalBatch (p : ℕ) (m : Five I) : I × Five I :=
  let r := evalRow p m.v m.b m.c 0
  let s := evalRow p m.v (add m.b m.w) (add m.c m.d) (scale p)
  let t := evalRow p m.v (add (add m.b m.w) m.w) (add (add m.c m.d) m.d) 0
  (total r.loss s.loss t.loss,
    ⟨add s.delta t.delta,add s.hidden t.hidden,total r.hidden s.hidden t.hidden,
     total r.readout s.readout t.readout,total r.delta s.delta t.delta⟩)

open GradientOptimal (neighbor)
open Binary64 (exponent)
abbrev Word := Binary64.Word
-- Move the power of two under a single Nat cast. The equality with
-- the standard decoder is proved separately.
def units (w : Word) : Option ℤ :=
  if w ≥ 2^64 ∨ exponent w = 2047 then none
  else
    let k : ℤ := ((Binary64Format.significand w * (2:ℕ) ^ (exponent w - 1) : ℕ):ℤ)
    some (if w < 2^63 then k else -k)

def coord (p : ℕ) (w : Word) : ℤ := ((units w).getD 0 * scale p) / U

def onGrid (p : ℕ) (w : Word) : Bool :=
  match units w with
  | none => false
  | some k => decide (k * scale p = coord p w * U)

def tight (p : ℕ) (x : I) : Bool :=
  let a := pair p x
  match units a.1,units a.2 with
  | some l,some h => decide (l * scale p < x.1 * U ∧ x.2 * U < h * scale p)
  | _,_ => false

def cell (p : ℕ) (x : I) (w : Word) (ties : Bool) : Bool :=
  match units (neighbor false w),units w,units (neighbor true w) with
  | some l,some v,some h =>
    let a := (l+v)*scale p
    let b := (v+h)*scale p
    if ties && Binary64Format.significand w % 2 == 0 then
      decide (a ≤ 2*x.1*U ∧ 2*x.2*U ≤ b)
    else decide (a < 2*x.1*U ∧ 2*x.2*U < b)
  | _,_,_ => false

def exactHalf (g h : Word) : Bool :=
  match units g,units h with
  | some a,some b => decide (a = 2*b)
  | _,_ => false

def trace (p : ℕ) (w : Word) (g : I) : Binary64Step.Trace :=
  let d := propose p g.1 true
  let h := d - 2^52
  ⟨w,d,h,propose p (coord p w - coord p h) true⟩

def valid (p : ℕ) (w : Word) (g : I) : Bool :=
  let t := trace p w g
  onGrid p w && cell p g t.gradient false && exactHalf t.gradient t.scaled &&
    onGrid p t.scaled && cell p (pt (coord p w - coord p t.scaled)) t.updated true

def losses (p : ℕ) (a b : I) : Bool :=
  decide (b.2 < a.1) && tight p a && tight p b && tight p (sub a b)

-- Fractional bits on the exact and decoded paths.
def P := 576
def Q := 144
def init : State := (initial P,start.2)
def rb (s : State) := evalBatch P s.1
def wb (s : State) := evalBatch Q (map (fun w => pt (coord Q w)) s.2)
def adv (s : State) : State :=
  (exactNext s.1 (rb s).2,zip (fun w g => (trace Q w g).updated) s.2 (wb s).2)
def shrink (a : I) : I := (a.1 / (scale (P-Q) : ℤ),-(-a.2 / (scale (P-Q) : ℤ)))
def near (a c : I) := decide (max (a.2-c.1) (c.2-a.1)*10^17 < 5*(scale Q:ℤ))

def chk (s : State) : Bool :=
  let t := adv s
  let a := shrink (rb s).1
  let b := shrink (rb t).1
  let c := (wb s).1
  let d := (wb t).1
  all (zip (valid Q) s.2 (wb s).2) && all (map (onGrid Q) t.2) &&
    losses Q a b && losses Q c d && near a c && near b d

-- Consume one update at a time. The base case checks both output states.
def replay (s t : State) : ℕ → Bool
  | 0 => decide (s = t)
  | n+1 => chk s && replay (adv s) t n

def advance (s : State) : ℕ → State
  | 0 => s
  | n+1 => adv (advance s n)

-- A segment contains eight rows of at most 70 ten-step blocks. The
-- generator runs only during elaboration. Only replay can establish a link.
abbrev Table := List (List Snapshot)

def generate (s : State) (width : ℕ) : Table := Id.run do
  let mut state := s
  let mut rows := #[]
  for _ in List.range 8 do
    let mut row := #[]
    for _ in List.range width do
      row := row.push (encode state)
      for _ in List.range 10 do
        state := adv state
    rows := rows.push row.toList
  return rows.toList

def atBlock (s t : State) (width : ℕ) (rows : Table) (i : ℕ) : State :=
  if i = 0 then s
  else if i = 8*width then t
  else decode ((rows.getD (i/width) []).getD (i%width) (encode init))

def Linked (s t : State) (width : ℕ) : Prop :=
  ∃ rows : Table, ∀ i : Fin 8, ∀ j : Fin width,
    let f := atBlock s t width rows
    let n := i.val * width + j.val
    replay (f n) (f (n+1)) 10 = true

end GeneralizedIntervalArithmetic.XorFast
