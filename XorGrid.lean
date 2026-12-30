import SigmoidXorTraining
namespace GeneralizedIntervalArithmetic.XorGrid

abbrev I := ℤ × ℤ
def scale (p : ℕ) : ℕ := 2^p
def pt (a : ℤ) : I := (a,a)
def add (a b : I) : I := (a.1 + b.1,a.2 + b.2)
def sub (a b : I) : I := (a.1 - b.2,a.2 - b.1)
def half (a : I) : I := (a.1 / 2,-(-a.2 / 2))
def mul (p : ℕ) (a b : I) : I :=
  let x := a.1*b.1
  let y := a.1*b.2
  let z := a.2*b.1
  let w := a.2*b.2
  (min (min x y) (min z w) / scale p,-(-max (max x y) (max z w) / scale p))

def num (a : ℤ) (d : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => num a d n * d * (n+1 : ℕ) + a^(n+1)

def rnd (u : Bool) (a : ℤ) (b : ℕ) : ℤ :=
  if u then -(-a / (b:ℤ)) else a / (b:ℤ)

def pow16 (p : ℕ) (u : Bool) (a : ℤ) : ℤ :=
  rnd u (a.toNat^16 : ℕ) ((scale p)^15)

def degree (p : ℕ) := if p ≤ 160 then 12 else if p ≤ 320 then 21 else if p ≤ 352 then 22 else 24

def expSmall (p : ℕ) (u : Bool) (a : ℤ) : ℤ :=
  let n := degree p
  let k := n+1
  let d := scale p * 65536
  let t := num a d n * d * k * k
  let r : ℤ := (a.natAbs : ℤ)^k * (k+1 : ℕ)
  rnd u ((if u then t+r else t-r) * scale p) (d^k * k.factorial * k)

def endpoint (p : ℕ) (u : Bool) (a : ℤ) : ℤ :=
  if a.natAbs ≤ scale p * 65536 then
    let f := pow16 p u
    let b := f (f (f (expSmall p u a)))
    let t := b.toNat^16
    rnd u (t * scale p : ℕ) ((scale p)^16+t)
  else if u then scale p else 0

def sig (p : ℕ) (a : I) : I := (endpoint p false a.1, endpoint p true a.2)
def slope (p : ℕ) (a : I) := mul p a (sub (pt (scale p)) a)

structure Five (α : Type) where
  d : α
  w : α
  b : α
  v : α
  c : α
  deriving DecidableEq, BEq

structure Row where
  loss : I
  delta : I
  hidden : I
  readout : I

def row (p : ℕ) (v h o : I) (t : ℤ) : Row :=
  let a := sig p h
  let y := sig p (add o (mul p v a))
  let e := sub y (pt t)
  let δ := mul p e (slope p y)
  ⟨half (mul p e e),δ,mul p (mul p δ v) (slope p a),mul p δ a⟩

def total (r s t : I) := add (add r s) (add s t)
def batch (p : ℕ) (m : Five I) : I × Five I :=
  let r := row p m.v m.b m.c 0
  let s := row p m.v (add m.b m.w) (add m.c m.d) (scale p)
  let t := row p m.v (add (add m.b m.w) m.w) (add (add m.c m.d) m.d) 0
  (total r.loss s.loss t.loss,
    ⟨add s.delta t.delta,add s.hidden t.hidden,total r.hidden s.hidden t.hidden,
     total r.readout s.readout t.readout,total r.delta s.delta t.delta⟩)

def zip {α β γ : Type} (f : α → β → γ) (x : Five α) (y : Five β) : Five γ :=
  ⟨f x.d y.d,f x.w y.w,f x.b y.b,f x.v y.v,f x.c y.c⟩
def exactNext := zip (fun a b => sub a (half b))
def initial (p : ℕ) : Five I :=
  let f := fun z : ℤ => (z * scale p / 10,-(-z * scale p / 10))
  ⟨f (-42), f (-64), f 22, f (-94), f 63⟩

def map {α β : Type} (f : α → β) (m : Five α) : Five β :=
  ⟨f m.d,f m.w,f m.b,f m.v,f m.c⟩

def all (m : Five Bool) := m.d && m.w && m.b && m.v && m.c

-- Integer word proposals are untrusted. Every use is guarded by an
-- independent comparison with the decoded words, in subnormal units.
open Binary64 (units Word)
open GradientOptimal (neighbor)

def U : ℕ := 2^1074
def coord (p : ℕ) (w : Word) : ℤ := ((units w).getD 0 * scale p) / U

def onGrid (p : ℕ) (w : Word) : Bool :=
  match units w with
  | none => false
  | some k => decide (k * scale p = coord p w * U)

-- Nine comparisons suffice for these proposal sizes. A bad estimate
-- can only cause the adjacent-word tests below to fail.
def high (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let h := high a n
    let b := h + 2^(8-n)
    if 2^b ≤ a then b else h

def propose (p : ℕ) (x : ℤ) (nearest : Bool) : Word :=
  let a := x.natAbs
  let shift := high a 9 - 52
  let divisor := 2^shift
  let q := a / divisor
  let twice := 2 * (a % divisor)
  let up := nearest && (divisor < twice || (twice == divisor && q%2 == 1))
  (if x < 0 then 2^63 else 0) + (shift + 1074 - p)*2^52 + q + (if up then 1 else 0)

def pair (p : ℕ) (x : I) : Word × Word :=
  let w := propose p x.1 false
  (w,neighbor true w)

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

def realBits := 352
def wordBits := 128

abbrev State := Five I × Five Word

def start : State :=
  let f := SigmoidXorTraining.start
  (initial realBits,⟨f 0,f 2,f 4,f 5,f 6⟩)

def realBatch (s : State) := batch realBits s.1
def wordBatch (s : State) := batch wordBits (map (fun w => pt (coord wordBits w)) s.2)

def next (s : State) : State :=
  (exactNext s.1 (realBatch s).2,
   zip (fun w g => (trace wordBits w g).updated) s.2 (wordBatch s).2)

def close (a b : I) : Bool :=
  let l := a.2 * scale wordBits - b.1 * scale realBits
  let h := b.2 * scale realBits - a.1 * scale wordBits
  decide (l * 10^17 < 5 * (scale realBits:ℤ) * scale wordBits ∧
    h * 10^17 < 5 * (scale realBits:ℤ) * scale wordBits)

def losses (p : ℕ) (a b : I) : Bool :=
  decide (b.2 < a.1) && tight p a && tight p b && tight p (sub a b)

def check (s : State) : Bool :=
  let t := next s
  let a := (realBatch s).1
  let b := (realBatch t).1
  let c := (wordBatch s).1
  let d := (wordBatch t).1
  all (zip (valid wordBits) s.2 (wordBatch s).2) && all (map (onGrid wordBits) t.2) &&
    losses realBits a b && losses wordBits c d && close a c && close b d

def walk (s : State) : ℕ → State
  | 0 => s
  | n+1 => next (walk s n)

def verify (s : State) : ℕ → Bool
  | 0 => true
  | n+1 => verify s n && check (walk s n)

end GeneralizedIntervalArithmetic.XorGrid
