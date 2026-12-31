import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid
open XorFast (Q evalBatch)

def peak := 19558

def shrink (p : ℕ) (a : I) : I :=
  (a.1 / (scale (p-Q) : ℤ),-(-a.2 / (scale (p-Q) : ℤ)))

def loss (s : Five I) := (evalBatch Q s).1
def next (s : Five I) := exactNext s (evalBatch Q s).2

def compareAt (i : ℕ) (a b : I) : Bool :=
  if i < peak then decide ((i:ℤ)*a.2 < (i+1:ℤ)*b.1)
  else decide ((i+1:ℤ)*b.2 < (i:ℤ)*a.1)

def check (i : ℕ) (s t : Five I) : ℕ → Bool
  | 0 => decide (s = t)
  | n+1 => compareAt i (loss s) (loss (next s)) && check (i+1) (next s) t n

def run (s : Five I) (n : ℕ) := Nat.repeat next n s
abbrev RowData := I × I × I × I × I
abbrev Table := List (List RowData)
def generate (s : Five I) (width : ℕ) : Table := Id.run do
  let mut state := s
  let mut rows := #[]
  for _ in List.range 8 do
    let mut row := #[]
    for _ in List.range width do
      state := run state 10
      row := row.push (pack state)
    rows := rows.push row.toList
  return rows.toList

def atBlock (s : Five I) (width : ℕ) (rows : Table) (i : ℕ) : Five I :=
  if i = 0 then s else unpack ((rows.getD ((i-1)/width) []).getD ((i-1)%width) (pack s))

def Linked (i : ℕ) (s : Five I) (width : ℕ) : Prop :=
  ∃ rows : Table, ∀ a : Fin 8, ∀ b : Fin width,
    let f := atBlock s width rows
    let k := a.val*width+b.val
    check (i+10*k) (f k) (f (k+1)) 10 = true

def early (k : ℕ) := map (shrink realBits) (checkpoint k).1
def late (s : State) := map XorFast.shrink s.1
end GeneralizedIntervalArithmetic.XorPeak
