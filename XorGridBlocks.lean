import XorGrid

namespace GeneralizedIntervalArithmetic.XorGrid

-- Store just the start of each ten-step replay. Neither the checkpoint
-- generator nor its serialization is trusted by the soundness proof.
abbrev Snapshot := (I × I × I × I × I) × (ℕ × ℕ × ℕ × ℕ × ℕ)

def pack {α : Type} (v : Five α) := (v.d,v.w,v.b,v.v,v.c)

def unpack {α : Type} (v : α × α × α × α × α) : Five α :=
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩

def encode (s : State) : Snapshot := (pack s.1,pack s.2)
def decode (v : Snapshot) : State := (unpack v.1,unpack v.2)

private def generate (s : State) : List Snapshot := Id.run do
  let mut state := s
  let mut rows := #[]
  for _ in List.range 100 do
    state := walk state 10
    rows := rows.push (encode state)
  return rows.toList

private def more (xs : List Snapshot) := generate (decode (xs.getD 99 (encode start)))

set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

private def d1 : List Snapshot := eval% (generate start)
private def d2 : List Snapshot := eval% (more d1)
private def d3 : List Snapshot := eval% (more d2)
private def d4 : List Snapshot := eval% (more d3)
private def d5 : List Snapshot := eval% (more d4)
private def d6 : List Snapshot := eval% (more d5)
private def d7 : List Snapshot := eval% (more d6)
private def d8 : List Snapshot := eval% (more d7)
private def d9 : List Snapshot := eval% (more d8)
private def d10 : List Snapshot := eval% (more d9)

def checkpoint : ℕ → State
  | 0 => start
  | i+1 =>
    let group := [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10].getD (i/100) []
    decode (group.getD (i%100) (encode start))

def block (i : ℕ) : Bool :=
  let s := checkpoint i
  verify s 10 && decide (walk s 10 = checkpoint (i+1))

end GeneralizedIntervalArithmetic.XorGrid
