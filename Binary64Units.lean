namespace GeneralizedIntervalArithmetic.Binary64

/-- An unsigned raw-word input; `decode` rejects values outside 64 bits.
Using Nat avoids implicit modular wrapping of out-of-range literals. -/
abbrev Word := Nat

def exponent (w : Word) : Nat := w / 2^52 % 2048
def fraction (w : Word) : Nat := w % 2^52

end GeneralizedIntervalArithmetic.Binary64

namespace GeneralizedIntervalArithmetic.Binary64Format

def significand (w : Binary64.Word) : Nat :=
  if Binary64.exponent w = 0 then Binary64.fraction w else 2^52 + Binary64.fraction w

end GeneralizedIntervalArithmetic.Binary64Format

namespace GeneralizedIntervalArithmetic.Binary64

/-- Exact count of minimum subnormal units. A normal value shifts the
significand by the biased exponent minus one. Both signed zeros give zero. -/
def units (w : Word) : Option Int :=
  if w ≥ 2^64 ∨ exponent w = 2047 then none
  else
    let k : Int := (Binary64Format.significand w : Int) * 2 ^ (exponent w - 1)
    some (if w < 2^63 then k else -k)

end GeneralizedIntervalArithmetic.Binary64
