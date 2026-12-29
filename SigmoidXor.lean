import SigmoidBinary64
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases

namespace GeneralizedIntervalArithmetic.SigmoidXor
open SigmoidBackprop SigmoidGradient

private def directWeight (_ : Fin 2) : ℚ := -42/10
private def hiddenWeight (_ : Fin 1) (_ : Fin 2) : ℚ := -64/10
private def hiddenBias (_ : Fin 1) : ℚ := 22/10
private def readoutWeight (_ : Fin 1) : ℚ := -94/10

/-- Rumelhart, Hinton and Williams, PDP vol. 1 (1986), ch. 8, p. 331,
Figure 3. Interpret the seven printed decimals as exact rationals.
Both inputs also feed the output directly. -/
def parameters : Params ℚ 2 1 :=
  (directWeight, hiddenWeight, hiddenBias, readoutWeight, 63/10)

def target (u v : Bool) : ℚ := if u == v then 0 else 1

def neighborhood (b : Bool) : QInterval :=
  if b then ⟨31/32,33/32,by norm_num⟩ else ⟨-1/32,1/32,by norm_num⟩

def box (u v : Bool) : Fin 2 → QInterval := ![neighborhood u,neighborhood v]

/-- Modest precision suffices for a strict separation certificate. -/
def report (u v : Bool) := run 5 24 parameters (box u v) (target u v)

private def check (u v : Bool) : Bool :=
  let r := report u v
  let hiddenBias := r.grad.2.2.1 0
  let offset := r.grad.2.2.2.2
  if u == v then decide (r.prediction.hi < 1/4 ∧ hiddenBias.hi < 0 ∧ 0 < offset.lo)
  else decide (3/4 < r.prediction.lo ∧ 0 < hiddenBias.lo ∧ offset.hi < 0)

set_option maxHeartbeats 800000 in
theorem checked (u v : Bool) : check u v = true := by
  cases u <;> cases v <;> decide +kernel

/-- For every real input in each closed box, certify the prediction
margin, the full derivative table and the opposing bias signs. -/
theorem certified (u v : Bool) {x : Fin 2 → ℝ} (hx : IntervalDotProduct.InBox (box u v) x) :
    let p := real parameters
    let t := (target u v : ℝ)
    let g := gradient p x t
    HasFDerivAt (loss x t) (pairing g) p ∧ Contains (report u v).grad g ∧
      (if u == v then predict p x < 1/4 ∧ g.2.2.1 0 < 0 ∧ 0 < g.2.2.2.2
       else 3/4 < predict p x ∧ 0 < g.2.2.1 0 ∧ g.2.2.2.2 < 0) := by
  intro p t g
  have h : (report u v).prediction.Contains (predict p x) ∧ Contains (report u v).grad g :=
    run_sound 5 24 parameters hx (target u v)
  refine ⟨hasFDerivAt_loss _ _ _,h.2,?_⟩
  have b := h.2.2.2.1 0
  have c := h.2.2.2.2.2
  have test := checked u v
  split <;> rename_i eq <;> simp only [check,eq,Bool.false_eq_true,if_true,if_false,decide_eq_true_eq] at test
  · exact ⟨h.1.2.trans_lt (by simpa using (Rat.cast_lt (K := ℝ)).mpr test.1),
      b.2.trans_lt (by exact_mod_cast test.2.1),lt_of_lt_of_le (by exact_mod_cast test.2.2) c.1⟩
  exact ⟨lt_of_lt_of_le (by simpa using (Rat.cast_lt (K := ℝ)).mpr test.1) h.1.1,
    lt_of_lt_of_le (by exact_mod_cast test.2.1) b.1,c.2.trans_lt (by exact_mod_cast test.2.2)⟩

open SigmoidBinary64

def pointInput (u v : Bool) : Fin 2 → QInterval :=
  ![.point (if u then 1 else 0),.point (if v then 1 else 0)]

def coords : List (Coord 2 1) :=
  [.prediction,.direct 0,.direct 1,.weight 0 0,.weight 0 1,.bias 0,.readout 0,.offset]

private def proposals (u v : Bool) : List (ℕ × ℕ) :=
  let t := table 17 80 parameters (pointInput u v) (target u v) true
  coords.map fun q =>
    match t.get q with
    | some B => (B.lo,B.hi)
    | none => (2^64,2^64)

/-- Generate candidate numerals at elaboration time. Missing entries
decode as invalid, and every pair is checked independently below. -/
def certificate (u v : Bool) (q : Coord 2 1) : HardwareAddition.Bounds Binary64.Word :=
  let row := match u,v with
    | false,false => eval% (proposals false false)
    | false,true => eval% (proposals false true)
    | true,false => eval% (proposals true false)
    | true,true => eval% (proposals true true)
  let w := row.getD (coords.idxOf q) (2^64,2^64)
  ⟨w.1,w.2⟩

set_option maxHeartbeats 1500000 in
private theorem verified (u v : Bool) (q : Coord 2 1) :
    let r := run 17 80 parameters (pointInput u v) (target u v)
    verify (select r.prediction r.grad q) (certificate u v q) = true := by
  cases q with
  | prediction | offset => cases u <;> cases v <;> decide +kernel
  | direct i => fin_cases i <;> cases u <;> cases v <;> decide +kernel
  | weight j i => fin_cases j; fin_cases i <;> cases u <;> cases v <;> decide +kernel
  | bias j | readout j => fin_cases j; cases u <;> cases v <;> decide +kernel

/-- For all four exact Boolean inputs and all eight coordinates,
the certified word pair is the tightest finite binary64 enclosure. -/
theorem tightest (u v : Bool) (q : Coord 2 1) :
    let p := real parameters
    let x : Fin 2 → ℝ := ![if u then 1 else 0,if v then 1 else 0]
    GradientOptimal.Tightest (certificate u v q)
      {select (predict p x) (gradient p x (target u v)) q} := by
  intro p x
  have hx : IntervalDotProduct.InBox (pointInput u v) x := by
    intro i
    fin_cases i <;> cases u <;> cases v <;>
      norm_num [x,pointInput,QInterval.Contains,QInterval.point]
  exact verify_sound (select_sound 17 80 parameters hx (target u v) q) (verified u v q)

end GeneralizedIntervalArithmetic.SigmoidXor
