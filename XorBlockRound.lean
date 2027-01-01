import XorBlockSlope
import XorTerminal

namespace GeneralizedIntervalArithmetic.XorBlocks
open Binary64 (Word)
open Binary64Step (NearestEven value checkEven checkEven_sound)
open XorTerminal (Band val update unique_value distance)
open XorGrid (I Enc scale pt grid_sound)
open XorFast (Q)

-- Nearest-even is monotone, including when the inputs coincide at a tie.
theorem rounded_le {x y : ℝ} {a b : Word} (u : NearestEven x a) (v : NearestEven y b)
    (h : x ≤ y) : val a ≤ val b := by
  rcases h.eq_or_lt with rfl|h
  · exact (unique_value u v).le
  by_contra! bad
  have f := distance u v.1
  have g := distance v u.1
  rcases le_total x (val b) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at f
    linarith [neg_le_abs (x-val a)]
  rcases le_total (val a) y with k|k
  · rw [abs_of_nonneg (sub_nonneg.mpr k)] at g
    linarith [le_abs_self (y-val b)]
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at f
  rw [abs_of_nonpos (sub_nonpos.mpr k)] at g
  linarith [neg_le_abs (x-val a),le_abs_self (y-val b)]

/-- One word increases by k raw units on each of n steps.
A negative word therefore moves toward more negative values. -/
structure Lane where
  start : Word
  k : ℕ

namespace Lane
def atStep (a : Lane) (j : ℕ) : Word := a.start + j*a.k
def band (a : Lane) (n : ℕ) : Band :=
  ⟨a.start,a.atStep n,decide (2^63 ≤ a.start),Binary64.exponent a.start⟩

def stride (a : Lane) : ℚ := value (a.atStep 1) - value a.start
def line (a : Lane) (n : ℕ) : Form :=
  let c := XorGrid.coord Q a.start
  let d := XorGrid.coord Q (a.atStep 1) - c
  ⟨(a.band n).box,pt c,pt d⟩

def valid (a : Lane) (n : ℕ) : Bool :=
  decide ((a.band n).ready ∧ 0 < a.k) && XorGrid.onGrid Q (a.atStep 1)

variable {a : Lane} {j n : ℕ}

theorem inside (a : Lane) (h : j ≤ n) : (a.band n).has (a.atStep j) :=
  ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _⟩

private theorem offset {b : Band} (h : b.good) (t : ℕ) (ht : b.lo+t ≤ b.hi) :
    b.orient (val (b.lo+t)) = b.orient (val b.lo) + t*b.unit := by
  induction t with
  | zero => simp
  | succ i ih =>
    have l : b.lo+i ≤ b.hi := (Nat.le_succ _).trans ht
    rw [Nat.add_succ,b.spacing h ⟨Nat.le_add_right _ _,l⟩,ih l]
    push_cast
    ring

theorem affine (h : (a.band n).good) (hn : 0 < n) (hj : j ≤ n) :
    val (a.atStep j) = val a.start + j*(a.stride:ℝ) := by
  have eq (i : ℕ) (hi : i ≤ n) :
      (a.band n).orient (val (a.atStep i)) =
      (a.band n).orient (val a.start) + (i*a.k:ℕ)*(a.band n).unit :=
    offset h (i*a.k) (a.inside hi).2
  have first := eq 1 hn
  have here := eq j hj
  unfold Band.orient at first here
  rw [stride,Rat.cast_sub]
  change val (a.atStep j) = val a.start + j*(val (a.atStep 1) - val a.start)
  push_cast at first here
  split at first <;> rename_i e
  · rw [if_pos e,if_pos e] at here
    linear_combination -here + (j:ℝ)*first
  · rw [if_neg e,if_neg e] at here
    linear_combination here - (j:ℝ)*first

theorem tracks (h : a.valid n = true) (hn : 0 < n) (hj : j ≤ n) :
    Form.Holds j (a.line n) (val (a.atStep j)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have c := (grid_sound h.1.1.2.1).2
  have d := (grid_sound h.2).2
  refine ⟨Band.contains h.1.1 (a.inside hj),val a.start,(a.stride:ℝ),
    Band.contains h.1.1 ⟨le_rfl,h.1.1.1.1⟩,c,?_,affine h.1.1.1 hn hj⟩
  simp only [stride,Rat.cast_sub]
  exact XorGrid.minus d c


-- The candidate word is strictly closer than either neighbor. Use the
-- actual nearest-word relation, allowing any implementation of it.
private theorem center {b : Band} (h : b.good) {w r : Word} {x : ℝ}
    (hw : b.has w) (low : b.lo < w) (hr : NearestEven x r)
    (small : |x-val w| < (b.unit:ℝ)/2) : r = w := by
  have pred : b.has (w-1) := ⟨Nat.le_sub_one_of_lt low,(Nat.sub_le _ _).trans hw.2⟩
  have he := Band.spacing h pred
  rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt low)] at he
  have su := Band.spacing h hw
  have dn : b.lo ≤ w-1 ∧ w-1 ≤ b.hi+1 := ⟨pred.1,Nat.le_succ_of_le pred.2⟩
  have up : b.lo ≤ w+1 ∧ w+1 ≤ b.hi+1 := ⟨Nat.le_succ_of_le hw.1,Nat.succ_le_succ hw.2⟩
  have close := distance hr (Band.valid h ⟨hw.1,Nat.le_succ_of_le hw.2⟩)
  have sep : b.orient (val (w-1)) < b.orient (val r) ∧
      b.orient (val r) < b.orient (val (w+1)) := by
    have a := abs_lt.mp small
    have c := abs_lt.mp (close.trans_lt small)
    unfold Band.orient at *
    split_ifs at he su ⊢ <;> constructor <;> linarith
  have pos := (Band.positive h dn).trans sep.1
  have left := lt_of_not_ge (mt (Band.compare h dn hr.1 pos).2.mpr (not_le_of_gt sep.1))
  have right := lt_of_not_ge (mt (Band.compare h up hr.1 pos).1.mpr (not_le_of_gt sep.2))
  exact le_antisymm (Nat.le_of_lt_succ right)
    ((Nat.sub_add_cancel (Nat.zero_lt_of_lt low)) ▸ (Nat.succ_le_of_lt left))

def endpoint (z : ℤ) : ℚ := z / (scale Q : ℚ)
def proposal (z : ℤ) := XorGrid.propose Q z true

/-- Check rounding on the extremal gradients first, then require both
possible subtractions to land strictly inside the same translated cell. -/
def test (a : Lane) (n : ℕ) (g : I) :=
  let l := proposal g.1
  let u := proposal g.2
  a.valid n && checkEven (endpoint g.1) l && checkEven (endpoint g.2) u &&
    decide (-((a.band n).unit) < 2*a.stride + value l ∧
      2*a.stride + value u < (a.band n).unit)

theorem test_valid {g : I} (ok : a.test n g = true) : a.valid n = true := by
  simp only [test,Bool.and_eq_true] at ok
  exact ok.1.1.1

theorem nonzero {g : I} (ok : a.test n g = true) (hj : j ≤ n) :
    val (a.atStep j) ≠ 0 := by
  have h := test_valid ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw := a.inside hj
  have pos := Band.positive h.1.1.1 (w:=a.atStep j) ⟨hw.1,Nat.le_succ_of_le hw.2⟩
  intro e
  simp [Band.orient,e] at pos

theorem step {g : I} {x : ℝ} {R : ℝ → Word} (rn : ∀ z, NearestEven z (R z))
    (ok : a.test n g = true) (hj : j < n) (hx : Enc Q g x) :
    update R (a.atStep j) x = a.atStep (j+1) := by
  simp only [test,valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ready,positive⟩,_⟩,l⟩,u⟩,bounds⟩ := ok
  have endpt (z : ℤ) : (endpoint z : ℝ) = XorGrid.val Q z := by
    simp only [endpoint,XorGrid.val,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
  have left := rounded_le (checkEven_sound l) (rn x)
    ((endpt g.1).le.trans (XorGrid.ends hx).1)
  have right := rounded_le (rn x) (checkEven_sound u)
    ((XorGrid.ends hx).2.trans (endpt g.2).ge)
  have margins : -(↑(a.band n).unit : ℝ) < 2*(a.stride:ℝ) + val (proposal g.1) ∧
      2*(a.stride:ℝ) + val (proposal g.2) < (a.band n).unit := by
    unfold val
    exact_mod_cast bounds
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  have shift : val (a.atStep (j+1)) = val (a.atStep j) + a.stride := by
    rw [affine ready.1 hn hj,affine ready.1 hn hj.le]
    push_cast
    ring
  have low : (a.band n).lo < a.atStep (j+1) :=
    Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) positive)
  exact center ready.1 (a.inside hj) low (rn _) (by
    rw [shift,abs_lt]
    constructor <;> linarith)

end Lane
end GeneralizedIntervalArithmetic.XorBlocks
