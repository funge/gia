import XorBlocks

namespace GeneralizedIntervalArithmetic.XorShort
open XorTerminal (Band val distance)
open Binary64Step (NearestEven)
open XorBlocks (Lane)
open XorFast (Q)
open XorGrid (I Enc scale grid_sound pos)

/-- A band of candidate gradient words. The word nearest to an enclosed
real is at most one spacing away, even at a midpoint. -/
private theorem nearby {b : Band} (h : b.good) {x : ℝ}
    (l : b.orient (val b.lo) ≤ b.orient x) (u : b.orient x ≤ b.orient (val b.hi))
    {r : Binary64.Word} (hr : NearestEven x r) : |x - val r| ≤ (b.unit:ℝ) := by
  let P (w : ℕ) := b.lo ≤ w ∧ b.orient x ≤ b.orient (val w)
  have ex : ∃ w, P w := ⟨b.hi,h.1,u⟩
  let w := Nat.find ex
  have hw : P w := Nat.find_spec ex
  have bound : w ≤ b.hi := Nat.find_min' ex ⟨h.1,u⟩
  refine (distance hr (Band.valid h (w:=w) ⟨hw.1,Nat.le_succ_of_le bound⟩)).trans ?_
  have lo : b.orient (val w) ≤ b.orient x + b.unit := by
    rcases hw.1.eq_or_lt with e|lt
    · have pos : (0:ℝ) < b.unit := by unfold Band.unit; positivity
      rw [← e]
      exact l.trans (le_add_of_nonneg_right pos.le)
    have pred := Nat.le_sub_one_of_lt lt
    have earlier : b.orient (val (w-1)) < b.orient x := by
      exact lt_of_not_ge fun bad => Nat.find_min ex (Nat.sub_lt (Nat.zero_lt_of_lt lt)
        (by decide : 0 < 1)) ⟨pred,bad⟩
    have s := Band.spacing h (w:=w-1) ⟨pred,(Nat.sub_le _ _).trans bound⟩
    rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt lt)] at s
    exact s.le.trans (add_le_add_right earlier.le _)
  have hi := hw.2
  unfold Band.orient at hi lo
  split_ifs at hi lo <;> rw [abs_le] <;> constructor <;> linarith

def gradientBand (i : I) : Band :=
  let a := Lane.proposal i.1
  let b := Lane.proposal i.2
  let l := min a b - 1
  ⟨l,max a b + 1,decide (2^63 ≤ l),Binary64.exponent l⟩

def spacing (b : Band) : ℕ := 2^(Q+b.exp-1075)
def sized (b : Band) : Prop := 1075 ≤ Q+b.exp ∧ b.exp ≤ 1075
instance (b : Band) : Decidable (sized b) := by unfold sized; infer_instance

theorem size_eq {b : Band} (h : sized b) :
    (b.unit:ℝ) * scale Q = (spacing b : ℝ) := by
  have e : Q = (1075-b.exp) + (Q+b.exp-1075) := by unfold sized at h; omega
  simp only [Band.unit,scale,spacing,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),mul_comm,← pow_add,← e]

def covers (b : Band) (i : I) : Bool :=
  decide (b.ready ∧ sized b ∧ b.box.1 ≤ i.1 ∧ i.2 ≤ b.box.2)

theorem error {b : Band} {i : I} (ok : covers b i = true)
    {x : ℝ} (hx : Enc Q i x) {r : Binary64.Word} (hr : NearestEven x r) :
    |x * scale Q - val r * scale Q| ≤ (spacing b:ℝ) := by
  obtain ⟨ready,unit,hl,hu⟩ := of_decide_eq_true ok
  have h : Enc Q b.box x :=
    ⟨(Int.cast_le.mpr hl).trans hx.1,hx.2.trans (Int.cast_le.mpr hu)⟩
  have a := (grid_sound ready.2.1).2
  have c := (grid_sound ready.2.2).2
  have e : b.orient (val b.lo) ≤ b.orient x ∧ b.orient x ≤ b.orient (val b.hi) := by
    cases hn : b.neg <;> simp only [Band.box,Band.orient,hn,Bool.false_eq_true,
      ↓reduceIte,neg_le_neg_iff,Enc,XorGrid.pt] at a c h ⊢
    · exact ⟨le_of_mul_le_mul_right (a.2.trans h.1) (pos Q),
        le_of_mul_le_mul_right (h.2.trans c.1) (pos Q)⟩
    · exact ⟨le_of_mul_le_mul_right (h.2.trans a.1) (pos Q),
        le_of_mul_le_mul_right (c.2.trans h.1) (pos Q)⟩
  rw [← sub_mul,abs_mul,abs_of_pos (pos Q),← size_eq unit]
  exact mul_le_mul_of_nonneg_right (nearby ready.1 e.1 e.2 hr) (pos Q).le

/-- Gradient in the direction opposite the parameter sign, at offset j.
Inflate by a gradient spacing before testing the final subtraction. -/
structure Line where
  base : I
  rate : I
  u : ℕ

namespace Line
def low (a : Line) (j : ℕ) := a.base.1 + j*a.rate.1
def high (a : Line) (j : ℕ) := a.base.2 + j*a.rate.2
def ticks (a : Line) (j : ℕ) := (a.low j + a.u).toNat / (2*a.u)
def test (a : Line) (l h j : ℕ) : Bool :=
  let k := a.ticks j
  let t : ℤ := 2*(k*a.u : ℕ)
  decide (l ≤ k ∧ k ≤ h ∧ t < a.low j + a.u ∧ a.high j < t + a.u)

def shift (a : Line) : ℕ → ℕ
  | 0 => 0
  | j+1 => a.shift j + a.ticks j

def scan (a : Line) (l h : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => a.test l h j && a.scan l h j

theorem checked {a : Line} {l h n j : ℕ} (ok : a.scan l h n = true) (hj : j < n) :
    l ≤ a.ticks j ∧ a.ticks j ≤ h ∧
    (2:ℤ)*(a.ticks j*a.u : ℕ) < a.low j + a.u ∧
    a.high j < (2:ℤ)*(a.ticks j*a.u : ℕ) + a.u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact of_decide_eq_true ok.1
    exact ih ok.2 lt

theorem limits {a : Line} {l h n j : ℕ} (ok : a.scan l h n = true) (hj : j ≤ n) :
    j*l ≤ a.shift j ∧ a.shift j ≤ j*h := by
  induction j with
  | zero => simp [shift]
  | succ j ih =>
    have t := checked ok hj
    have e := ih (Nat.le_of_succ_le hj)
    rw [shift,Nat.succ_mul,Nat.succ_mul]
    exact ⟨Nat.add_le_add e.1 t.1,Nat.add_le_add e.2 t.2.1⟩

end Line
end GeneralizedIntervalArithmetic.XorShort
