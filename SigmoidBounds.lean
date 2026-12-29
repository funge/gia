import LogisticModelInference
import MonotoneIntegerBounds

namespace GeneralizedIntervalArithmetic.SigmoidBounds
open LogisticModelInference (sigmoid sigmoid_range sigmoid_strictMono)

/-- A degree-n Taylor polynomial and the remainder from Real.exp_bound.
Only evaluated on the reduced interval [-1,1]. -/
def polynomial (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (n+1), x ^ i / i.factorial

def remainder (n : ℕ) (x : ℚ) : ℚ :=
  |x| ^ (n+1) * ((↑(n+1).succ : ℚ) / ((Nat.factorial (n+1) : ℚ) * ↑(n+1)))

theorem exp_reduced (n : ℕ) {x : ℚ} (hx : |x| ≤ 1) :
    ((polynomial n x - remainder n x : ℚ) : ℝ) ≤ Real.exp x ∧
    Real.exp x ≤ ((polynomial n x + remainder n x : ℚ) : ℝ) := by
  have e := Real.exp_bound (x := (x : ℝ)) (by exact_mod_cast hx) (Nat.succ_pos n)
  have h : |Real.exp x - (polynomial n x : ℝ)| ≤ (remainder n x : ℝ) := by
    simpa only [polynomial,remainder,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_pow,Rat.cast_abs] using e
  rw [Rat.cast_sub,Rat.cast_add]
  rw [abs_le] at h
  constructor <;> linarith

/-- Restore the scale after division by 16. Clipping the lower
exponential estimate to zero keeps the power monotone. -/
def restore (x : ℚ) : ℚ :=
  let t := (max 0 x)^16
  t / (1+t)

private theorem restore_eq (x : ℚ) :
    (restore x : ℝ) = (max 0 (x:ℝ))^16 / (1+(max 0 (x:ℝ))^16) := by
  simp [restore]

private theorem increasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1+a) ≤ b / (1+b) := by
  have hb := ha.trans hab
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

def core (n : ℕ) (z : ℚ) : ℚ × ℚ :=
  let x := z / 16
  let p := polynomial n x
  let r := remainder n x
  (restore (p-r),restore (p+r))

theorem core_sound (n : ℕ) {z : ℚ} (hz : |z| ≤ 16) :
    ((core n z).1:ℝ) ≤ sigmoid z ∧ sigmoid z ≤ ((core n z).2:ℝ) := by
  have hx : |z/16| ≤ 1 := by rw [abs_div]; norm_num; linarith
  obtain ⟨lo,hi⟩ := exp_reduced n hx
  have eq : Real.exp z = Real.exp ((↑(z/16 : ℚ)):ℝ) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [core,restore_eq,sigmoid,eq]
  constructor
  · exact increasing (by positivity)
      (pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.exp_pos _).le lo) _)
  exact increasing (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le (hi.trans (le_max_right _ _)) _)

/-- For larger logits use monotonicity and the limiting values.
The tails remain sound even at very large rational arguments. -/
def point (n : ℕ) (z : ℚ) : ℚ × ℚ :=
  if z < -16 then (0,(core n (-16)).2)
  else if 16 < z then ((core n 16).1,1)
  else core n z

theorem point_sound (n : ℕ) (z : ℚ) :
    ((point n z).1:ℝ) ≤ sigmoid z ∧ sigmoid z ≤ ((point n z).2:ℝ) := by
  unfold point
  split
  · rename_i h
    exact ⟨by simpa using (sigmoid_range z).1.le,
      (sigmoid_strictMono (Rat.cast_lt.mpr h)).le.trans (core_sound n (by norm_num)).2⟩
  rename_i l
  split
  · rename_i h
    exact ⟨(core_sound n (by norm_num)).1.trans (sigmoid_strictMono (Rat.cast_lt.mpr h)).le,
      by simpa using (sigmoid_range z).2.le⟩
  rename_i u
  exact core_sound n (abs_le.mpr ⟨le_of_not_gt l,le_of_not_gt u⟩)

/-- Round outward to a dyadic grid between layers, limiting denominator
growth when the next polynomial is evaluated. -/
def down (bits : ℕ) (q : ℚ) : ℚ := (⌊q * 2^bits⌋ : ℤ) / (2:ℚ)^bits
def up (bits : ℕ) (q : ℚ) : ℚ := (⌈q * 2^bits⌉ : ℤ) / (2:ℚ)^bits

theorem down_le (bits : ℕ) (q : ℚ) : down bits q ≤ q :=
  (div_le_iff₀ (by positivity : (0:ℚ) < 2^bits)).mpr (Int.floor_le _)

theorem le_up (bits : ℕ) (q : ℚ) : q ≤ up bits q :=
  (le_div_iff₀ (by positivity : (0:ℚ) < 2^bits)).mpr (Int.le_ceil _)

def bounds (degree bits : ℕ) (z : QInterval) : QInterval :=
  ⟨down bits (point degree z.lo).1, up bits (point degree z.hi).2, by
    apply Rat.cast_le (K := ℝ) |>.mp
    exact (Rat.cast_le.mpr (down_le _ _)).trans ((point_sound _ _).1.trans
      ((sigmoid_strictMono.monotone (Rat.cast_le.mpr z.ordered)).trans
        ((point_sound _ _).2.trans (Rat.cast_le.mpr (le_up _ _)))))⟩

theorem sound (degree bits : ℕ) {z : QInterval} {x : ℝ} (hx : z.Contains x) :
    (bounds degree bits z).Contains (sigmoid x) := by
  refine monotone_endpoint_encloses (sigmoid_strictMono.monotone.monotoneOn _) ?_ ?_ hx
  · exact (Rat.cast_le.mpr (down_le _ _)).trans (point_sound _ _).1
  exact (point_sound _ _).2.trans (Rat.cast_le.mpr (le_up _ _))

end GeneralizedIntervalArithmetic.SigmoidBounds
