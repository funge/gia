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

-- With x = a/d, use the common denominator d^n n! instead of reducing
-- rationals after each term. The final exponential may have over 100,000
-- bits, so divide only once, when rounding to the requested dyadic grid.
private def numerator (a : ℤ) (d : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => numerator a d n * d * (n+1 : ℕ) + a^(n+1)

private theorem num_eq (x : ℚ) : x * (x.den:ℚ) = x.num :=
  ((div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x)).symm

private theorem numerator_eq (n : ℕ) (x : ℚ) :
    (numerator x.num x.den n : ℚ) = polynomial n x * (x.den:ℚ)^n * n.factorial := by
  induction n with
  | zero => simp [numerator,polynomial]
  | succ n ih =>
    have hp : polynomial (n+1) x = polynomial n x + x^(n+1) / (n+1).factorial :=
      Finset.sum_range_succ _ _
    rw [numerator,hp]
    push_cast
    rw [ih,Nat.factorial_succ]
    push_cast
    have hd : (n.factorial:ℚ) ≠ 0 := by positivity
    field_simp
    rw [← num_eq x]
    ring

private def fraction (n : ℕ) (x : ℚ) (upper : Bool) : ℕ × ℕ :=
  let k := n+1
  let p := numerator x.num x.den n * x.den * k * k
  let r : ℤ := (x.num.natAbs : ℤ)^k * (k+1 : ℕ)
  let t := (if upper then p+r else p-r).toNat ^ 16
  let d := x.den^k * k.factorial * k
  (t,d^16 + t)

private theorem fraction_eq (n : ℕ) (x : ℚ) (upper : Bool) :
    let f := fraction n x upper
    (f.1:ℚ) / f.2 = restore (if upper then polynomial n x + remainder n x
                              else polynomial n x - remainder n x) := by
  let k := n+1
  let p := numerator x.num x.den n * x.den * k * k
  let r : ℤ := (x.num.natAbs : ℤ)^k * (k+1 : ℕ)
  let d := x.den^k * k.factorial * k
  have hd : (0:ℚ) < d := by unfold d k; have := x.den_pos; positivity
  have hp : (p:ℚ) / d = polynomial n x := by
    unfold p d k
    rw [Nat.factorial_succ]
    push_cast
    rw [numerator_eq,pow_succ]
    have := x.den_pos
    have := Nat.factorial_pos n
    field_simp
    ring
  have hr : (r:ℚ) / d = remainder n x := by
    unfold r d k remainder
    push_cast
    rw [← num_eq x,abs_mul,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den),mul_pow]
    have := x.den_pos
    have := Nat.factorial_pos (n+1)
    field_simp
    ring
  let a := if upper then p+r else p-r
  have ha : (a:ℚ) / d = (if upper then polynomial n x + remainder n x
                             else polynomial n x - remainder n x) := by
    cases upper <;> simp [a,add_div,sub_div,hp,hr]
  dsimp only
  rw [← ha,restore]
  have he : max 0 ((a:ℚ) / d) = (a.toNat:ℚ) / d := by
    rw [← zero_div (d:ℚ),max_div_div_right hd.le,← Int.cast_natCast a.toNat,Int.toNat_eq_max,Int.cast_max,Int.cast_zero,max_comm]
  rw [he,div_pow]
  change ((a.toNat^16:ℕ):ℚ) / ((d^16 + a.toNat^16:ℕ):ℚ) = _
  push_cast
  field_simp

private def rounded (n bits : ℕ) (z : ℚ) (upper : Bool) : ℚ :=
  if z < -16 ∨ 16 < z then
    if upper then up bits (point n z).2 else down bits (point n z).1
  else
    let f := fraction n (z / 16) upper
    let a : ℤ := f.1 * 2^bits
    let m := if upper then -((-a) / (f.2:ℤ)) else a / (f.2:ℤ)
    (m:ℚ) / 2^bits

private theorem rounded_eq (n bits : ℕ) (z : ℚ) (upper : Bool) :
    rounded n bits z upper =
      if upper then up bits (point n z).2 else down bits (point n z).1 := by
  unfold rounded
  split
  · rfl
  rename_i h
  simp only [not_or] at h
  have eq := fraction_eq n (z/16) upper
  cases upper <;> simp only [point,if_neg h.1,if_neg h.2,core,Bool.false_eq_true,
    if_false,if_true,down,up] at eq ⊢
  · rw [← eq,div_mul_eq_mul_div,← Rat.floor_intCast_div_natCast]
    push_cast
    rfl
  · rw [← eq,div_mul_eq_mul_div,← Rat.ceil_intCast_div_natCast]
    push_cast
    rfl

def bounds (degree bits : ℕ) (z : QInterval) : QInterval :=
  ⟨rounded degree bits z.lo false, rounded degree bits z.hi true, by
    simp only [rounded_eq,Bool.false_eq_true,if_false,if_true]
    apply Rat.cast_le (K := ℝ) |>.mp
    exact (Rat.cast_le.mpr (down_le _ _)).trans ((point_sound _ _).1.trans
      ((sigmoid_strictMono.monotone (Rat.cast_le.mpr z.ordered)).trans
        ((point_sound _ _).2.trans (Rat.cast_le.mpr (le_up _ _)))))⟩

/-- Integer evaluation gives exactly the original Taylor endpoints. -/
theorem bounds_eq (degree bits : ℕ) (z : QInterval) :
    (bounds degree bits z).lo = down bits (point degree z.lo).1 ∧
    (bounds degree bits z).hi = up bits (point degree z.hi).2 := by
  simp [bounds,rounded_eq]

theorem sound (degree bits : ℕ) {z : QInterval} {x : ℝ} (hx : z.Contains x) :
    (bounds degree bits z).Contains (sigmoid x) := by
  refine monotone_endpoint_encloses (sigmoid_strictMono.monotone.monotoneOn _) ?_ ?_ hx
  · rw [(bounds_eq degree bits z).1]
    exact (Rat.cast_le.mpr (down_le _ _)).trans (point_sound _ _).1
  rw [(bounds_eq degree bits z).2]
  exact (point_sound _ _).2.trans (Rat.cast_le.mpr (le_up _ _))

end GeneralizedIntervalArithmetic.SigmoidBounds
