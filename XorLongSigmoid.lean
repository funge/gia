import XorLongGrid
import XorGridSigmoid

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid
open LogisticModelInference (sigmoid sigmoid_range sigmoid_strictMono)

-- The natural-number implementation uses the same directed rounding
-- and Taylor remainder bound as the signed grid.
private theorem quot_eq (x d : ℕ) (u : Bool) (hd : 0 < d) :
    (quot u x d : ℤ) = rnd u x d := by
  cases u
  · exact Int.natCast_ediv x d
  · cases d with
    | zero => omega
    | succ d =>
      change (((x + (d+1-1))/(d+1) : ℕ) : ℤ) = -(-(x:ℤ) / ↑(d+1))
      cases x with
      | zero => simp [Nat.div_eq_of_lt (Nat.lt_succ_self d)]
      | succ x =>
        rw [show x+1+(d+1-1) = x+(d+1) by omega, Nat.add_div_right _ hd,
          Nat.cast_succ x, ← Int.negSucc_eq, Int.negSucc_ediv_ofNat_succ, Int.neg_negSucc]

private theorem N_eq (x d n : ℕ) : (N x d n : ℤ) = num x d n := by
  induction n with
  | zero => simp [N,num]
  | succ n ih =>
    rw [N,num]
    push_cast
    rw [ih]

private theorem small_sound (p x : ℕ) (u : Bool) (h : x ≤ scale p * 2^32) :
    Dir u (val p (small p u x)) (Real.exp (val p x / 2^32)) := by
  let d := scale p * 2^32
  let n := deg p
  let k := n+1
  let t := N x d n*d*k*k
  let r := x^k*(k+1)
  let z := (x:ℚ)/d
  have hd : 0 < d := by unfold d scale; positivity
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show x ≤ d from h)
  have e := SigmoidBounds.exp_reduced n hz
  have ex : val p x / 2^32 = (z:ℝ) := by norm_num [z,d,val,div_div]
  rw [ex]
  change Dir u (val p (quot u ((if u then t+r else t-r)*scale p)
    (d^k*k.factorial*k))) _
  rw [quot_eq _ _ _ (by unfold k; positivity)]
  apply (rounding _ _ _ _).trans
  rw [Int.natCast_mul,Int.cast_mul,Int.cast_natCast (scale p),mul_div_right_comm,mul_div_cancel_right₀ _ (pos p).ne']
  have eq := congrArg (fun q : ℚ => (q:ℝ)) (taylor x d n hd u)
  dsimp only at eq
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at eq
  have et : (t:ℤ) = num x d n*d*k*k := by unfold t; rw [Int.natCast_mul,Int.natCast_mul,
    Int.natCast_mul,N_eq]
  have er : (r:ℤ) = ((x:ℤ).natAbs:ℤ)^k * (k+1:ℕ) := by simp [r]
  cases u
  all_goals simp only [Bool.false_eq_true, if_false, if_true] at eq
  · by_cases le : r ≤ t
    · simp only [Bool.false_eq_true,if_false,Int.ofNat_sub le,et,er]
      rw [eq]
      exact e.1
    · have lt : t-r = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp only [Dir,Bool.false_eq_true,if_false,lt,Int.natCast_zero,Int.cast_zero,zero_div]
      exact (Real.exp_pos _).le
  · simp only [if_true,Int.natCast_add t r,et,er]
    rw [eq]
    exact e.2

private theorem boost {p a : ℕ} {u : Bool} {x : ℝ} (hx : 0 ≤ x)
    (h : Dir u (val p a) x) :
    Dir u (val p (quot u (a^16) ((scale p)^15))) (x^16) := by
  rw [quot_eq _ _ _ (by unfold scale; positivity)]
  simpa only [XorGrid.pow16,Int.toNat_natCast] using XorGrid.raise hx h

private theorem positive (p x : ℕ) (u : Bool) (h : x ≤ scale p * 2^32) :
    Dir u (val p (posSig p u x)) (sigmoid (val p x)) := by
  have e := (Real.exp_pos (val p x / 2^32)).le
  have h₁ := boost e (small_sound p x u h)
  have h₂ := boost (by positivity) h₁
  have h₃ := boost (by positivity) h₂
  have h₄ := boost (by positivity) h₃
  have h₅ := boost (by positivity) h₄
  have h₆ := boost (by positivity) h₅
  have h₇ := boost (by positivity) h₆
  have h₈ := XorGrid.finish (by positivity) h₇
  simp only [Int.toNat_natCast] at h₈
  have eq (z : ℝ) :
      (((((((Real.exp (z / 2^32)^16)^16)^16)^16)^16)^16)^16)^16 = Real.exp z := by
    simp only [← pow_mul,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [eq] at h₈
  unfold posSig
  dsimp only
  rw [quot_eq _ _ _ (by unfold scale; positivity)]
  exact h₈

theorem ep_sound (p : ℕ) (a : ℤ) (u : Bool) :
    Dir u (val p (ep p u a)) (sigmoid (val p a)) := by
  unfold ep
  split
  · rename_i h
    split
    · rename_i ha
      have e := positive p a.natAbs (!u) h
      have eq : sigmoid (val p a) = 1 - sigmoid (val p (a.natAbs:ℤ)) := by
        rw [Int.natCast_natAbs,abs_of_neg ha]
        have neg : val p (-a) = -val p a := by simp [val,neg_div]
        rw [neg,sigmoid,sigmoid,Real.exp_neg]
        have := Real.exp_pos (val p a)
        field_simp
        ring
      rw [eq]
      have f (b : ℕ) : val p ((scale p:ℤ)-b) = 1-val p b := by
        simp [val,sub_div,(pos p).ne']
      rw [f]
      cases u <;> exact sub_le_sub_left e _
    · rename_i ha
      have e := positive p a.natAbs u h
      rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt ha)] at e
      exact e
  · cases u <;> simp [Dir,val,(pos p).ne'] <;> first
      | exact (sigmoid_range _).1.le
      | exact (sigmoid_range _).2.le

theorem act_sound {p : ℕ} {a : I} {x : ℝ} (h : Enc p a x) : Enc p (act p a) (sigmoid x) := by
  obtain ⟨l,r⟩ := ends h
  constructor
  · apply (div_le_iff₀ (pos p)).mp
    exact le_trans (ep_sound p _ false) (sigmoid_strictMono.monotone l)
  · apply (le_div_iff₀ (pos p)).mp
    exact le_trans (sigmoid_strictMono.monotone r) (ep_sound p _ true)

end GeneralizedIntervalArithmetic.XorFast
