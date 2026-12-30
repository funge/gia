import XorGridBounds

namespace GeneralizedIntervalArithmetic.XorGrid
open LogisticModelInference (sigmoid sigmoid_range sigmoid_strictMono)
open SigmoidBounds (polynomial remainder)

-- The reduced argument is a/d. Keep d arbitrary so we never have to
-- cancel the common factors of a and the power-of-two denominator.
private theorem num_eq (a : ℤ) (d n : ℕ) (hd : 0 < d) :
    (num a d n : ℚ) = polynomial n ((a:ℚ)/d) * (d:ℚ)^n * n.factorial := by
  induction n with
  | zero => simp [num,polynomial]
  | succ n ih =>
    have hp (x : ℚ) : polynomial (n+1) x = polynomial n x + x^(n+1) / (n+1).factorial :=
      Finset.sum_range_succ _ _
    rw [num,hp]
    push_cast
    rw [ih,Nat.factorial_succ]
    push_cast
    have := Nat.factorial_pos n
    field_simp
    ring

private theorem taylor (a : ℤ) (d n : ℕ) (hd : 0 < d) (u : Bool) :
    let k := n+1
    let t := num a d n * d * k * k
    let r : ℤ := (a.natAbs : ℤ)^k * (k+1 : ℕ)
    let x := (a:ℚ)/d
    ((if u then t+r else t-r : ℤ):ℚ) / ((d^k * k.factorial * k : ℕ):ℚ) =
      if u then polynomial n x + remainder n x else polynomial n x - remainder n x := by
  intro k t r x
  have hp : (t:ℚ) / ((d^k * k.factorial * k : ℕ):ℚ) = polynomial n x := by
    unfold t k x
    rw [Nat.factorial_succ]
    push_cast
    rw [num_eq a d n hd,pow_succ]
    have := Nat.factorial_pos n
    field_simp
    ring
  have hr : (r:ℚ) / ((d^k * k.factorial * k : ℕ):ℚ) = remainder n x := by
    unfold r k x remainder
    push_cast
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d)]
    have := Nat.factorial_pos (n+1)
    field_simp
    ring_nf
    simp
  cases u <;> simp only [Bool.false_eq_true,if_false,if_true,Int.cast_sub,Int.cast_add,
    add_div,sub_div,hp,hr]

private theorem small (p : ℕ) (a : ℤ) (u : Bool) (h : a.natAbs ≤ scale p * 65536) :
    Dir u (val p (expSmall p u a)) (Real.exp (val p a / 65536)) := by
  let d := scale p * 65536
  let n := degree p
  let x := (a:ℚ)/d
  have hd : 0 < d := by unfold d scale; positivity
  have hx : |x| ≤ 1 := by
    rw [show x = (a:ℚ)/d from rfl, abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d),
      div_le_iff₀ (by positivity),one_mul]
    have hh : (a.natAbs : ℚ) ≤ d := by exact_mod_cast (show a.natAbs ≤ d from h)
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at hh
    exact hh
  have e := SigmoidBounds.exp_reduced n hx
  have ex : val p a / 65536 = (x:ℝ) := by simp [x,d,val,div_div_eq_mul_div]; ring
  rw [ex]
  unfold expSmall
  dsimp only
  apply (rounding _ _ _ _).trans
  have eq := congrArg (fun q : ℚ => (q:ℝ)) (taylor a d n hd u)
  dsimp only at eq
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at eq
  rw [Int.cast_mul,Int.cast_natCast,mul_div_right_comm, mul_div_cancel_right₀ _ (pos p).ne']
  rw [eq]
  cases u
  · exact e.1
  · exact e.2

private theorem lift16 {u : Bool} {p : ℕ} {a : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (h : Dir u (val p a) x) :
    Dir u (((a.toNat^16 : ℕ):ℝ) / ((scale p:ℝ)^16)) (x^16) := by
  rw [Nat.cast_pow,← div_pow,← Int.cast_natCast a.toNat,Int.toNat_eq_max,Int.cast_max,
    Int.cast_zero,← max_div_div_right (pos p).le,zero_div]
  cases u
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le h hx) _
  · exact pow_le_pow_left₀ hx (le_trans h (le_max_left _ _)) _

private theorem raise {u : Bool} {p : ℕ} {a : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (h : Dir u (val p a) x) : Dir u (val p (pow16 p u a)) (x^16) := by
  apply (rounding _ _ _ _).trans
  rw [Int.cast_natCast,Nat.cast_pow (scale p),div_div]
  rw [← pow_succ]
  exact lift16 hx h

private theorem mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a/(1+a) ≤ b/(1+b) := by
  have hb := ha.trans h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

private theorem finish {u : Bool} {p : ℕ} {a : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (h : Dir u (val p a) x) :
    let t := a.toNat^16
    Dir u (val p (rnd u (t * scale p : ℕ) ((scale p)^16+t))) (x^16/(1+x^16)) := by
  intro t
  apply (rounding _ _ _ _).trans
  have hs := pos p
  have eq : (((t * scale p : ℕ):ℤ):ℝ) / (((scale p)^16 + t : ℕ):ℝ) / scale p =
      ((t:ℝ) / (scale p:ℝ)^16) / (1 + (t:ℝ) / (scale p:ℝ)^16) := by
    push_cast
    field_simp
    ring
  rw [eq]
  have h' := lift16 hx h
  cases u
  · exact mono (by positivity) h'
  · exact mono (by positivity) h'

theorem endpoint_sound (p : ℕ) (a : ℤ) (u : Bool) :
    Dir u (val p (endpoint p u a)) (sigmoid (val p a)) := by
  unfold endpoint
  split
  · rename_i h
    have e := Real.exp_pos (val p a / 65536)
    have h₁ := raise e.le (small p a u h)
    have h₂ := raise (pow_nonneg e.le _) h₁
    have h₃ := raise (pow_nonneg (pow_nonneg e.le _) _) h₂
    have h₄ := finish (pow_nonneg (pow_nonneg (pow_nonneg e.le _) _) _) h₃
    have eq : (((Real.exp (val p a / 65536)^16)^16)^16)^16 = Real.exp (val p a) := by
      rw [← pow_mul,← pow_mul,← pow_mul,← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    dsimp only at h₄
    rw [eq] at h₄
    exact h₄
  · cases u <;> simp [Dir,val,(pos p).ne'] <;> first
      | exact (sigmoid_range _).1.le
      | exact (sigmoid_range _).2.le

theorem activate {p : ℕ} {a : I} {x : ℝ} (h : Enc p a x) : Enc p (sig p a) (sigmoid x) := by
  obtain ⟨l,r⟩ := ends h
  constructor
  · apply (div_le_iff₀ (pos p)).mp
    exact le_trans (endpoint_sound p _ false) (sigmoid_strictMono.monotone l)
  · apply (le_div_iff₀ (pos p)).mp
    exact le_trans (sigmoid_strictMono.monotone r) (endpoint_sound p _ true)

end GeneralizedIntervalArithmetic.XorGrid
