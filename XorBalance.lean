import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

namespace GeneralizedIntervalArithmetic.XorBalance
open Real (exp log exp_pos)
noncomputable section

-- A limit point records the three signed logit offsets and two
-- nonnegative readout corrections v(1-a), vf.
abbrev Profile := Fin 5 → ℝ

def weight (x : ℝ) := 200 / exp x ^ 2
def center (c : ℝ) := log (200/c)/2

theorem weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

theorem at_center {c : ℝ} (hc : 0 < c) : weight (center c) = c := by
  unfold weight center
  rw [sq,← Real.exp_add,show log (200/c)/2+log (200/c)/2 = log (200/c) by ring,
    Real.exp_log (by positivity)]
  field_simp

private theorem supporting (x : ℝ) {c : ℝ} (hc : 0 < c) :
    c + 2*c*center c ≤ weight x + 2*c*x ∧
    (weight x + 2*c*x ≤ c + 2*c*center c → weight x = c) := by
  have eq : weight x = c * exp (2*(center c-x)) := by
    conv => rhs; lhs; rw [← at_center hc]
    rw [show 2*(center c-x) = (center c+center c)-(x+x) by ring,Real.exp_sub,
      Real.exp_add,Real.exp_add,weight,weight]
    have := exp_pos (center c)
    have := exp_pos x
    field_simp
    ring
  constructor
  · linarith only [eq,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(center c-x))) hc.le]
  · intro h
    by_cases e : 2*(center c-x) = 0
    · rw [eq,e,Real.exp_zero,mul_one]
    · linarith only [eq,h,mul_lt_mul_of_pos_left (Real.add_one_lt_exp e) hc]

def value (r : Profile) :=
  weight (r 0) + 2*weight (r 1) + weight (r 2) +
    (4*r 0+18*r 1+11*r 2+4*r 3+18*r 4)

def minimum : ℝ := 33/2 + (4*center 2 + 18*center (9/2) + 11*center (11/2))

def Balanced (r : Profile) :=
  weight (r 0) = 2 ∧ weight (r 1) = 9/2 ∧ weight (r 2) = 11/2 ∧
    r 3 = 0 ∧ r 4 = 0

/-- Each exponential term is supported by its tangent at the proposed
balance. Equality forces the three coefficients and both corrections. -/
theorem minimize {r : Profile} (hu : 0 ≤ r 3) (hv : 0 ≤ r 4)
    (h : value r ≤ minimum) : Balanced r := by
  obtain ⟨a,a'⟩ := supporting (r 0) (by norm_num : (0:ℝ) < 2)
  obtain ⟨b,b'⟩ := supporting (r 1) (by norm_num : (0:ℝ) < 9/2)
  obtain ⟨c,c'⟩ := supporting (r 2) (by norm_num : (0:ℝ) < 11/2)
  unfold value minimum at h
  exact ⟨a' (by linarith),b' (by linarith),c' (by linarith),by linarith,by linarith⟩

theorem eq_center {x c : ℝ} (e : weight x = c) : x = center c := by
  rw [← e,center,weight,div_div_eq_mul_div,show 200 * exp x ^ 2 / 200 = exp x ^ 2 by ring,
    sq,← Real.exp_add,Real.log_exp]
  ring

theorem Balanced.value_eq {r : Profile} (h : Balanced r) : value r = minimum := by
  obtain ⟨a,b,c,u,v⟩ := h
  rw [value,minimum,a,b,c,eq_center a,eq_center b,eq_center c,u,v]
  ring

-- Squared update norm, with both copies of the direct and hidden weights.
def normSq (v c d b w : ℝ) := v^2+c^2+2*d^2+b^2+2*w^2

def drift (r : Profile) :=
  let a := weight (r 0)
  let b := weight (r 1)
  let c := weight (r 2)
  let dc := -a+2*b-c
  let dd := c-b
  a+2*b+c - 2*normSq a dc dd (r 3*a-2*r 4*b) (r 4*b) +
    (4*a+3*dc+4*dd-33/2)

private theorem identity_drift (r : Profile) :
    drift r = -2 * normSq (weight (r 0)-2)
      (-weight (r 0)+2*weight (r 1)-weight (r 2)-3/2)
      (weight (r 2)-weight (r 1)-1) (r 3*weight (r 0)-2*r 4*weight (r 1))
      (r 4*weight (r 1)) := by
  unfold drift normSq
  ring

theorem nonpositive (r : Profile) : drift r ≤ 0 := by
  rw [identity_drift,normSq]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem stationary {r : Profile} (h : 0 ≤ drift r) : Balanced r := by
  have zero (a b c d e : ℝ) (hh : 0 ≤ -2 * normSq a b c d e) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
    unfold normSq at hh
    repeat' first | constructor | apply sq_eq_zero_iff.mp; nlinarith
  rw [identity_drift] at h
  obtain ⟨a,b,c,d,e⟩ := zero _ _ _ _ _ h
  have v := (mul_eq_zero.mp e).resolve_right (weight_pos _).ne'
  have u := (mul_eq_zero.mp (show r 3*weight (r 0) = 0 by linarith only [d,e])).resolve_right
    (weight_pos _).ne'
  exact ⟨by linarith,by linarith,by linarith,u,v⟩

end
end GeneralizedIntervalArithmetic.XorBalance
