import XorPeakBarrier

namespace GeneralizedIntervalArithmetic.XorTail
open XorOrbit Real
noncomputable section

-- Keep a *single* remainder parameter in the two uses of each
-- exponential, including when the logit does not change.
def theta (t : ℝ) := if t = 0 then 1/2 else (exp t - 1 - t) / t^2

theorem expansion (t : ℝ) : exp t = 1 + t*(1+t*theta t) := by
  unfold theta
  split
  · subst t; norm_num
  · rename_i h
    field_simp
    ring

theorem theta_mem {t : ℝ} (h : |t| ≤ 1/100) : theta t ∈ Set.Icc (49/100) (51/100) := by
  by_cases e : t = 0
  · subst t; norm_num [theta]
  have k := Real.exp_bound (show |t| ≤ 1 by linarith) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at k
  rw [pow_succ |t| 2,sq_abs] at k
  have u := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [theta,if_neg e,Set.mem_Icc,le_div_iff₀ (sq_pos_of_ne_zero e),
    div_le_iff₀ (sq_pos_of_ne_zero e)]
  constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2,sq_nonneg t]

def rem (u d h t : ℝ) :=
  let f := 1+h*d*t
  (1-u)*d*(t-(1-u)*f) / (1+h*d*(1-u)*f)

def change (u d h t : ℝ) := (1-u)+h*rem u d h t

private theorem change_inv (u d h t : ℝ) (hd : 0 < 1+h*d*(1-u)*(1+h*d*t)) :
    1-h*d*change u d h t = 1/(1+h*d*(1-u)*(1+h*d*t)) := by
  unfold change rem
  dsimp only
  field_simp
  ring

theorem err_step (z d h : ℝ) :
    err (z+h*d) = err z * (1-h*d*change (err z) d h (theta (h*d))) := by
  rw [err_formula,err_formula,Real.exp_add]
  generalize e : theta (h*d) = t
  have he := expansion (h*d)
  rw [e] at he
  have hz := exp_pos z
  have hq : 0 < 1+exp z*exp (h*d) := by positivity
  have hd : 1+h*d*(1-1/(1+exp z))*(1+h*d*t) = (1+exp z*exp (h*d))/(1+exp z) := by
    rw [he]
    field_simp
    ring
  have hd' := div_pos hq (show 0 < 1+exp z by positivity)
  rw [← hd] at hd'
  rw [change_inv _ _ _ _ hd',hd]
  field_simp

-- phi = v² n (m' - m) where m = n err²/2.  Subtract the
-- leading 1 symbolically, before any interval evaluation.
def correction (a r h m E t θ : ℝ) :=
  let d := 1/2+a*t
  let k := change (a*E) d h θ
  m*r^2*a*(-2*d*rem (a*E) d h θ - 2*d*k + (1+h)*(d*k)^2)

def phi (a r h m E t θ : ℝ) :=
  correction a r h m E t θ + m*(E - 2*(1-a*E)*t)

def row (n z : ℝ) := n*(err z)^2/2

private theorem expand_row {a r h d k m b E t : ℝ}
    (eq : h = r^2*a^2) (ed : d = 1/2+a*t) (ek : k = 1-a*E+h*b) :
    (1+h)*m*(1-h*d*k)^2 =
      m+h*a*(m*r^2*a*(-2*d*b-2*d*k+(1+h)*(d*k)^2)+m*(E-2*(1-a*E)*t)) := by
  have l : 1-2*d*k = a*(E-2*(1-a*E)*t)-2*h*d*b := by rw [ek,ed]; ring
  calc
    _ = m+h*m*((1-2*d*k)+h*(-2*d*k+(1+h)*(d*k)^2)) := by ring
    _ = _ := by rw [l,eq]; ring

theorem row_step {n z z' a r h E t : ℝ} (nh : n*h=1) (hh : h=r^2*a^2)
    (he : err z=a*E) (hz : z'=z+h*(1/2+a*t)) :
    row (n+1) z' = row n z+h*a*phi a r h (row n z) E t (theta (h*(1/2+a*t))) := by
  rw [hz,row,err_step]
  let d := 1/2+a*t
  let θ := theta (h*d)
  let k := change (a*E) d h θ
  calc
    _ = (1+h)*row n z*(1-h*d*k)^2 := by
      rw [show n+1=(1+h)*n by linarith]
      unfold row
      rw [he]
      change (1+h)*n*(a*E*(1-h*d*k))^2/2=_
      ring
    _ = _ := expand_row hh rfl (show k = 1-a*E+h*rem (a*E) d h θ from rfl)

end
end GeneralizedIntervalArithmetic.XorTail
