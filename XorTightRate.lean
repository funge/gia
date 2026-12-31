import XorPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GeneralizedIntervalArithmetic.XorTightRate
open XorOrbit
open SigmoidXorStep (L)
open SigmoidIteration (model)
open SigmoidBackprop (predict)
open SigmoidXorBatch (X Y)
open Real (exp log exp_pos)
open Filter Asymptotics
noncomputable section

def time (n : ℕ) : ℝ := n + 190000
def target (n : ℕ) := log (time n / 400) / 2

private theorem time_pos (n : ℕ) : 0 < time n := by unfold time; positivity

private theorem normalize (n : ℕ) : time n = 400*exp (target n)^2 := by
  have := time_pos n
  rw [sq,← Real.exp_add,show target n + target n = log (time n / 400)
    by unfold target; ring,Real.exp_log (by positivity)]
  ring

private theorem motion (n : ℕ) :
    1/4 ≤ time n * (target (n+1)-target n) ∧
    time n * (target (n+1)-target n) ≤ 1/2 ∧ target (n+1)-target n ≤ 1 := by
  have h : 1 ≤ time n := by unfold time; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have p := time_pos n
  have q := time_pos (n+1)
  have e : time (n+1) = time n + 1 := by unfold time; push_cast; ring
  have step (a b : ℕ) : 2*time b*(target a-target b) ≤ time a-time b := by
    have u := time_pos a
    have v := time_pos b
    have k := Real.log_le_sub_one_of_pos (div_pos u v)
    rw [Real.log_div u.ne' v.ne'] at k
    have k' := mul_le_mul_of_nonneg_right k v.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ v.ne'] at k'
    unfold target
    rw [Real.log_div u.ne' (by norm_num),Real.log_div v.ne' (by norm_num)]
    linarith only [k']
  have l := step n (n+1)
  have u := step (n+1) n
  rw [e] at l u
  have d : 0 ≤ target (n+1)-target n := by
    apply le_of_mul_le_mul_left _ q
    rw [e]; linarith only [l]
  have t := mul_le_mul_of_nonneg_right h d
  exact ⟨by linarith only [t,l],by linarith only [u],by linarith only [u,t]⟩

private theorem below {u : ℝ} {n : ℕ} (h : time n * err u ^ 2 ≤ 100) : target n ≤ u := by
  have h₁ : 1 ≤ exp (target n) := by
    apply Real.one_le_exp_iff.mpr
    unfold target
    exact div_nonneg (Real.log_nonneg (by unfold time; linarith [(Nat.cast_nonneg (α := ℝ) n)]))
      (by norm_num)
  rw [normalize,err_formula,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  apply Real.exp_le_exp.mp
  have := exp_pos u
  nlinarith [sq_nonneg (exp (target n) - (1+exp u)/2)]

private theorem upper (n : ℕ) (hn : 100000 ≤ n) :
    time n * L (orbit n).point ≤ 50 := by
  rw [exact_run,mul_comm]
  exact (le_div_iff₀ (time_pos n)).mp (XorRate.loss_bound n hn)

private theorem tracks (n : ℕ) (hn : 100000 ≤ n) : (orbit n).Target (target n) := by
  have h := upper n hn
  rw [State.batch] at h
  have h₀ (x : ℝ) := mul_nonneg (time_pos n).le (sq_nonneg x)
  have hx := h₀ (err (orbit n).x)
  have hy := h₀ (err (orbit n).y)
  have hz := h₀ (err (orbit n).z)
  refine ⟨?_,below ?_,below ?_,below ?_⟩
  · unfold target
    apply div_nonneg (Real.log_nonneg _) (by norm_num)
    unfold time
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  all_goals linarith only [h,hx,hy,hz]

theorem bounded (n : ℕ) (hn : 100000 ≤ n) :
    (orbit n).potential (target n) ≤ 49000000 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have h := XorConvergence.entry_bounds.2
    rw [← exact_run] at h
    simp only [XorDescent.sizeSq,State.point,Function.const] at h
    have a := tracks 100000 le_rfl
    obtain ⟨d,c,v,_,u⟩ := State.offsets (State.stable 100000 le_rfl) a
    have m := a.pos
    generalize orbit 100000 = p at *
    generalize target 100000 = t at *
    have h₁ : p.v ≤ 30 := by nlinarith only [h,sq_nonneg p.c,sq_nonneg (-p.d)]
    have b {x : ℝ} (l : 0 ≤ x) (k : x ≤ 30) : x^2 ≤ 30^2 := pow_le_pow_left₀ l k _
    unfold State.potential State.distSq
    linarith only [b d (by linarith),b (d.trans c) (by linarith),
      b (d.trans (c.trans v)) (by linarith),u,h₁,m]
  | succ n hn ih =>
    obtain ⟨l,u,j⟩ := motion n
    have h := State.maintain (State.small n hn) (State.stable n hn) (tracks n hn)
      (normalize n) (upper n hn) l u j le_rfl ih
    rw [add_sub_cancel] at h
    exact h

private theorem caps (n : ℕ) (hn : 100000 ≤ n) :
    (orbit n).x ≤ target n + 7000 ∧ (orbit n).y ≤ target n + 7000 ∧
    (orbit n).z ≤ target n + 7000 := by
  have s := State.stable n hn
  have h := tracks n hn
  obtain ⟨d,c,v,u,_⟩ := State.offsets s h
  have k := bounded n hn
  unfold State.potential State.distSq at k
  generalize orbit n = p at *
  generalize target n = m at *
  have r : p.v-4*m ≤ 7000 := by
    nlinarith only [k,u,sq_nonneg (p.c-3*m),sq_nonneg (p.d-2*m)]
  have a : p.a ≤ 1 := (LogisticModelInference.sigmoid_range _).2.le
  have f : 0 ≤ p.f := (LogisticModelInference.sigmoid_range _).1.le
  have gf : p.g ≤ p.f := LogisticModelInference.sigmoid_strictMono.monotone
    (by linarith only [s.wpos])
  have y := h.y
  unfold State.y at y
  unfold State.x State.y State.z
  exact ⟨by linarith only [d,c,r,mul_le_of_le_one_right s.vpos.le a],
    by linarith only [d,v,r,mul_nonneg s.vpos.le f],
    by linarith only [c,v,r,y,mul_le_mul_of_nonneg_left gf s.vpos.le]⟩

-- Write the constant as a quotient so that the common time shift
-- and positivity are explicit even at this very conservative scale.
def coefficient := 50 / exp 7000 ^ 2

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

private theorem floor_error {n : ℕ} {u : ℝ} (h : u ≤ target n + 7000) :
    2*coefficient ≤ time n * err u ^ 2 := by
  have hp := exp_pos u
  have h₁ : 1 ≤ exp (target n + 7000) := by
    rw [Real.one_le_exp_iff]
    have hm : 0 ≤ target n := by
      unfold target
      apply div_nonneg (Real.log_nonneg _) (by norm_num)
      unfold time; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    linarith
  have h₂ : 1 + exp u ≤ 2*(exp (target n) * exp 7000) := by
    rw [← Real.exp_add]
    linarith only [Real.exp_le_exp.mpr h,h₁]
  rw [coefficient,normalize,err_formula,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) h₂ 2]

/-- Every row has squared error of order at least the reciprocal
of the number of steps. The row need not maximize the current error. -/
theorem row_lower (n : ℕ) (hn : 100000 ≤ n) (i : Fin 4) :
    2*coefficient ≤ ((n:ℝ)+190000) * (predict (model n) (X i)-Y i)^2 := by
  obtain ⟨a,b,c⟩ := caps n hn
  rw [← exact_run,(State.row _ i).2]
  change 2*coefficient ≤ time n * _
  fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  · exact floor_error a
  · simpa using floor_error b
  · simpa using floor_error b
  · exact floor_error c

theorem loss_lower (n : ℕ) (hn : 100000 ≤ n) :
    4*coefficient / ((n:ℝ)+190000) ≤ L (model n) := by
  obtain ⟨a,b,c⟩ := caps n hn
  rw [← exact_run,State.batch,div_le_iff₀ (by positivity)]
  linarith only [show 2*coefficient ≤ ((n:ℝ)+190000)*err (orbit n).x^2 from floor_error a,
    show 2*coefficient ≤ ((n:ℝ)+190000)*err (orbit n).y^2 from floor_error b,
    show 2*coefficient ≤ ((n:ℝ)+190000)*err (orbit n).z^2 from floor_error c]

private theorem tight {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hl : ∀ n : ℕ, 100000 ≤ n → a ≤ ((n:ℝ)+190000)*f n)
    (hu : ∀ n : ℕ, 100000 ≤ n → f n ≤ b/((n:ℝ)+190000)) :
    f =Θ[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  have bounds : ∀ᶠ n : ℕ in atTop,
      ‖f n‖ ≤ b * ‖1/(n:ℝ)‖ ∧ ‖1/(n:ℝ)‖ ≤ (2/a)*‖f n‖ := by
    filter_upwards [eventually_ge_atTop 190000] with n hn
    have h : 100000 ≤ n := by omega
    have h₀ : (190000:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : 0 < (n:ℝ) := by linarith
    have hp : 0 ≤ f n := by
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+190000 by positivity)
      linarith only [hl n h,ha]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    constructor
    · rw [← mul_div_assoc,mul_one,le_div_iff₀ hn']
      linarith only [(le_div_iff₀ (by positivity)).mp (hu n h),hp]
    · rw [div_mul_eq_mul_div,div_le_div_iff₀ hn' ha]
      linarith only [hl n h,mul_le_mul_of_nonneg_right h₀ hp]
  exact ⟨IsBigO.of_bound b (bounds.mono fun _ h => h.1),
    IsBigO.of_bound (2/a) (bounds.mono fun _ h => h.2)⟩

/-- The unshifted reciprocal rate is asymptotically tight. -/
theorem loss_theta : (fun n => L (model n)) =Θ[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  apply tight (a := 4*coefficient) (b := 50) (mul_pos (by norm_num) coefficient_pos)
    _ XorRate.loss_bound
  intro n hn
  rw [mul_comm ((n:ℝ)+190000)]
  exact (div_le_iff₀ (by positivity)).mp (loss_lower n hn)

theorem row_theta (i : Fin 4) :
    (fun n => (predict (model n) (X i)-Y i)^2) =Θ[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  apply tight (a := 2*coefficient) (b := 100) (mul_pos (by norm_num) coefficient_pos)
    (fun n hn => row_lower n hn i)
  intro n hn
  refine (XorDescent.error_le _ _).trans ?_
  rw [show (100:ℝ)/((n:ℝ)+190000) = 2*(50/((n:ℝ)+190000)) by ring]
  exact mul_le_mul_of_nonneg_left (XorRate.loss_bound n hn) (by norm_num)

theorem prediction_theta (i : Fin 4) :
    (fun n => |predict (model n) (X i)-Y i|) =Θ[atTop]
      (fun n : ℕ => 1 / Real.sqrt (n:ℝ)) := by
  have h := (row_theta i).sqrt (Eventually.of_forall fun n => sq_nonneg _)
    (Eventually.of_forall fun n => by change (0:ℝ) ≤ 1/(n:ℝ); positivity)
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one] using h

end
end GeneralizedIntervalArithmetic.XorTightRate
