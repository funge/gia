import SigmoidIteration
import Mathlib.Analysis.Calculus.MeanValue

namespace GeneralizedIntervalArithmetic.XorDescentBounds
open LogisticModelInference (sigmoid sigmoid_range sigmoid_strictMono)
open SigmoidBackprop (slope sigmoid_deriv)
open Real (exp exp_pos)

private theorem secant_aux {x y : ℝ} (h : x < y) :
    ∃ c, x ≤ c ∧ c ≤ y ∧ sigmoid y - sigmoid x = slope (sigmoid c) * (y-x) := by
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope sigmoid (fun z => slope (sigmoid z)) h
    (continuous_iff_continuousAt.mpr fun z => (sigmoid_deriv z).continuousAt).continuousOn
    (fun z _ => sigmoid_deriv z)
  exact ⟨c,hc.1.le,hc.2.le,((eq_div_iff (sub_pos.mpr h).ne').mp eq).symm⟩

private theorem secant (x y : ℝ) :
    ∃ c, |c-x| ≤ |y-x| ∧ sigmoid y - sigmoid x = slope (sigmoid c) * (y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,l,u,e⟩ := secant_aux h
    exact ⟨c,by rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_pos (sub_pos.mpr h)]; linarith,e⟩
  · subst y; exact ⟨x,by simp,by simp⟩
  · obtain ⟨c,l,u,e⟩ := secant_aux h
    exact ⟨c,by rw [abs_of_nonpos (sub_nonpos.mpr u),abs_of_neg (sub_neg.mpr h)]; linarith,
      by linarith⟩

theorem quarter (x : ℝ) : |slope (sigmoid x)| ≤ 1/4 := by
  obtain ⟨l,u⟩ := sigmoid_range x
  unfold SigmoidBackprop.slope
  rw [abs_of_nonneg (mul_nonneg l.le (by linarith))]
  nlinarith [sq_nonneg (sigmoid x - 1/2)]

theorem lipschitz (x y : ℝ) : |sigmoid y - sigmoid x| ≤ 1/4 * |y-x| := by
  obtain ⟨c,_,e⟩ := secant x y
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_right (quarter c) (abs_nonneg _)

theorem remainder (x y : ℝ) :
    |sigmoid y - sigmoid x - slope (sigmoid x)*(y-x)| ≤ (y-x)^2/4 := by
  obtain ⟨c,h,e⟩ := secant x y
  have h₁ : |1-sigmoid c-sigmoid x| ≤ 1 := by
    obtain ⟨a,b⟩ := sigmoid_range c
    obtain ⟨d,f⟩ := sigmoid_range x
    rw [abs_le]; constructor <;> linarith
  rw [e,← sub_mul,show slope (sigmoid c) - slope (sigmoid x) =
    (sigmoid c - sigmoid x)*(1-sigmoid c-sigmoid x) by unfold SigmoidBackprop.slope; ring,abs_mul,abs_mul]
  calc
    _ ≤ (1/4 * |y-x| * 1) * |y-x| := by
      gcongr
      exact (lipschitz x c).trans (by gcongr)
    _ = _ := by rw [div_mul_eq_mul_div]; nlinarith [sq_abs (y-x)]

private theorem complement (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by
  unfold sigmoid
  rw [Real.exp_neg]
  have := exp_pos z
  field_simp
  ring

-- The tangent to r ↦ r/(1+r) at r = exp z dominates the new probability.
private theorem tangent (z t : ℝ) :
    sigmoid (z+t) ≤ sigmoid z * (sigmoid z + (1-sigmoid z)*exp t) := by
  unfold sigmoid
  rw [Real.exp_add]
  have := exp_pos z
  have := exp_pos t
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (exp z * (exp t - 1)),mul_nonneg (exp_pos z).le
    (sq_nonneg (exp t - 1))]

private theorem square_bound {z t : ℝ} (ht : |t| ≤ 1/2) :
    (sigmoid (z+t))^2 ≤ (sigmoid z)^2 + 2*(sigmoid z * slope (sigmoid z))*t +
      4*(sigmoid z)^2*t^2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := t+t) (by linarith [abs_add_le t t])
  rw [Real.exp_add] at h
  obtain ⟨hp,hu⟩ := sigmoid_range z
  have he : (sigmoid z + (1-sigmoid z)*exp t)^2 ≤ 1 + 2*(1-sigmoid z)*t + 4*t^2 := by
    linarith only [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hu.le)) (sq_nonneg (1-exp t)),
      mul_le_mul_of_nonneg_left (abs_le.mp h).2 (sub_nonneg.mpr hu.le),
      mul_nonneg hp.le (sq_nonneg t)]
  refine (pow_le_pow_left₀ (sigmoid_range _).1.le (tangent z t) 2).trans ?_
  rw [mul_pow]
  unfold SigmoidBackprop.slope
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (sigmoid z))]

private theorem margin {z : ℝ} (h : (sigmoid z)^2 ≤ 1/2500) :
    5/2*(sigmoid z)^2 ≤ -(sigmoid z * slope (sigmoid z))*z := by
  have hs : sigmoid z ≤ 1/50 := by nlinarith
  have hz : z ≤ -3 := by
    apply sigmoid_strictMono.le_iff_le.mp
    refine hs.trans ?_
    rw [complement,sigmoid]
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))).2
    have h3 : exp 3 ≤ 3^3 := by
      convert pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith) 3 using 1
      rw [← Real.exp_nat_mul]; norm_num
    have := exp_pos 3
    field_simp
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hm : 5/2 ≤ (1-sigmoid z)*(-z) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ -z by linarith)
      (show 0 ≤ 1-sigmoid z by linarith)]
  unfold SigmoidBackprop.slope
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (sigmoid z))]

noncomputable def err (z y : ℝ) := (sigmoid z - y)^2
noncomputable def delta (z y : ℝ) := (sigmoid z - y) * slope (sigmoid z)

theorem output {z y : ℝ} (hy : y = 0 ∨ y = 1) :
    0 < err z y ∧ |delta z y| ≤ err z y ∧
    (err z y ≤ 1/2500 → 5/2 * err z y ≤ -delta z y * z) ∧
    ∀ t : ℝ, |t| ≤ 1/2 → err (z+t) y ≤ err z y + 2*delta z y*t + 4*err z y*t^2 := by
  have aux (x : ℝ) : |sigmoid x * slope (sigmoid x)| ≤ (sigmoid x)^2 := by
    obtain ⟨l,u⟩ := sigmoid_range x
    unfold SigmoidBackprop.slope
    rw [abs_of_nonneg (by exact mul_nonneg l.le (mul_nonneg l.le (by linarith)))]
    linarith only [pow_nonneg l.le 3]
  rcases hy with rfl|rfl
  · simp only [err,delta,sub_zero]
    exact ⟨pow_pos (sigmoid_range _).1 _,aux z,margin,fun _ ht => square_bound ht⟩
  · have e (x : ℝ) : err x 1 = (sigmoid (-x))^2 := by rw [err,complement]; ring
    have d : delta z 1 = -(sigmoid (-z) * slope (sigmoid (-z))) := by
      rw [delta,complement]; unfold SigmoidBackprop.slope; ring
    rw [e,d,abs_neg]
    refine ⟨pow_pos (sigmoid_range _).1 _,aux _,fun h => ?_,fun t ht => ?_⟩
    · linarith only [margin h]
    · rw [e,neg_add]
      linarith only [square_bound (z := -z) (t := -t) (by rwa [abs_neg])]

theorem three (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

-- D and H are the changes in the direct affine term and hidden input.
-- V is the readout increment, E the squared length of the whole step.
theorem geometry_third {D H V E v S : ℝ} (hD : D^2 ≤ 3*E) (hH : H^2 ≤ 3*E)
    (hV : V^2 ≤ E) (hs : 100 + v^2 ≤ S) (x : ℝ) :
    let a := sigmoid x
    let b := sigmoid (x+H)
    let l := D + V*a + v*(slope a*H)
    let t := D + V*b + v*(b-a)
    l^2 ≤ S*E ∧ t^2 ≤ S*E/3 ∧ |t-l| ≤ S*E/3/4 := by
  have he := (sq_nonneg _).trans hV
  have h (a u : ℝ) (ha : 0 < a ∧ a < 1) (hu : |u| ≤ 1/4*|H|) :
      (D + V*a + v*u)^2 ≤ S*E/3 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,sq_abs] at h₁
    have h₂ : u^2 ≤ 3/16 * E := by linarith
    have h₃ : (V*a)^2 ≤ E := by
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [ha.1,ha.2])).trans hV
    have weighted (a b c : ℝ) : (a+b+c)^2 ≤ 6*(a^2+b^2)+3/2*c^2 := by
      linarith only [sq_nonneg (a-b),sq_nonneg (2*a+2*b-c)]
    refine (weighted _ _ _).trans ?_
    rw [mul_pow v]
    linarith only [hD,h₃,he,mul_le_mul_of_nonneg_left h₂ (sq_nonneg v),
      mul_nonneg (sq_nonneg v) he,mul_le_mul_of_nonneg_right hs he]
  have hb := lipschitz x (x+H)
  have hr := remainder x (x+H)
  rw [add_sub_cancel_left] at hb hr
  have se := mul_nonneg ((by positivity : (0:ℝ) ≤ 100 + v^2).trans hs) he
  refine ⟨(h _ _ (sigmoid_range _) ?_).trans (by linarith only [se]),h _ _ (sigmoid_range _) hb,?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (quarter _) (abs_nonneg _)
  · dsimp
    rw [show D + V*sigmoid (x+H) + v*(sigmoid (x+H)-sigmoid x) -
        (D + V*sigmoid x + v*(slope (sigmoid x)*H)) =
        V*(sigmoid (x+H)-sigmoid x) + v*(sigmoid (x+H)-sigmoid x-slope (sigmoid x)*H)
        by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have av : |V| *(1/4*|H|) ≤ E := by
      linarith only [sq_nonneg (|V| - |H|),sq_abs V,sq_abs H,hV,hH,he]
    have vs : 1 + |v| ≤ S/12 := by
      linarith only [sq_nonneg (|v| - 6),sq_abs v,hs]
    linarith only [av,mul_le_mul_of_nonneg_left hb (abs_nonneg V),
      mul_le_mul_of_nonneg_left (show |sigmoid (x+H)-sigmoid x-slope (sigmoid x)*H| ≤ E
        by linarith only [hr,hH,he]) (abs_nonneg v),mul_le_mul_of_nonneg_right vs he]

theorem geometry {D H V E v S : ℝ} (hD : D^2 ≤ 3*E) (hH : H^2 ≤ 3*E)
    (hV : V^2 ≤ E) (hs : 100 + v^2 ≤ S) (x : ℝ) :
    let a := sigmoid x
    let b := sigmoid (x+H)
    let l := D + V*a + v*(slope a*H)
    let t := D + V*b + v*(b-a)
    l^2 ≤ S*E ∧ t^2 ≤ S*E ∧ |t-l| ≤ S*E/4 := by
  obtain ⟨hl,ht,hr⟩ := geometry_third hD hH hV hs x
  have he := (sq_nonneg _).trans hV
  have se := mul_nonneg ((by positivity : (0:ℝ) ≤ 100 + v^2).trans hs) he
  exact ⟨hl,ht.trans (by linarith only [se]),hr.trans (by linarith only [se])⟩

theorem row {z y t l B : ℝ} (hy : y = 0 ∨ y = 1) (ht : t^2 ≤ B)
    (hr : |t-l| ≤ B/4) (hb : B ≤ 1/4) :
    err (z+t) y ≤ err z y + 2*(delta z y*l) + 9/2*err z y*B := by
  obtain ⟨hp,hd,_,h⟩ := output (z := z) hy
  have h₁ := h t (abs_le_of_sq_le_sq (by linarith) (by norm_num))
  have h₂ := mul_le_mul hd hr (abs_nonneg _) hp.le
  rw [← abs_mul] at h₂
  linarith only [h₁,(le_abs_self _).trans h₂,mul_le_mul_of_nonneg_left ht hp.le]

end GeneralizedIntervalArithmetic.XorDescentBounds
