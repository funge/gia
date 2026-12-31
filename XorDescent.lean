import XorDescentBounds

namespace GeneralizedIntervalArithmetic.XorDescent
open SigmoidBackprop
open SigmoidXorBatch (X Y)
open SigmoidXorStep (L)
open XorDescentBounds
open IntervalDotProduct (dot)

noncomputable section

abbrev Point := Params ℝ 2 1

-- Control the four output coefficients, including both skip connections.
def sizeSq (p : Point) := 100 + p.1 0 ^ 2 + p.1 1 ^ 2 + p.2.2.2.1 0 ^ 2 + p.2.2.2.2 ^ 2

def Safe (p : Point) := L p ≤ 1/5000 ∧ L p * sizeSq p ≤ 1/5

private def move (p : Point) := (-(1/2) : ℝ) • SigmoidBatch.grad .sum X Y p
private def energy (d : Point) := pairing d d
private def top (p : Point) : Point := (p.1,0,0,p.2.2.2)
private def z (p : Point) (i : Fin 4) := logit p (X i)
private def aff (d : Point) (i : Fin 4) := dot d.1 (X i) + d.2.2.2.2
private def pre (d : Point) (i : Fin 4) := ReluBackprop.preactivation d.2 (X i) 0
private def lin (p d : Point) (i : Fin 4) :=
  aff d i + d.2.2.2.1 0 * hidden p (X i) 0 +
    p.2.2.2.1 0 * (SigmoidBackprop.slope (hidden p (X i) 0) * pre d i)

private theorem label (i : Fin 4) : Y i = 0 ∨ Y i = 1 := by
  fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]

private theorem total (p : Point) : ∑ i, err (z p i) (Y i) = 2*L p := by
  simp [L,SigmoidBatch.objective,SigmoidBatch.factor,loss,predict,err,z,← Finset.mul_sum]

theorem error_le (p : Point) (i : Fin 4) : (predict p (X i) - Y i)^2 ≤ 2*L p :=
  (Finset.single_le_sum (f := fun j => err (z p j) (Y j))
    (fun j _ => (output (z := z p j) (label j)).1.le) (Finset.mem_univ i)).trans (total p).le

theorem positive (p : Point) : 0 < L p := by
  have h : 0 < 2*L p := lt_of_lt_of_le (output (z := z p 0) (label 0)).1 (error_le p 0)
  linarith

private theorem expand (d : Point) :
    energy d = d.1 0^2 + d.1 1^2 + d.2.1 0 0^2 + d.2.1 0 1^2 +
      d.2.2.1 0^2 + d.2.2.2.1 0^2 + d.2.2.2.2^2 := by
  simp [energy,pairing,ReluBackprop.pairing,dot,Fin.sum_univ_two]
  ring

private theorem projection (p d : Point) :
    pairing d (top p) = p.1 0*d.1 0 + p.1 1*d.1 1 +
      p.2.2.2.1 0*d.2.2.2.1 0 + p.2.2.2.2*d.2.2.2.2 := by
  simp [top,pairing,ReluBackprop.pairing,dot,Fin.sum_univ_two]
  ring

private theorem growth (p d : Point) :
    sizeSq (p+d) ≤ sizeSq p + 2*pairing d (top p) + energy d := by
  rw [projection,expand]
  simp only [sizeSq,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  linarith only [sq_nonneg (d.2.1 0 0),sq_nonneg (d.2.1 0 1),sq_nonneg (d.2.2.1 0)]

private theorem cauchy (p d : Point) : pairing d (top p) ^ 2 ≤ sizeSq p * energy d := by
  have h : energy (top d) ≤ energy d := by
    rw [expand,expand]
    simp only [top,Pi.zero_apply]
    linarith only [sq_nonneg (d.2.1 0 0),sq_nonneg (d.2.1 0 1),sq_nonneg (d.2.2.1 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold sizeSq; positivity))
  rw [projection,expand]
  simp only [top,Pi.zero_apply,sizeSq]
  generalize p.1 0 = a, p.1 1 = b, p.2.2.2.1 0 = c, p.2.2.2.2 = f,
    d.1 0 = u, d.1 1 = v, d.2.2.2.1 0 = w, d.2.2.2.2 = x
  linarith only [sq_nonneg u,sq_nonneg v,sq_nonneg w,sq_nonneg x,
    sq_nonneg (a*v-b*u),sq_nonneg (a*w-c*u),sq_nonneg (a*x-f*u),
    sq_nonneg (b*w-c*v),sq_nonneg (b*x-f*v),sq_nonneg (c*x-f*w)]

-- Pair the very same update with any direction, then specialize twice.
private theorem work (p d : Point) :
    ∑ i, delta (z p i) (Y i) * lin p d i = -2 * pairing (move p) d := by
  have swap (a b : Point) : pairing a b = pairing b a := by
    simp [pairing,dot,ReluBackprop.pairing,mul_comm]
  rw [swap,move,SigmoidBatch.grad,map_smul,map_smul,map_sum]
  simp only [SigmoidBatch.factor,Rat.cast_one,smul_eq_mul,one_mul,← mul_assoc]
  norm_num
  apply Finset.sum_congr rfl
  intro i _
  simp [pairing,ReluBackprop.pairing,dot,Fin.sum_univ_two,gradient,lin,aff,pre,
    ReluBackprop.preactivation,LinearModelInference.predict,delta,z,predict]
  ring

private theorem readout (p : Point) (i : Fin 4) : lin p (top p) i = z p i := by
  simp [lin,top,z,logit,aff,pre,ReluBackprop.preactivation,LinearModelInference.predict,dot]
  ring

private theorem controls (p d : Point) (i : Fin 4) :
    (lin p d i)^2 ≤ sizeSq p * energy d ∧
    (z (p+d) i - z p i)^2 ≤ sizeSq p * energy d / 3 ∧
    |z (p+d) i - z p i - lin p d i| ≤ sizeSq p * energy d / 3 / 4 := by
  have hD : (aff d i)^2 ≤ 3*energy d := by
    rw [expand]
    unfold aff dot
    rw [Fin.sum_univ_two]
    refine (three _ _ _).trans ?_
    fin_cases i <;> simp [X,SigmoidXorBatch.bits] <;> nlinarith
  have hH : (pre d i)^2 ≤ 3*energy d := by
    rw [expand]
    unfold pre ReluBackprop.preactivation LinearModelInference.predict dot
    rw [Fin.sum_univ_two]
    refine (three _ _ _).trans ?_
    fin_cases i <;> simp [X,SigmoidXorBatch.bits] <;> nlinarith
  have hv : (d.2.2.2.1 0)^2 ≤ energy d := by rw [expand]; nlinarith
  have hs : 100 + (p.2.2.2.1 0)^2 ≤ sizeSq p := by unfold sizeSq; nlinarith
  have ha : hidden (p+d) (X i) 0 = LogisticModelInference.sigmoid (pre p i + pre d i) := by
    unfold SigmoidBackprop.hidden pre ReluBackprop.preactivation LinearModelInference.predict
    congr 1
    simp [dot,add_mul,Finset.sum_add_distrib]
    ring
  have hz : z (p+d) i - z p i =
      aff d i + d.2.2.2.1 0 * hidden (p+d) (X i) 0 +
      p.2.2.2.1 0 * (hidden (p+d) (X i) 0 - hidden p (X i) 0) := by
    simp [z,logit,aff,dot,add_mul,Finset.sum_add_distrib]
    ring
  rw [hz,ha]
  exact geometry_third hD hH hv hs (pre p i)

-- A priori bound on the step, before using the local output estimate.
private theorem small (p : Point) (hp : Safe p) :
    sizeSq p * energy (move p) ≤ 1/4 := by
  let b := Real.sqrt (sizeSq p * energy (move p))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have bs : b^2 = sizeSq p * energy (move p) :=
    Real.sq_sqrt (by rw [expand]; unfold sizeSq; positivity)
  have h : ∑ i, -(delta (z p i) (Y i) * lin p (move p) i) ≤
      ∑ i, err (z p i) (Y i) * b := by
    apply Finset.sum_le_sum
    intro i _
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (output (label i)).2.1
      (abs_le_of_sq_le_sq ((controls p (move p) i).1.trans_eq bs.symm) hb)
      (abs_nonneg _) (output (label i)).1.le
  rw [Finset.sum_neg_distrib,work,← Finset.sum_mul,total] at h
  change -(-2 * energy (move p)) ≤ 2*L p*b at h
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ sizeSq p by unfold sizeSq; positivity)
  have h₂ := mul_le_mul_of_nonneg_right hp.2 hb
  nlinarith only [bs,h₁,h₂,sq_nonneg (b-1/5)]

private theorem decrease (p : Point) (hp : Safe p) :
    L (p + move p) ≤ L p - (2 - 3/2 * L p * sizeSq p) * energy (move p) := by
  let d := move p
  have h : ∑ i, err (z (p+d) i) (Y i) ≤
      ∑ i, (err (z p i) (Y i) + 2*(delta (z p i) (Y i)*lin p d i) +
        9/2 * err (z p i) (Y i) * (sizeSq p * energy d / 3)) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,ht,hr⟩ := controls p d i
    simpa only [add_sub_cancel] using row (z := z p i) (label i) ht hr
      (by linarith only [small p hp] : sizeSq p * energy (move p) / 3 ≤ 1/4)
  rw [total,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum,total,work] at h
  change 2*L (p+d) ≤ 2*L p + 2*(-2*energy d) + 9/2*(2*L p)*(sizeSq p*energy d/3) at h
  change L (p+d) ≤ L p - (2 - 3/2 * L p * sizeSq p) * energy d
  linarith only [h]

/-- Retain the squared length of the actual step for asymptotic estimates. -/
theorem decrease_sq (p : Point) (hp : Safe p) :
    let q := SigmoidStep.step (1/2) .sum X Y p
    let d := q - p
    L q ≤ L p - (2 - 3/2 * L p * sizeSq p) *
      (d.1 0^2 + d.1 1^2 + d.2.1 0 0^2 + d.2.1 0 1^2 +
        d.2.2.1 0^2 + d.2.2.2.1 0^2 + d.2.2.2.2^2) := by
  have eq : SigmoidStep.step (1/2) .sum X Y p = p + move p := by
    rw [SigmoidStep.step,move,neg_smul,sub_eq_add_neg]
  simp only [eq,add_sub_cancel_left,← expand]
  exact decrease p hp

/-- Quantitative one-step estimates for a supplied lower bound on the
error-weighted logit margins. E is the squared length of the update,
T its inner product with the current readout coefficients. -/
theorem progress (p : Point) (hp : Safe p) (c : ℝ)
    (hc : ∀ i, c * (predict p (X i) - Y i)^2 ≤
      -delta (logit p (X i)) (Y i) * logit p (X i)) :
    let q := SigmoidStep.step (1/2) .sum X Y p
    ∃ E T : ℝ, 0 ≤ E ∧ c * L p ≤ T ∧ T^2 ≤ sizeSq p * E ∧
      L q ≤ L p - (2 - 3/2 * L p * sizeSq p) * E ∧
      sizeSq q ≤ sizeSq p + 2*T + E := by
  have h : ∑ i, c * err (z p i) (Y i) ≤
      ∑ i, -(delta (z p i) (Y i) * lin p (top p) i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [readout,← neg_mul]
    exact hc i
  rw [← Finset.mul_sum,total,Finset.sum_neg_distrib,work] at h
  have eq : SigmoidStep.step (1/2) .sum X Y p = p + move p := by
    rw [SigmoidStep.step,move,neg_smul,sub_eq_add_neg]
  rw [eq]
  exact ⟨energy (move p),pairing (move p) (top p),by rw [expand]; positivity,
    by linarith only [h],cauchy _ _,decrease p hp,growth _ _⟩

private theorem maintain {l s t e l' s' : ℝ}
    (hl : 0 < l) (hs : 100 ≤ s) (hp : l*s ≤ 1/5) (hlow : l ≤ 1/5000)
    (ht : 5/2*l ≤ t) (he : 0 ≤ e) (hc : t^2 ≤ s*e)
    (hl' : 0 < l') (hd : l' ≤ l-e) (hg : s' ≤ s + 2*t + e) :
    (l' ≤ 1/5000 ∧ l'*s' ≤ 1/5) ∧ l' + l^3 ≤ l := by
  have ht₀ : 0 ≤ t := by linarith
  have h₁ : 2*l*t ≤ 4/5*(s*e) := by
    linarith only [hc,mul_le_mul_of_nonneg_right ht ht₀]
  have h₂ : l*e ≤ 1/5*(s*e) := by
    linarith only [mul_le_mul_of_nonneg_right (show l ≤ s/5 by linarith) he]
  have h₃ : l^2 ≤ s*e := (pow_le_pow_left₀ hl.le (show l ≤ t by linarith) 2).trans hc
  refine ⟨⟨by linarith,?_⟩,?_⟩
  · refine (mul_le_mul_of_nonneg_left hg hl'.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hd (by linarith)).trans ?_
    linarith only [hp,h₁,h₂,mul_nonneg he ht₀,sq_nonneg e]
  · linarith only [mul_le_mul_of_nonneg_left h₃ hl.le,mul_le_mul_of_nonneg_right hp he,hd,he]

/-- Once the loss and weighted loss are small, the exact half-rate
full-batch update preserves both conditions and removes at least L³. -/
theorem step (p : Point) (hp : Safe p) :
    let q := SigmoidStep.step (1/2) .sum X Y p
    Safe q ∧ L q + (L p)^3 ≤ L p := by
  obtain ⟨E,T,he,ht,hc,hd,hg⟩ := progress p hp (5/2) fun i =>
    (output (z := z p i) (label i)).2.2.1 ((error_le p i).trans (by linarith only [hp.1]))
  exact maintain (positive p) (by unfold sizeSq; nlinarith) hp.2 hp.1 ht he hc
    (positive _) (hd.trans (by linarith only [he,mul_le_mul_of_nonneg_right hp.2 he])) hg

end
end GeneralizedIntervalArithmetic.XorDescent
