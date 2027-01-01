import XorTailSeries

namespace GeneralizedIntervalArithmetic.XorTail
open Series XorOrbit
noncomputable section

private theorem factor {u d h : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hd : |d| ≤ 2) (hh : |h| ≤ 1/1000) :
    |rem u d h (theta (h*d))| ≤ 10 ∧ |change u d h (theta (h*d))| ≤ 2 := by
  have m : |h*d| ≤ 1/100 := by
    rw [abs_mul]
    linarith [mul_le_mul hh hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/1000)]
  have ⟨a,b⟩ := theta_mem m
  let t := theta (h*d)
  have ht : |t| ≤ 1 := by unfold t; rw [abs_le]; constructor <;> linarith
  have he : |1-u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]
  have hf : |1+h*d*t| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    linarith [mul_le_mul m ht (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)]
  have hg : |(1-u)*(1+h*d*t)| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg (1-u)]
  have hp : 9/10 ≤ 1+h*d*(1-u)*(1+h*d*t) := by
    have e : |h*d*((1-u)*(1+h*d*t))| ≤ 1/10 := by
      rw [abs_mul]
      linarith [mul_le_mul m hg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)]
    linarith [(abs_le.mp e).1]
  have hr : |rem u d h t| ≤ 10 := by
    rw [rem,abs_div,abs_of_pos (show 0 < 1+h*d*(1-u)*(1+h*d*t) by linarith),
      div_le_iff₀ (by linarith : 0 < 1+h*d*(1-u)*(1+h*d*t)),abs_mul,abs_mul]
    have c : |t-(1-u)*(1+h*d*t)| ≤ 3 := (abs_sub _ _).trans (by linarith)
    have f : |1-u| * |d| ≤ 2 := by nlinarith [abs_nonneg d]
    linarith [mul_le_mul f c (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hr,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul]
  linarith [mul_le_mul hh hr (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/1000)]

namespace Frame
variable {p : Frame}

structure Tiny (p : Frame) : Prop where
  pos : 0 < p.x
  small : p.x ≤ 1/250
  h : 0 < p.h
  clock : 0 ≤ p.r ∧ p.r ≤ p.x^4
  exact : p.h=p.r^2*p.a^2

theorem tiny (r : Region p) : Tiny p := by
  have hn : 0 < p.n := by linarith [r.time]
  have hv : 0 < p.s.v := by linarith [r.large]
  refine ⟨by rw [x]; positivity,one_div_le_one_div_of_le (by norm_num) r.large,
    by rw [h]; positivity,⟨by rw [Frame.r]; positivity,?_⟩,h_eq hn hv⟩
  exact (normalize hv).2.2.2.2.2.le.trans
    (mul_le_of_le_one_right (by positivity) r.clock)

theorem Tiny.size (t : Tiny p) :
    p.h ≤ p.x^4/1000 ∧ |p.h| ≤ 1/1000 ∧ p.r^2*p.a ≤ p.x^4/1000 := by
  have xp := t.pos
  have u : p.x^2 ≤ 1/60000 := by nlinarith [t.small]
  have v : p.x^4 ≤ 1 := by nlinarith [sq_nonneg p.x]
  have e : p.r^2 ≤ p.x^4 := by nlinarith [t.clock.1,t.clock.2]
  have l : p.r^2*p.a ≤ p.x^4/1000 := by
    rw [a]
    linarith [mul_le_mul e u (sq_nonneg _) (by positivity),pow_pos xp 4]
  have f : p.h ≤ p.x^4/1000 := by
    rw [t.exact]
    have g : p.a^2 ≤ p.a := by rw [a]; nlinarith [sq_nonneg p.x]
    exact (mul_le_mul_of_nonneg_left g (sq_nonneg _)).trans l
  exact ⟨f,by rw [abs_of_pos t.h]; linarith,l⟩

theorem fourthE (t : Tiny p) {z : ℝ} (b : row p.n z ≤ 6) :
    |p.E z| ≤ 4*p.x^4 := by
  have s : √(2*row p.n z) ≤ 4 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  have := t.clock.1
  rw [E,abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left s this,t.clock.2]

theorem fourthG (t : Tiny p) (hv : 0 < p.s.v)
    (b : 0 ≤ p.P ∧ p.P ≤ 11) (c : 0 ≤ p.Q ∧ p.Q ≤ 2) : |p.G| ≤ 100*p.x^4 := by
  have m : p.a ≤ 1/60000 := by rw [a]; nlinarith [t.small,t.pos]
  have pp := b.1
  have qp := c.1
  have ap : 0 ≤ p.a := by rw [a]; positivity
  have l : 9/10 ≤ 1-p.a*p.P := by nlinarith [b.2]
  have r : 9/10 ≤ 1-p.a*p.Q := by nlinarith [c.2]
  have d : 1/2 ≤ (1-p.a*p.P)*(1-p.a*p.Q)^2+p.a^3*p.P*p.Q^2 := by
    have s : (9/10:ℝ)^2 ≤ (1-p.a*p.Q)^2 := by nlinarith
    linarith [mul_le_mul l s (by norm_num) (by linarith),
      show 0 ≤ p.a^3*p.P*p.Q^2 by positivity]
  have den : 0 < (1-p.a*p.P)*(1-p.a*p.Q)^2+p.a^3*p.P*p.Q^2 := by linarith
  have z : p.P*p.Q^2 ≤ 44 := by
    nlinarith [c.2,mul_le_mul_of_nonneg_left (show p.Q^2 ≤ 4 by nlinarith [c.2]) pp,b.2]
  rw [third hv,abs_of_nonneg (by positivity),div_le_iff₀ den]
  have eq : p.x^4=p.a^2 := by rw [a]; ring
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left z (sq_nonneg p.a),
    mul_le_mul_of_nonneg_left d (sq_nonneg p.a),sq_nonneg p.a]


theorem hiddenResidue (t : Tiny p) {u b : ℝ} (e : p.a*u ∈ Set.Icc (0:ℝ) 1) (w : |b| ≤ 100) :
    |change (p.a*u) (p.x*b) p.h (theta (p.h*(p.x*b))) - (1-p.a*u)| ≤ (1:ℕ)*p.x^4 := by
  have d : |p.x*b| ≤ 2 := by
    rw [abs_mul,abs_of_pos t.pos]
    linarith [mul_le_mul_of_nonneg_left w t.pos.le,t.small]
  obtain ⟨k,h⟩ := factor e d t.size.2.1
  rw [change,add_sub_cancel_left,abs_mul,abs_of_pos t.h]
  norm_num; linarith [mul_le_mul_of_nonneg_left k t.h.le,t.size.1,pow_pos t.pos 4]

theorem outputResidue (t : Tiny p) (hn : 0 < p.n) (hv : 0 < p.s.v)
    {z w : ℝ} (m : 0 ≤ row p.n z ∧ row p.n z ≤ 6) (u : |w| ≤ 1000) :
    |p.corr z w| ≤ (1:ℕ)*p.x^4 := by
  let d := 1/2+p.a*w
  have e : p.a*p.E z ∈ Set.Icc (0:ℝ) 1 := by
    rw [← err_eq hn hv]
    exact ⟨(LogisticModelInference.sigmoid_range _).1.le,
      (LogisticModelInference.sigmoid_range _).2.le⟩
  have ap : 0 ≤ p.a := by rw [a]; positivity
  have b : p.a ≤ 1/60000 := by rw [a]; nlinarith [t.small,t.pos]
  have f : |d| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ap,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [mul_le_mul_of_nonneg_left u ap]
  let θ := theta (p.h*d)
  let k := change (p.a*p.E z) d p.h θ
  obtain ⟨r,s⟩ := factor e (show |d| ≤ 2 by linarith) t.size.2.1
  have dk : |d*k| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul f s (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a1 : |-2*d*rem (p.a*p.E z) d p.h θ| ≤ 20 := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (show 2*|d| ≤ 2 by linarith) r (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a2 : |2*d*k| ≤ 4 := by rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have a3 : |(1+p.h)*(d*k)^2| ≤ 8 := by
    rw [abs_mul,abs_of_pos (by linarith [t.h] : 0 < 1+p.h),abs_pow]
    have l : 1+p.h ≤ 2 := by linarith [(abs_le.mp t.size.2.1).2]
    exact (mul_le_mul l (pow_le_pow_left₀ (abs_nonneg _) dk 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have mg : 0 ≤ row p.n z*p.r^2*p.a := by have := m.1; positivity
  have mc : row p.n z*p.r^2*p.a ≤ 6*(p.x^4/1000) := by
    rw [mul_assoc]
    exact mul_le_mul m.2 t.size.2.2 (by positivity) (by norm_num)
  unfold corr correction
  dsimp only
  rw [abs_mul,abs_of_nonneg mg]
  have bound : |-2*d*rem (p.a*p.E z) d p.h θ-2*d*k+(1+p.h)*(d*k)^2| ≤ 32 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3 |>.trans ?_)
    norm_num
  exact (mul_le_mul_of_nonneg_left bound mg).trans (by norm_num; linarith [pow_pos t.pos 4])

end Frame
end
end GeneralizedIntervalArithmetic.XorTail
