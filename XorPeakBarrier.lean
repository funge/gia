import XorPeakFinite

namespace GeneralizedIntervalArithmetic.XorPeak

-- Quadratic part of the forcing at x = 0 in the coordinates L and K.
theorem hidden_quadratic (P Q : ℝ) :
    let l := 36 - 2*P - 9*Q
    let k := P - 45*Q/8
    4*(2*P+9*Q) + 4*P*(2-(2*P-9*Q)) + 18*Q*(2-(27/2*Q-2*P)) =
      8*l - 2/9*l^2 - 64/9*k^2 := by
  dsimp
  ring

-- Partial derivative with respect to x² at the limiting masses,
-- with P and Q held fixed. The remaining drift goes into the cubic term.
theorem forcing_coefficient :
    let A : ℝ := 80/9
    let B : ℝ := -16/9
    let Q : ℝ := 16/9
    let j := 10*(A-20)
    let k := Q*(B-8)
    4*(10*A+2*Q*B) + 40*(A-36-j+2*k+40) + 32*(A-36-3*k+j+4*Q) = 111200/81 := by
  norm_num

def Window (x l H : ℝ) : Prop :=
  8*l + 111200/81*x^2 + 28*(x*l) ≤ H ∧ H ≤ 11*l

-- A discrete comparison lemma. The interval checker supplies the local
-- estimates. The two moving barriers must survive the *same* update.
theorem barrier_step {x x' l l' H H' h f R d s s' : ℝ}
    (hx : 0 < x) (small : x ≤ 1/250) (next : 0 < x' ∧ x' ≤ x)
    (floor : 1000*x^2 ≤ l) (hl' : 0 < l')
    (step : 0 < h ∧ h ≤ 1/2) (factor : 1 ≤ f ∧ f ≤ 101/100)
    (rate : 399/100 ≤ R ∧ R ≤ 401/100)
    (drift : l-4*h*(x*l) ≤ l' ∧ l' ≤ l-3*h*(x*l))
    (drop : H-8*l-111200/81*x^2-8*(x*l) ≤ d ∧ d ≤ H-8*l-111200/81*x^2+10*(x*l))
    (update : H' = H + h*(x*R*H - f*d))
    (loss : s' = s - h*x^2*d)
    (win : Window x l H) : s' < s ∧ Window x' l' H' := by
  have hl : 0 < l := lt_of_lt_of_le (by positivity) floor
  have hp : 0 < x*l := by positivity
  obtain ⟨low,high⟩ := win
  have hd : 0 < d := by linarith [drop.1]
  have hr : 31*(x*l) ≤ x*R*H := by
    have m : 8*l ≤ H := by linarith [sq_nonneg x]
    have z := mul_le_mul (mul_le_mul_of_nonneg_left rate.1 hx.le) m
      (by positivity) (mul_pos hx (show 0 < R by linarith [rate.1])).le
    linarith
  have hu : x*R*H ≤ 45*(x*l) := by
    have hH : 0 ≤ H := by linarith [sq_nonneg x]
    have z := mul_le_mul (mul_le_mul_of_nonneg_left rate.2 hx.le) high hH (by positivity)
    linarith
  have hstep := step.1
  refine ⟨by rw [loss]; exact sub_lt_self _ (by positivity),?_,?_⟩
  · have hd' := mul_le_mul_of_nonneg_left drop.2 (show 0 ≤ f by linarith [factor.1])
    have hf : 0 ≤ 1-h*f := by
      have z := mul_le_mul step.2 factor.2 (by linarith [factor.1]) (by norm_num)
      linarith
    have hxl := mul_le_mul next.2 (show l' ≤ l by linarith [drift.2,mul_pos hstep hp])
      hl'.le hx.le
    have sq := pow_le_pow_left₀ next.1.le next.2 2
    linarith only [update,sq,hxl,drift.2,
      mul_le_mul_of_nonneg_left hr hstep.le,mul_le_mul_of_nonneg_left hd' hstep.le,
      mul_le_mul_of_nonneg_left low hf,
      mul_le_mul_of_nonneg_right factor.2 (mul_pos hstep hp).le,mul_pos hstep hp]
  · have z : d ≤ f*d := by simpa using mul_le_mul_of_nonneg_right factor.1 hd.le
    have room : 97*(x*l) + 111200/81*x^2 ≤ 3*l := by
      linarith [mul_le_mul_of_nonneg_right small hl.le]
    linarith only [update,drift.1,mul_le_mul_of_nonneg_left hu hstep.le,
      mul_le_mul_of_nonneg_left (drop.1.trans z) hstep.le,
      mul_le_mul_of_nonneg_left room hstep.le,
      mul_le_mul_of_nonneg_left high (show 0 ≤ 1-h by linarith [step.2])]

end GeneralizedIntervalArithmetic.XorPeak
