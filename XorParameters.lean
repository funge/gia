import XorHidden

namespace GeneralizedIntervalArithmetic.XorParameters
open XorOrbit XorGrowth XorTightRate
open SigmoidXorStep (read)
open SigmoidIteration (model)
open Real (log)
open Filter Topology
noncomputable section

/-- In the same order as the training certificate. The two hidden input
weights and hidden bias grow on the slower, iterated logarithm scale. -/
def growth (i : Fin 7) (n : ℕ) : ℝ :=
  let l := log n
  ![l,l,log l,log l,log l,l,l] i

def coefficient : Fin 7 → ℝ := ![-1,-1,-4,-4,2,-2,3/2]

def offset : Fin 7 → ℝ :=
  let direct := (log 9 + log 11)/2
  let hidden := log (10/9)
  ![direct,direct,hidden,hidden,log (2/5),log 4/2+log 9+log 11/2,-log 9-log 11/2]

private theorem log_shift {u v : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => u n - v n) atTop (𝓝 c)) (hv : Tendsto v atTop atTop)
    (hu : ∀ n, 0 < u n) :
    Tendsto (fun n => log (u n) - log (v n)) atTop (𝓝 0) := by
  have r : Tendsto (fun n => u n / v n) atTop (𝓝 1) := by
    have k := (h.div_atTop hv).add_const 1
    rw [zero_add] at k
    refine k.congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
    rw [sub_div,div_self hn.ne',sub_add_cancel]
  have l := r.log one_ne_zero
  rw [Real.log_one] at l
  refine l.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  exact Real.log_div (hu n).ne' hn.ne'

private theorem shift : Tendsto (fun n : ℕ => s n - log n) atTop (𝓝 0) := by
  apply log_shift (u := time) (c := 190000) _ tendsto_natCast_atTop_atTop time_pos
  simp [time]

private theorem shift₂ : Tendsto (fun n : ℕ => log (s n) - log (log n)) atTop (𝓝 0) :=
  log_shift shift (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) s_pos

private theorem restore {f u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto (fun n => u n - v n) atTop (𝓝 0))
    (h : Tendsto (fun n => f n - a*u n) atTop (𝓝 b)) :
    Tendsto (fun n => f n - a*v n) atTop (𝓝 b) := by
  have k := h.add (hu.const_mul a)
  rw [mul_zero,add_zero] at k
  exact k.congr' (Eventually.of_forall fun n => by ring)

private theorem shifted (i : Fin 7) :
    Tendsto (fun n => read (orbit n).point i - coefficient i *
      ![s n,s n,log (s n),log (s n),log (s n),s n,s n] i) atTop (𝓝 (offset i)) := by
  have d : Tendsto (fun n => -(orbit n).d - (-1)*s n) atTop (𝓝 ((log 9+log 11)/2)) := by
    have h := XorReadout.direct.neg
    rw [show -(-(log 9+log 11)/2) = (log 9+log 11)/2 by ring] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  have w : Tendsto (fun n => -(orbit n).w - (-4)*log (s n)) atTop (𝓝 (log (10/9))) := by
    rw [show (10:ℝ)/9 = (9/10)⁻¹ by norm_num,Real.log_inv]
    simpa [sub_eq_add_neg,add_comm] using XorHidden.weight.neg
  have v : Tendsto (fun n => -(orbit n).v - (-2)*s n) atTop
      (𝓝 (log 4/2+log 9+log 11/2)) := by
    have h := XorReadout.output.neg
    rw [show -(-log 4/2-log 9-log 11/2) = log 4/2+log 9+log 11/2 by ring] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  fin_cases i
  · exact d
  · exact d
  · exact w
  · exact w
  · exact XorHidden.bias
  · exact v
  · exact XorReadout.bias

/-- Each parameter minus its leading logarithmic term tends to a finite
offset. The index and step count refer to the original seven-parameter run. -/
theorem centered (i : Fin 7) :
    Tendsto (fun n => read (model n) i - coefficient i * growth i n)
      atTop (𝓝 (offset i)) := by
  simp only [← exact_run]
  refine restore (u := fun n => ![s n,s n,log (s n),log (s n),log (s n),s n,s n] i)
    ?_ (shifted i)
  fin_cases i <;> first | exact shift | exact shift₂

theorem rate (i : Fin 7) :
    Tendsto (fun n => read (model n) i / growth i n) atTop (𝓝 (coefficient i)) := by
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t : Tendsto (growth i) atTop atTop := by
    fin_cases i <;> first | exact l | exact Real.tendsto_log_atTop.comp l
  have h := ((centered i).div_atTop t).add_const (coefficient i)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div,mul_div_cancel_right₀ _ hn.ne',sub_add_cancel]

end
end GeneralizedIntervalArithmetic.XorParameters
