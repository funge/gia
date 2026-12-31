import XorGrowth
import XorLimit

namespace GeneralizedIntervalArithmetic.XorReadout
open XorOrbit XorScaled XorGrowth XorTightRate XorBalance
open Real (log)
open Filter Topology
noncomputable section

theorem equilibrium : Tendsto profile atTop
    (𝓝 ![center 2,center (9/2),center (11/2),0,0]) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨r,hu,hv,φ,hφ,h⟩ := extract hs
  obtain ⟨a,b,c,d,e⟩ := XorLimit.balanced (hs.comp hφ) hu hv h
  have eq : r = ![center 2,center (9/2),center (11/2),0,0] := by
    funext i
    fin_cases i
    · exact eq_center a
    · exact eq_center b
    · exact eq_center c
    · exact d
    · exact e
  subst r
  exact ⟨φ,h⟩

private theorem margin {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => f n - target n) atTop (𝓝 (center c))) :
    Tendsto (fun n => f n - s n / 2) atTop (𝓝 (-log (2*c)/2)) ∧
    Tendsto (fun n => time n * mass (f n)) atTop (𝓝 c) := by
  have m := (row_limit tendsto_id (u := f) h).2
  rw [at_center hc] at m
  refine ⟨?_,m⟩
  have e : center c - log 400 / 2 = -log (2*c)/2 := by
    unfold center
    rw [← sub_div,← Real.log_div (by positivity) (by norm_num),
      show 200/c/400 = (2*c)⁻¹ by field_simp; ring, Real.log_inv]
  rw [← e]
  refine (h.sub_const (log 400 / 2)).congr' (Eventually.of_forall fun n => ?_)
  unfold s target
  rw [Real.log_div (time_pos _).ne' (by norm_num)]
  ring

theorem first :
    Tendsto (fun n => (orbit n).x - s n / 2) atTop (𝓝 (-log (2*(2))/2)) ∧
    Tendsto (fun n => time n * (orbit n).A) atTop (𝓝 (2)) :=
  margin (f := fun n => (orbit n).x) (by norm_num : (0:ℝ) < 2)
  (tendsto_pi_nhds.mp equilibrium 0)
theorem mixed :
    Tendsto (fun n => (orbit n).y - s n / 2) atTop (𝓝 (-log (2*(9/2))/2)) ∧
    Tendsto (fun n => time n * (orbit n).B) atTop (𝓝 (9/2)) :=
  margin (f := fun n => (orbit n).y) (by norm_num : (0:ℝ) < 9/2)
  (tendsto_pi_nhds.mp equilibrium 1)
theorem last :
    Tendsto (fun n => (orbit n).z - s n / 2) atTop (𝓝 (-log (2*(11/2))/2)) ∧
    Tendsto (fun n => time n * (orbit n).C) atTop (𝓝 (11/2)) :=
  margin (f := fun n => (orbit n).z) (by norm_num : (0:ℝ) < 11/2)
  (tendsto_pi_nhds.mp equilibrium 2)

theorem miss : Tendsto (fun n => (orbit n).v*(1-(orbit n).a)) atTop (𝓝 0) :=
  tendsto_pi_nhds.mp equilibrium 3
theorem leak : Tendsto (fun n => (orbit n).v*(orbit n).f) atTop (𝓝 0) :=
  tendsto_pi_nhds.mp equilibrium 4

private theorem transfer {u v : ℕ → ℝ} {a b : ℝ} (h : Tendsto u atTop (𝓝 a))
    (e : a = b) (eq : ∀ n, u n = v n) : Tendsto v atTop (𝓝 b) :=
  e ▸ h.congr' (Eventually.of_forall eq)

theorem direct : Tendsto (fun n => (orbit n).d - s n) atTop (𝓝 (-(log 9 + log 11)/2)) := by
  have h := ((mixed.1.add last.1).add leak).sub last_small
  norm_num at h
  refine transfer h (by ring) fun n => ?_
  unfold State.y State.z
  ring

theorem bias : Tendsto (fun n => (orbit n).c - 3/2*s n) atTop (𝓝 (-log 9 - log 11/2)) := by
  have h := (mixed.1.add direct).add leak
  norm_num at h
  refine transfer h (by ring) fun n => ?_
  unfold State.y
  ring

theorem output : Tendsto (fun n => (orbit n).v - 2*s n) atTop (𝓝 (-log 4/2-log 9-log 11/2)) := by
  have h := (first.1.add bias).add miss
  norm_num at h
  refine transfer h (by ring) fun n => ?_
  unfold State.x
  ring

theorem relative : Tendsto (fun n => (orbit n).v / s n) atTop (𝓝 2) := by
  have h := (output.div_atTop s_top).add_const 2
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [sub_div,mul_div_cancel_right₀ _ (s_pos n).ne',sub_add_cancel]

end
end GeneralizedIntervalArithmetic.XorReadout
