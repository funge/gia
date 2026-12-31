import XorScaled

namespace GeneralizedIntervalArithmetic.XorLimit
open XorScaled XorBalance XorTightRate XorOrbit
open SigmoidXorStep (L)
open SigmoidBackprop (predict)
open SigmoidXorBatch (X Y)
open SigmoidIteration (model)
open Filter Topology
noncomputable section

-- If strict descent failed to be uniform away from the minimum,
-- a limiting profile there would have zero drift.
private theorem uniform {b : ℝ} (hb : XorBalance.minimum < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, bound n ≤ 1 ∧ (b ≤ energy n → bound n ≤ -δ) := by
  by_contra bad
  have choose_bad (k : ℕ) : ∃ n ≥ k, ¬(bound n ≤ 1 ∧
      (b ≤ energy n → bound n ≤ -(1/time k))) := by
    have h : ¬∀ᶠ n in atTop, bound n ≤ 1 ∧
        (b ≤ energy n → bound n ≤ -(1/time k)) :=
      fun he => bad ⟨1/time k,one_div_pos.mpr (time_pos k),he⟩
    exact frequently_atTop.mp (not_eventually.mp h) k
  choose s hs hbad using choose_bad
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  obtain ⟨r,_,_,φ,hφ,hr⟩ := extract ht
  obtain ⟨he,hd⟩ := limits (ht.comp hφ) hr
  have h₁ := hd.eventually_lt_const (show drift r < 1 by linarith [nonpositive r])
  have h₂ : ∀ᶠ i in atTop, b ≤ energy (s (φ i)) ∧
      -(1/time (φ i)) < bound (s (φ i)) := by
    filter_upwards [h₁] with i hi
    have h := hbad (φ i)
    change bound (s (φ i)) < 1 at hi
    exact ⟨le_of_not_gt fun h' => h ⟨hi.le,fun hh => (not_le.mpr h' hh).elim⟩,
      lt_of_not_ge fun h' => h ⟨hi.le,fun _ => h'⟩⟩
  have h₃ : b ≤ value r := ge_of_tendsto he (h₂.mono fun _ h => h.1)
  have h₄ : Tendsto (fun i => -(1/time (φ i))) atTop (𝓝 (0:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (time_top.comp hφ)).neg
  have h₅ : 0 ≤ drift r := le_of_tendsto_of_tendsto h₄ hd (h₂.mono fun _ h => h.2.le)
  exact not_le.mpr hb (h₃.trans_eq (stationary h₅).value_eq)

-- Compare against the growing logarithmic target to rule out staying
-- above b forever. This avoids assuming the energy is monotone.
private theorem enter {b δ : ℝ} (hd : 0 < δ) {N : ℕ} (hN : 100000 ≤ N)
    (h : ∀ n ≥ N, b ≤ energy n → bound n ≤ -δ) :
    ∃ n ≥ N, energy n < b := by
  by_contra! high
  have le (n : ℕ) (hn : N ≤ n) : energy n + δ*target n ≤ energy N + δ*target N := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_left _ (time_pos n)
      linarith only [step n (hN.trans hn),h n hn (high n hn),hd,
        mul_le_mul_of_nonneg_left (motion n).2.1 hd.le]
  have ht := target_top.const_mul_atTop hd
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop (energy N + δ*target N)))).exists
  linarith only [le n hn,lower n (hN.trans hn),hn']

theorem eventually_below {b : ℝ} (hb : XorBalance.minimum < b) :
    ∀ᶠ n in atTop, energy n < b := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  obtain ⟨δ,hd,h⟩ := uniform hc
  have tiny := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop time_top).eventually_lt_const
    (sub_pos.mpr hcb)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((eventually_ge_atTop 100000).and h).and tiny)
  obtain ⟨k,hk,he⟩ := enter hd (hN N le_rfl).1.1 (b := c) (fun n hn => (hN n hn).1.2.2)
  refine eventually_atTop.mpr ⟨k,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact he.trans hcb
  | succ n hn ih =>
    obtain ⟨⟨h₀,h₁,h₂⟩,h₃⟩ := hN n (hk.trans hn)
    have inc : energy (n+1)-energy n ≤ bound n/time n := by
      rw [le_div_iff₀ (time_pos n),mul_comm]
      exact step n h₀
    rcases le_or_gt c (energy n) with big|small
    · have : bound n/time n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        ((h₂ big).trans (neg_nonpos.mpr hd.le)) (time_pos n).le
      linarith only [inc,this,ih]
    · linarith only [inc,small,h₃,div_le_div_of_nonneg_right h₁ (time_pos n).le]

private theorem balanced {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {r : Profile} (hu : 0 ≤ r 3) (hv : 0 ≤ r 4)
    (hr : Tendsto (fun i => profile (s i)) atTop (𝓝 r)) : Balanced r := by
  apply minimize hu hv
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨i,l,u⟩ := ((hs.eventually (eventually_below hb)).and
    ((limits hs hr).1.eventually_const_lt hb')).exists
  exact not_le.mpr l u.le

private theorem unshift {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => time n*f n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop (𝓝 c) := by
  have h₁ := h.div_atTop time_top
  have h₂ : Tendsto f atTop (𝓝 0) :=
    h₁.congr' (Eventually.of_forall fun n => mul_div_cancel_left₀ _ (time_pos n).ne')
  have h₃ := h.sub (h₂.const_mul 190000)
  rw [mul_zero,sub_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun n => ?_)
  simp only [time]
  ring

/-- Contributions to the limiting summed half-squared error, in the
order 00, 01, 10, 11. The two mixed inputs each contribute 9/2. -/
def share : Fin 4 → ℝ := ![2,9/2,9/2,11/2]

theorem row (i : Fin 4) :
    Tendsto (fun n : ℕ => (n:ℝ) * SigmoidBackprop.loss (X i) (Y i) (model n))
      atTop (𝓝 (share i)) := by
  apply unshift
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨r,hu,hv,φ,hφ,h⟩ := extract hs
  refine ⟨φ,?_⟩
  let k := fun j => s (φ j)
  have hk : Tendsto k atTop atTop := hs.comp hφ
  obtain ⟨a,b,c,_,_⟩ := balanced hk hu hv h
  have hr := tendsto_pi_nhds.mp h
  have hx := (row_limit hk (u := fun j => (orbit (k j)).x) (x := r 0) (hr 0)).1
  have hy := (row_limit hk (u := fun j => (orbit (k j)).y) (x := r 1) (hr 1)).1
  have hz := (row_limit hk (u := fun j => (orbit (k j)).z) (x := r 2) (hr 2)).1
  rw [a] at hx
  rw [b] at hy
  rw [c] at hz
  fin_cases i <;> first
    | refine hx.congr' (Eventually.of_forall fun j => ?_)
    | refine hy.congr' (Eventually.of_forall fun j => ?_)
    | refine hz.congr' (Eventually.of_forall fun j => ?_)
  all_goals
    dsimp only [k,SigmoidBackprop.loss]
    rw [← exact_run,(State.row _ _).2]
    norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
    ring

/-- For exact training from the Figure 3 decimals with learning rate
1/2, the leading coefficient of the summed loss is exactly 33/2. -/
theorem scaled_loss :
    Tendsto (fun n : ℕ => (n:ℝ) * L (model n)) atTop (𝓝 (33/2)) := by
  have h := (((row 0).add (row 1)).add (row 2)).add (row 3)
  rw [show share 0+share 1+share 2+share 3 = 33/2 by change (2:ℝ)+9/2+9/2+11/2 = 33/2; norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp [L,SigmoidBatch.objective,SigmoidBatch.factor,Fin.sum_univ_succ]
  ring

end
end GeneralizedIntervalArithmetic.XorLimit
