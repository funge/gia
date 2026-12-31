import XorDescent
import XorHundredThousand

namespace GeneralizedIntervalArithmetic.XorConvergence
open XorDescent (Safe sizeSq error_le)
open XorHundredThousand (lastLoss)
open XorFast (P seed18)
open XorGrid (Enc scale pos)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open SigmoidXorBatch (X Y)
open SigmoidBackprop (predict)
open Filter Topology

private theorem cap {a : XorGrid.I} {x : ℝ} (h : Enc P a x) (n : ℕ)
    (lo : -(n:ℤ) * scale P ≤ a.1) (hi : a.2 ≤ (n:ℤ) * scale P) : x^2 ≤ (n:ℝ)^2 := by
  have l : -(n:ℝ) * scale P ≤ (a.1:ℝ) := by exact_mod_cast lo
  have u : (a.2:ℝ) ≤ (n:ℝ) * scale P := by exact_mod_cast hi
  have l' := le_of_mul_le_mul_right (l.trans h.1) (pos P)
  have u' := le_of_mul_le_mul_right (h.2.trans u) (pos P)
  exact sq_le_sq' l' u'

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
private theorem low : L (model 100000) ≤ 1/5800 := by
  have h : lastLoss.2 * 5800 ≤ (scale P:ℤ) := by decide +kernel
  have hr : (lastLoss.2:ℝ) * 5800 ≤ (scale P:ℝ) := by exact_mod_cast h
  refine (XorGrid.ends XorHundredThousand.narrow.1).2.trans ?_
  unfold XorGrid.val
  rw [div_le_div_iff₀ (pos _) (by norm_num),one_mul]
  exact hr

/-- The checked end of the replay lies inside the invariant region.
Only coarse integer bounds on the four readout parameters are needed. -/
theorem entry_bounds : L (model 100000) ≤ 1/5800 ∧ sizeSq (model 100000) ≤ 896 := by
  have h := XorHundredThousand.enclosed 100000
  rw [XorHundredThousand.linked] at h
  have hd (i : Fin 2) := cap (h.1 i) 10 (by decide +kernel) (by decide +kernel)
  have hv := cap h.2.2.2.1 20 (by decide +kernel) (by decide +kernel)
  have hc := cap h.2.2.2.2 14 (by decide +kernel) (by decide +kernel)
  have hs : sizeSq (model 100000) ≤ 896 := by
    unfold sizeSq
    norm_num at hd hv hc
    linarith only [hd 0,hd 1,hv,hc]
  exact ⟨low,hs⟩

theorem entry : Safe (model 100000) := by
  obtain ⟨hl,hs⟩ := entry_bounds
  exact ⟨hl.trans (by norm_num),
    (mul_le_mul hl hs (by unfold sizeSq; positivity) (by norm_num)).trans (by norm_num)⟩

private theorem advance (n : ℕ) (h : Safe (model n)) :
    Safe (model (n+1)) ∧ L (model (n+1)) + L (model n)^3 ≤ L (model n) := by
  rw [show model (n+1) = SigmoidStep.step (1/2) .sum X Y (model n) by
    unfold model; rw [SigmoidIteration.iterate]]
  exact XorDescent.step _ h

theorem invariant (n : ℕ) (hn : 100000 ≤ n) : Safe (model n) := by
  induction n,hn using Nat.le_induction with
  | base => exact entry
  | succ n _ ih => exact (advance n ih).1

theorem cubic (n : ℕ) (hn : 100000 ≤ n) :
    L (model (n+1)) + L (model n)^3 ≤ L (model n) :=
  (advance n (invariant n hn)).2

/-- Strict descent includes the prefix certified by interval replay. -/
theorem descent (n : ℕ) : L (model (n+1)) < L (model n) := by
  rcases lt_or_ge n 100000 with h|h
  · exact (XorHundredThousand.certified n h).1.1
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ (pow_pos (XorDescent.positive _) _)) (cubic n h)

theorem strict : StrictAnti (fun n => L (model n)) := strictAnti_nat_of_succ_lt descent

/-- The cubic decrement rules out every positive limiting loss. -/
theorem loss_zero : Tendsto (fun n => L (model n)) atTop (𝓝 0) := by
  let a := ⨅ n, L (model n)
  have h : Tendsto (fun n => L (model n)) atTop (𝓝 a) :=
    tendsto_atTop_ciInf strict.antitone ⟨0,by rintro _ ⟨n,rfl⟩; exact (XorDescent.positive _).le⟩
  have h₀ : 0 ≤ a := ge_of_tendsto' h fun n => (XorDescent.positive _).le
  have h₁ : a + a^3 ≤ a :=
    le_of_tendsto_of_tendsto ((h.comp (tendsto_add_atTop_nat 1)).add (h.pow 3)) h
      (eventually_atTop.2 ⟨100000,cubic⟩)
  have ha : a = 0 := by
    by_contra hn
    linarith only [h₁,pow_pos (lt_of_le_of_ne h₀ (Ne.symm hn)) 3]
  rwa [ha] at h

theorem prediction (i : Fin 4) :
    Tendsto (fun n => predict (model n) (X i)) atTop (𝓝 (Y i)) := by
  have h : Tendsto (fun n => Real.sqrt (2*L (model n))) atTop (𝓝 0) := by
    simpa using (loss_zero.const_mul 2).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [Real.dist_eq]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact error_le _ i)

open LogisticModelInference (sigmoid_range sigmoid_strictMono)
open SigmoidBackprop (logit)

private theorem margin (i : Fin 4) (r : ℝ) :
    ∀ᶠ n in atTop, (Y i = 0 → logit (model n) (X i) ≤ -r) ∧
      (Y i = 1 → r ≤ logit (model n) (X i)) := by
  have h := prediction i
  apply Eventually.and
  · by_cases hi : Y i = 0
    · rw [hi] at h
      filter_upwards [h.eventually_lt_const (sigmoid_range (-r)).1] with n hn
      exact fun _ => (sigmoid_strictMono.lt_iff_lt.mp hn).le
    · exact Eventually.of_forall fun _ e => (hi e).elim
  · by_cases hi : Y i = 1
    · rw [hi] at h
      filter_upwards [h.eventually_const_lt (sigmoid_range r).2] with n hn
      exact fun _ => (sigmoid_strictMono.lt_iff_lt.mp hn).le
    · exact Eventually.of_forall fun _ e => (hi e).elim

-- The alternating sum cancels both skip weights and the output bias.
private theorem contrast (p : XorDescent.Point) :
    logit p (X 1) + logit p (X 2) - logit p (X 0) - logit p (X 3) ≤
      4 * |p.2.2.2.1 0| := by
  have h (i : Fin 4) :
      |p.2.2.2.1 0 * SigmoidBackprop.hidden p (X i) 0| ≤ |p.2.2.2.1 0| := by
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    unfold SigmoidBackprop.hidden
    rw [abs_of_pos (sigmoid_range _).1]
    exact (sigmoid_range _).2.le
  have eq (i : Fin 4) : logit p (X i) = p.1 0 * X i 0 + p.1 1 * X i 1 +
      (p.2.2.2.1 0 * SigmoidBackprop.hidden p (X i) 0 + p.2.2.2.2) := by
    simp [logit,IntervalDotProduct.dot,Fin.sum_univ_two]
  rw [eq,eq,eq,eq]
  have a := (abs_le.mp (h 0)).1
  have b := (abs_le.mp (h 1)).2
  have c := (abs_le.mp (h 2)).2
  have d := (abs_le.mp (h 3)).1
  simp [X,SigmoidXorBatch.bits] at a b c d ⊢
  linarith only [a,b,c,d]

/-- Predictions converge, while the hidden-to-output weight escapes
every bounded interval. There is no finite limiting parameter vector. -/
theorem readout_unbounded : Tendsto (fun n => |(model n).2.2.2.1 0|) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [margin 0 r,margin 1 r,margin 2 r,margin 3 r] with n a b c d
  have y (i : Fin 4) : Y i = ![(0:ℝ),1,1,0] i := by
    fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  linarith only [a.1 (y 0),b.2 (y 1),c.2 (y 2),d.1 (y 3),contrast (model n)]

/-- For seven stored 64-bit words, every infinite continuation has a
nondecreasing step arbitrarily late, regardless of the update rule. -/
theorem stored_limit (s : ℕ → SigmoidXorTraining.State) (valid : ∀ n i, s n i < 2^64)
    (N : ℕ) : ∃ n ≥ N, SigmoidXorTraining.loss (s n) ≤ SigmoidXorTraining.loss (s (n+1)) := by
  by_contra! h
  have strictTail : StrictAnti (fun k => SigmoidXorTraining.loss (s (N+k))) :=
    strictAnti_nat_of_succ_lt fun k => h (N+k) (Nat.le_add_right _ _)
  let encode (k : ℕ) (i : Fin 7) : Fin (2^64) := ⟨s (N+k) i,valid _ _⟩
  apply not_injective_infinite_finite encode
  intro j k he
  apply strictTail.injective
  exact congrArg SigmoidXorTraining.loss (funext fun i => congrArg Fin.val (congrFun he i))

end GeneralizedIntervalArithmetic.XorConvergence
