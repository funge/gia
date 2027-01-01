import XorStoredGrid
import XorPeakFinite

namespace GeneralizedIntervalArithmetic.XorStoredPeak
open XorGrid (Covers Enc Five I scale pos)
open XorPeak (run peak)
open XorFast (Q)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open XorHundredThousand (binary)
open XorScaledDescent (scaled)

noncomputable section

/-- Exact summed loss evaluated at the certified stored parameters.
The factor n and the multiplication are real. -/
def score (n : ℕ) := (n:ℝ) * L (binary n)

private theorem run_sound {s : Five I} {i : ℕ} (h : Covers Q s (model i)) (k : ℕ) :
    Covers Q (run s k) (model (i+k)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact XorFast.update ih

private theorem before : Covers Q (box 275) (model 19550) := by
  have first : Covers Q restart (model 16800) := by
    have a := XorFast.part1.join (by decide)
    have b := XorFast.append a (XorFast.part2.join (by decide))
    have c := XorFast.append b (XorFast.part3.join (by decide))
    exact XorPeak.late_sound c
  have walk (k : ℕ) (hk : k ≤ 275) : Covers Q (box k) (model (16800+k*10)) := by
    induction k with
    | zero => exact first
    | succ k ih =>
      have link : run (box k) 10 = box (k+1) := by
        have e := blocks ⟨k/35, by omega⟩ ⟨k%35, by omega⟩
        dsimp only at e
        rwa [Nat.div_add_mod' k] at e
      rw [← link,Nat.succ_mul,← Nat.add_assoc]
      exact run_sound (ih (by omega)) 10
  exact walk 275 le_rfl

private def interval (k : ℕ) := XorPeak.loss (run (box 275) k)

private theorem upper {n : ℕ} {a : I} (h : Enc Q a (L (model n))) (b : ℕ)
    (test : (n:ℤ)*a.2*10^13 < b*(scale Q:ℤ)) : scaled n < (b:ℝ)/10^13 := by
  have u : (n:ℝ)*a.2*10^13 < b*(scale Q:ℝ) := by exact_mod_cast test
  rw [scaled,lt_div_iff₀ (by norm_num)]
  apply lt_of_mul_lt_mul_right _ (pos Q).le
  rw [mul_right_comm,mul_assoc (n:ℝ) _ (scale Q:ℝ)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)) (by positivity)) u

private theorem lower {n : ℕ} {a : I} (h : Enc Q a (L (model n))) (b : ℕ)
    (test : b*(scale Q:ℤ) < (n:ℤ)*a.1*10^13) : (b:ℝ)/10^13 < scaled n := by
  have u : (b:ℝ)*(scale Q:ℝ) < n*(a.1:ℝ)*10^13 := by exact_mod_cast test
  rw [scaled,div_lt_iff₀ (by norm_num)]
  apply lt_of_mul_lt_mul_right _ (pos Q).le
  rw [mul_right_comm ((n:ℝ)*_),mul_assoc (n:ℝ) _ (scale Q:ℝ)]
  exact lt_of_lt_of_le u (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)) (by positivity))

-- The exact path is strictly monotone on each side. Four enclosures
-- suffice to separate the first two places from every other step.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 6000000 in
private theorem neighbors :
    173402538487641/10^13 < scaled peak ∧ scaled peak < 173402538487642/10^13 ∧
    173402538484875/10^13 < scaled 19559 ∧ scaled 19559 < 173402538484876/10^13 ∧
    scaled 19557 < 173402538480000/10^13 ∧ scaled 19560 < 173402538480000/10^13 := by
  have h (k : ℕ) : Enc Q (interval k) (L (model (19550+k))) :=
    (XorFast.batch (run_sound before k)).1
  exact ⟨lower (h 8) 173402538487641 (by decide +kernel),
    upper (h 8) 173402538487642 (by decide +kernel),
    lower (h 9) 173402538484875 (by decide +kernel),
    upper (h 9) 173402538484876 (by decide +kernel),
    upper (h 7) 173402538480000 (by decide +kernel),
    upper (h 10) 173402538480000 (by decide +kernel)⟩

theorem agreement (n : ℕ) (hn : n ≤ 100000) :
    |scaled n - score n| ≤ (n:ℝ) * (5/10^17) := by
  have h : |L (model n) - L (binary n)| < 5/10^17 := by
    rcases hn.eq_or_lt with rfl|lt
    · exact (XorHundredThousand.certified 99999 (by decide)).2.2.2
    · exact (XorHundredThousand.certified n lt).2.2.1
  rw [scaled,score,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)

theorem peak_value :
    17340253848763/10^12 < score peak ∧ score peak < 17340253848766/10^12 := by
  have h := abs_le.mp (agreement peak (by decide))
  have k : (peak:ℝ) = 19558 := by norm_num [peak]
  rw [k] at h
  constructor <;> linarith only [neighbors.1,neighbors.2.1,h.1,h.2]

theorem gap :
    27/10^11 < score 19558 - score 19559 ∧ score 19558 - score 19559 < 28/10^11 := by
  obtain ⟨a,b,c,d,_⟩ := neighbors
  have p := abs_le.mp (agreement 19558 (by decide))
  have q := abs_le.mp (agreement 19559 (by decide))
  unfold peak at a b
  constructor <;> linarith only [a,b,c,d,p.1,p.2,q.1,q.2]

theorem runner_up (n : ℕ) (hn : n ≤ 100000) (ne : n ≠ 19558) (ns : n ≠ 19559) :
    score n < score 19559 := by
  obtain ⟨_,_,c,_,left,right⟩ := neighbors
  have u : scaled n < 173402538480000/10^13 := by
    rcases lt_or_gt_of_ne ne with l|g
    · have lt : n ≤ 19557 := by omega
      exact (XorPeak.rising.monotoneOn (show n ≤ peak from l.le)
        (show 19557 ≤ peak by decide) lt).trans_lt left
    · have gt : 19560 ≤ n := by omega
      exact (XorPeak.falling.antitoneOn ⟨by decide,by decide⟩ ⟨g.le,hn⟩ gt).trans_lt right
  have cap : (n:ℝ) ≤ 100000 := by exact_mod_cast hn
  linarith only [u,c,(abs_le.mp (agreement n hn)).1,cap,(abs_le.mp (agreement 19559 (by decide))).2]

/-- Transfer the exact peak to every stored state through the certified
horizon. Even the worst pair of allowed perturbations leaves a gap. -/
theorem margin (n : ℕ) (hn : n ≤ 100000) (ne : n ≠ 19558) :
    score n + 27/10^11 < score 19558 := by
  have h : score n ≤ score 19559 := by
    by_cases e : n = 19559
    · exact e ▸ le_rfl
    · exact (runner_up n hn ne e).le
  linarith only [h,gap.1]

theorem unique (n : ℕ) (hn : n ≤ 100000) (ne : n ≠ 19558) : score n < score 19558 :=
  (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 27/10^11)).trans (margin n hn ne)

open SigmoidXorTraining (loss)
open Filter

/-- The exact batch loss on every seven-word model has a common
positive lower bound. Minimizing over all bit patterns with the total
decoder gives a bound that also applies to the finite encodings. -/
theorem loss_floor : ∃ c : ℝ, 0 < c ∧ ∀ s : SigmoidXorTraining.State,
    (∀ i, s i < 2^64) → c ≤ loss s := by
  let decode : (Fin 7 → Fin (2^64)) → SigmoidXorTraining.State :=
    fun w i => (w i).val
  obtain ⟨w, hw⟩ := Finite.exists_min (fun v => loss (decode v))
  exact ⟨loss (decode w), XorDescent.positive _, fun s hs => hw (fun i => ⟨s i, hs i⟩)⟩

/-- The threshold is independent of both the sequence and its update rule. -/
theorem eventually_above (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : SigmoidXorTraining.State, (∀ i, s i < 2^64) →
      B < (n:ℝ) * loss s := by
  obtain ⟨c,hc,lower⟩ := loss_floor
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  filter_upwards [lim.eventually (eventually_gt_atTop B)] with n hn s hs
  exact lt_of_lt_of_le hn (mul_le_mul_of_nonneg_left (lower s hs) (Nat.cast_nonneg n))

/-- At sufficiently late indices, even the best possible stored model
exceeds the observed peak. This statement needs no continuation oracle. -/
theorem overtaken :
    ∃ N : ℕ, 100000 < N ∧ ∀ n ≥ N, ∀ s : SigmoidXorTraining.State, (∀ i, s i < 2^64) →
      score 19558 < (n:ℝ) * loss s := by
  obtain ⟨k,h⟩ := eventually_atTop.1 (eventually_above (score 19558))
  exact ⟨max k 100001,by omega,fun n hn => h n (le_trans (le_max_left _ _) hn)⟩

variable (s : ℕ → SigmoidXorTraining.State) (valid : ∀ n i, s n i < 2^64)
include valid

theorem diverges : Tendsto (fun n : ℕ => (n:ℝ) * loss (s n)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_above B] with n hn
  exact (hn (s n) (valid n)).le

theorem no_maximum (k : ℕ) : ∃ n > k, (k:ℝ) * loss (s k) < (n:ℝ) * loss (s n) := by
  exact ((eventually_gt_atTop k).and
    ((diverges s valid).eventually (eventually_gt_atTop ((k:ℝ) * loss (s k))))).exists

end
end GeneralizedIntervalArithmetic.XorStoredPeak
