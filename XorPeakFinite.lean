import XorPeakReplay
import XorPeakEarly0
import XorPeakEarly1
import XorPeakPart2
import XorPeakPart3
import XorPeakPart4
import XorPeakPart5
import XorPeakPart6
import XorPeakPart7
import XorPeakPart8
import XorPeakPart9
import XorPeakPart10
import XorPeakPart11
import XorPeakPart12
import XorPeakPart13
import XorPeakPart14
import XorPeakPart15
import XorPeakPart16
import XorPeakPart17

namespace GeneralizedIntervalArithmetic.XorPeak
open XorFast

-- The first 11,200 steps restart from the 10,000-step proof at most
-- every 800 steps, then carry its final box another 1,200 updates.
private theorem earlyBand : Band 0 11200 := by
  have b0 : Band 0 800 := (prefix0.sound (early_sound 0 (by decide)) (by decide))
  have b1 : Band 0 1600 := b0.join (prefix1.sound (early_sound 80 (by decide)) (by decide))
  have b2 : Band 0 2400 := b1.join (prefix2.sound (early_sound 160 (by decide)) (by decide))
  have b3 : Band 0 3200 := b2.join (prefix3.sound (early_sound 240 (by decide)) (by decide))
  have b4 : Band 0 4000 := b3.join (prefix4.sound (early_sound 320 (by decide)) (by decide))
  have b5 : Band 0 4800 := b4.join (prefix5.sound (early_sound 400 (by decide)) (by decide))
  have b6 : Band 0 5600 := b5.join (prefix6.sound (early_sound 480 (by decide)) (by decide))
  have b7 : Band 0 6400 := b6.join (prefix7.sound (early_sound 560 (by decide)) (by decide))
  have b8 : Band 0 7200 := b7.join (prefix8.sound (early_sound 640 (by decide)) (by decide))
  have b9 : Band 0 8000 := b8.join (prefix9.sound (early_sound 720 (by decide)) (by decide))
  have b10 : Band 0 8800 := b9.join (prefix10.sound (early_sound 800 (by decide)) (by decide))
  have b11 : Band 0 9600 := b10.join (prefix11.sound (early_sound 880 (by decide)) (by decide))
  have b12 : Band 0 10000 := b11.join (prefix12.sound (early_sound 960 (by decide)) (by decide))
  have b13 : Band 0 11200 := b12.join (prefix13.sound (early_sound 1000 (by decide)) (by decide))
  exact b13

-- Every later restart uses the equality proved for the corresponding
-- prefix of the long replay. The new computation only needs real boxes.
theorem finite : Band 0 100000 := by
  have h1 := XorFast.part1.join (by decide)
  have h2 := XorFast.append h1 (XorFast.part2.join (by decide))
  have b2 : Band 0 16800 := earlyBand.join (part2.sound (late_sound h2) (by decide))
  have h3 := XorFast.append h2 (XorFast.part3.join (by decide))
  have b3 : Band 0 22400 := b2.join (part3.sound (late_sound h3) (by decide))
  have h4 := XorFast.append h3 (XorFast.part4.join (by decide))
  have b4 : Band 0 28000 := b3.join (part4.sound (late_sound h4) (by decide))
  have h5 := XorFast.append h4 (XorFast.part5.join (by decide))
  have b5 : Band 0 33600 := b4.join (part5.sound (late_sound h5) (by decide))
  have h6 := XorFast.append h5 (XorFast.part6.join (by decide))
  have b6 : Band 0 39200 := b5.join (part6.sound (late_sound h6) (by decide))
  have h7 := XorFast.append h6 (XorFast.part7.join (by decide))
  have b7 : Band 0 44800 := b6.join (part7.sound (late_sound h7) (by decide))
  have h8 := XorFast.append h7 (XorFast.part8.join (by decide))
  have b8 : Band 0 50400 := b7.join (part8.sound (late_sound h8) (by decide))
  have h9 := XorFast.append h8 (XorFast.part9.join (by decide))
  have b9 : Band 0 56000 := b8.join (part9.sound (late_sound h9) (by decide))
  have h10 := XorFast.append h9 (XorFast.part10.join (by decide))
  have b10 : Band 0 61600 := b9.join (part10.sound (late_sound h10) (by decide))
  have h11 := XorFast.append h10 (XorFast.part11.join (by decide))
  have b11 : Band 0 67200 := b10.join (part11.sound (late_sound h11) (by decide))
  have h12 := XorFast.append h11 (XorFast.part12.join (by decide))
  have b12 : Band 0 72800 := b11.join (part12.sound (late_sound h12) (by decide))
  have h13 := XorFast.append h12 (XorFast.part13.join (by decide))
  have b13 : Band 0 78400 := b12.join (part13.sound (late_sound h13) (by decide))
  have h14 := XorFast.append h13 (XorFast.part14.join (by decide))
  have b14 : Band 0 84000 := b13.join (part14.sound (late_sound h14) (by decide))
  have h15 := XorFast.append h14 (XorFast.part15.join (by decide))
  have b15 : Band 0 89600 := b14.join (part15.sound (late_sound h15) (by decide))
  have h16 := XorFast.append h15 (XorFast.part16.join (by decide))
  have b16 : Band 0 95200 := b15.join (part16.sound (late_sound h16) (by decide))
  have h17 := XorFast.append h16 (XorFast.part17.join (by decide))
  have b17 : Band 0 100000 := b16.join (part17.sound (late_sound h17) (by decide))
  exact b17

open XorScaledDescent (scaled)

theorem rising : StrictMonoOn scaled (Set.Iic peak) := by
  intro i hi j hj h
  change j ≤ peak at hj
  induction j,h using Nat.le_induction with
  | base =>
    have h := finite i (Nat.zero_le _) (by unfold peak at hj; omega)
    simpa [Turn,show i < peak from hj] using h
  | succ j hj' ih =>
    have h := finite j (Nat.zero_le _) (by unfold peak at hj; omega)
    exact (ih (Nat.le_of_succ_le hj)).trans (by simpa [Turn,show j < peak from hj] using h)

private theorem decreasing {b : ℕ} (h : Band peak b) :
    StrictAntiOn scaled (Set.Icc peak b) := by
  intro i hi j hj e
  have l := hi.1
  induction j,e using Nat.le_induction with
  | base => simpa [Turn,not_lt.mpr l] using h i l hj.2
  | succ j e ih =>
    have k := l.trans (Nat.le_of_succ_le e)
    have step := h j k hj.2
    exact lt_trans (by simpa [Turn,not_lt.mpr k] using step) (ih ⟨k,Nat.le_of_succ_le hj.2⟩)

theorem falling : StrictAntiOn scaled (Set.Icc peak 100000) :=
  decreasing fun i _ hi => finite i (Nat.zero_le _) hi

theorem unique_finite (i : ℕ) (hi : i ≤ 100000) (e : i ≠ peak) : scaled i < scaled peak := by
  rcases lt_or_gt_of_ne e with l | l
  · exact rising l.le (le_refl peak) l
  · exact falling ⟨le_rfl,by decide⟩ ⟨l.le,hi⟩ l

-- The only remaining premise for a global peak concerns consecutive
-- pairs starting at 100000. Eventual decrease alone would leave a gap.
def AfterReplay := ∀ n : ℕ, 100000 ≤ n → scaled (n+1) < scaled n

theorem global_of_afterReplay (tail : AfterReplay) :
    StrictMonoOn scaled (Set.Iic peak) ∧ StrictAntiOn scaled (Set.Ici peak) ∧
    ∀ i : ℕ, i ≠ peak → scaled i < scaled peak := by
  have anti : StrictAntiOn scaled (Set.Ici peak) := by
    intro i hi j hj h
    have b : Band peak j := by
      intro n hn _
      by_cases small : n < 100000
      · exact finite n (Nat.zero_le _) small
      · simpa [Turn,not_lt.mpr hn] using tail n (le_of_not_gt small)
    exact decreasing b ⟨hi,h.le⟩ ⟨hj,le_rfl⟩ h
  refine ⟨rising,anti,?_⟩
  intro i hi
  rcases lt_or_gt_of_ne hi with l | l
  · exact rising l.le (le_refl peak) l
  · exact anti (le_refl peak) l.le l


-- The external interval argument starts from this decimal enclosure.
-- Coordinates follow XorOrbit's sign convention for the exact run.
def DecimalBox (x : ℝ) (k : ℤ) := (k:ℝ) ≤ x * 10^13 ∧ x * 10^13 ≤ k + 1

private theorem decimal {x : ℝ} {a : XorGrid.I} (e : XorGrid.Enc P a x) (k : ℤ)
    (h : k * XorGrid.scale P ≤ a.1 * 10^13 ∧
      a.2 * 10^13 ≤ (k + 1) * XorGrid.scale P) : DecimalBox x k := by
  have l : (k:ℝ) * XorGrid.scale P ≤ a.1 * (10:ℝ)^13 := by exact_mod_cast h.1
  have u : (a.2:ℝ) * 10^13 ≤ ((k:ℝ)+1) * XorGrid.scale P := by exact_mod_cast h.2
  have r := mul_le_mul_of_nonneg_right e.2 (by norm_num : (0:ℝ) ≤ 10^13)
  have s := mul_le_mul_of_nonneg_right e.1 (by norm_num : (0:ℝ) ≤ 10^13)
  rw [mul_right_comm x] at r s
  exact ⟨le_of_mul_le_mul_right (l.trans s) (XorGrid.pos P),
    le_of_mul_le_mul_right (r.trans u) (XorGrid.pos P)⟩

theorem restart :
    let p := XorOrbit.orbit 100000
    DecimalBox (-p.d) (-92476427524229) ∧ DecimalBox (-p.w) (-90864186344896) ∧
    DecimalBox p.b 36636982509855 ∧ DecimalBox (-p.v) (-194871868759386) ∧
    DecimalBox p.c 139648294710782 := by
  have h := XorHundredThousand.enclosed 100000
  rw [XorHundredThousand.linked,← XorOrbit.exact_run] at h
  obtain ⟨d,w,b,v,c⟩ := h
  exact ⟨decimal (d 0) _ (by decide +kernel), decimal (w 0) _ (by decide +kernel),
    decimal b _ (by decide +kernel),decimal v _ (by decide +kernel),decimal c _ (by decide +kernel)⟩

end GeneralizedIntervalArithmetic.XorPeak
