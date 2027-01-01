import XorTailCoordinates

namespace GeneralizedIntervalArithmetic.XorTail
open XorPeak
noncomputable section

-- A strip at each end suffices even for a discrete step. In between,
-- the largest possible jump cannot cross either strip.
theorem strip {a b x x' h d : ℝ} (hx : x ∈ Set.Icc a b)
    (hh : h ∈ Set.Icc (0:ℝ) (1/1000)) (eq : x'=x+h*d)
    (hd : |d| ≤ 200) (lo : x ≤ a+1/4 → 0 ≤ d) (hi : b-1/4 ≤ x → d ≤ 0) :
    x' ∈ Set.Icc a b := by
  have m := mul_le_mul_of_nonneg_left hd hh.1
  have n := mul_le_mul_of_nonneg_right hh.2 (by norm_num : (0:ℝ) ≤ 200)
  have bound : |h*d| ≤ 1/5 := by rw [abs_mul,abs_of_nonneg hh.1]; linarith
  rw [eq]
  constructor
  · rcases le_or_gt x (a+1/4) with l|l
    · exact hx.1.trans (le_add_of_nonneg_right (mul_nonneg hh.1 (lo l)))
    · linarith [(abs_le.mp bound).1]
  · rcases le_or_gt (b-1/4) x with l|l
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh.1 (hi l))).trans hx.2
    · linarith [(abs_le.mp bound).2]

theorem axis {a b x x' h F c d : ℝ}
    (hx : x ∈ Set.Icc a b) (hh : h ∈ Set.Icc (0:ℝ) (1/1000))
    (hf : F ∈ Set.Icc (1:ℝ) (101/100)) (hc : |c| ≤ 1)
    (eq : x'=x+h*(F*d+c)) (hd : |d| ≤ 100)
    (lo : x ≤ a+1/4 → 1 ≤ d) (hi : b-1/4 ≤ x → d ≤ -1) :
    x' ∈ Set.Icc a b := by
  have pos : 0 ≤ F := by linarith [hf.1]
  apply strip hx hh eq
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg pos]
    linarith [mul_le_mul_of_nonneg_left hd pos,hf.2]
  · intro l
    linarith [mul_le_mul_of_nonneg_left (lo l) pos,hf.1,(abs_le.mp hc).1]
  · intro l
    linarith [mul_le_mul_of_nonneg_left (hi l) pos,hf.1,(abs_le.mp hc).2]

theorem slow {v x h V F L L' d : ℝ} (hv : 250 ≤ v) (vx : v*x=1)
    (hh : h ∈ Set.Icc (0:ℝ) (1/1000)) (hf : 1 ≤ F) (rate : V ≤ 3)
    (floor : 1000*x^2 ≤ L) (ceiling : v*L ≤ 6)
    (dl : d+4*L ∈ Set.Icc (280*x^2) (625*x^2))
    (move : L'=L+h*x*d) (ratio : v*F=v+h*V)
    (grow : 1+39/10*h*x ≤ F^2) :
    (L-4*h*(x*L) ≤ L' ∧ L' ≤ L-3*h*(x*L)) ∧
    0 < L' ∧ v*F*L' ≤ 6 ∧ 1000 ≤ (v*F)^2*L' := by
  have pos : 0 < v := by linarith
  have xp : 0 < x := pos_of_mul_pos_right (by rw [vx]; norm_num : 0 < v*x) pos.le
  have xs : x ≤ 1/250 := by linarith [mul_le_mul_of_nonneg_right hv xp.le]
  have hl : 0 < L := by nlinarith [sq_pos_of_pos xp]
  have m := mul_nonneg hh.1 xp.le
  have drift : L-4*h*(x*L) ≤ L' ∧ L' ≤ L-3*h*(x*L) := by
    have db : -4*L ≤ d ∧ d ≤ -3*L := by constructor <;> linarith [dl.1,dl.2,sq_nonneg x]
    constructor <;> linarith [mul_le_mul_of_nonneg_left db.1 m,mul_le_mul_of_nonneg_left db.2 m]
  have hs : h*x ≤ 1/10000 := by
    linarith [mul_le_mul hh.2 xs xp.le (by norm_num : (0:ℝ) ≤ 1/1000)]
  have lp : 0 < L' := by linarith [drift.1,mul_le_mul_of_nonneg_right hs hl.le]
  have fp : 0 < F := by linarith
  refine ⟨drift,lp,?_,?_⟩
  · have rel : v*F*L' = v*L+h*(V*L+F*d) := by
      rw [move]; linear_combination L*ratio+h*F*d*vx
    have sign : V*L+F*d ≤ 0 := by
      have hd : d ≤ -3*L := by linarith [dl.2,sq_nonneg x]
      linarith [mul_le_mul_of_nonneg_right rate hl.le,mul_le_mul_of_nonneg_left hd fp.le,
        mul_le_mul_of_nonneg_right hf hl.le]
    linarith [mul_nonpos_of_nonneg_of_nonpos hh.1 sign]
  · have fl : 1000 ≤ v^2*L := by
      have t := mul_le_mul_of_nonneg_left floor (sq_nonneg v)
      linarith [show v^2*x^2=1 by rw [← mul_pow,vx,one_pow]]
    have dv : L-4*h*x*L+280*h*x*x^2 ≤ L' := by
      linarith [mul_le_mul_of_nonneg_left dl.1 m]
    have dz : v^2*L-4*h*x*(v^2*L)+280*h*x ≤ v^2*L' := by
      have t := mul_le_mul_of_nonneg_left dv (sq_nonneg v)
      linarith [show h*x*v^2*x^2=h*x by
        rw [mul_assoc,← mul_pow,vx,one_pow,mul_one]]
    have rem : 1000 ≤ v^2*L' + 39/10*h*x*(v^2*L') := by
      by_cases u : v^2*L ≤ 1020
      · have w : 999 ≤ v^2*L' := by
          linarith [mul_le_mul_of_nonneg_left u m]
        linarith [mul_le_mul_of_nonneg_left u m,mul_le_mul_of_nonneg_left w m]
      · linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ v^2*L by positivity),
          mul_nonneg m (show 0 ≤ v^2*L' by positivity)]
    linarith [mul_le_mul_of_nonneg_right grow (show 0 ≤ v^2*L' by positivity)]

theorem fast {k k' x f R h d : ℝ} (hk : k ∈ Set.Icc (0:ℝ) 90)
    (hx : x ∈ Set.Icc (0:ℝ) (1/250)) (hh : h ∈ Set.Icc (0:ℝ) (1/1000))
    (hf : f ∈ Set.Icc (1:ℝ) (101/100)) (hr : R ∈ Set.Icc (399/100:ℝ) (401/100))
    (move : k'=k+h*(x*(f*d+R*k))) (hd : |d| ≤ 2000)
    (lo : k ≤ 2 → 1000 ≤ d) (hi : 88 ≤ k → d ≤ -1000) :
    k' ∈ Set.Icc (0:ℝ) 90 := by
  have fp : 0 ≤ f := by linarith [hf.1]
  have rp : 0 ≤ R := by linarith [hr.1]
  have rl := mul_nonneg rp hk.1
  have ru := mul_le_mul hr.2 hk.2 hk.1 (by norm_num : (0:ℝ) ≤ 401/100)
  apply strip hk hh move
  · rw [abs_mul,abs_of_nonneg hx.1]
    have b : |f*d+R*k| ≤ 2500 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg fp,abs_of_nonneg rl]
      linarith [mul_le_mul_of_nonneg_left hd fp,hf.2]
    linarith [mul_le_mul_of_nonneg_left b hx.1,hx.2]
  · intro h
    apply mul_nonneg hx.1
    linarith [mul_le_mul_of_nonneg_left (lo (by linarith)) fp]
  · intro h
    apply mul_nonpos_of_nonneg_of_nonpos hx.1
    linarith [mul_le_mul_of_nonneg_left (hi (by linarith)) fp,hf.1]

end
end GeneralizedIntervalArithmetic.XorTail
