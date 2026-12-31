import XorDrift

namespace GeneralizedIntervalArithmetic.XorTracking
open XorDrift XorScaled XorGrowth XorTightRate
open Filter Topology
noncomputable section

-- We do not assume bounds on the rescaled errors. Compactify the
-- three coordinates together and retain the reciprocal normalization.
def factor (a b c : SeqR) (n : ℕ) := (1+|a n|+|b n|+|c n|)⁻¹
def size (a b c : SeqR) (n : ℕ) := 99*a n^2+88*b n^2+36*c n^2

variable {a b c : SeqR}

private theorem extract {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (a b c : SeqR) :
    ∃ (i : ℕ → ℕ) (r x y z : ℝ), Tendsto i atTop atTop ∧
      Lim (fun k => factor a b c (j (i k))) r ∧
      Lim (fun k => factor a b c (j (i k))*a (j (i k))) x ∧
      Lim (fun k => factor a b c (j (i k))*b (j (i k))) y ∧
      Lim (fun k => factor a b c (j (i k))*c (j (i k))) z := by
  let p (n : ℕ) : Fin 4 → ℝ :=
    let t := factor a b c n
    ![t,t*a n,t*b n,t*c n]
  have box : ∀ᶠ n in atTop, p (j n) ∈ Set.Icc (fun _ => -1) (fun _ => 1) := by
    refine hj.eventually (p := fun n => p n ∈ Set.Icc (fun _ => -1) (fun _ => 1)) (Eventually.of_forall fun n => ?_)
    have h (l : Fin 4) : |p n l| ≤ 1 := by
      have hp : 0 < 1+|a n|+|b n|+|c n| := by positivity
      fin_cases l <;> simp [p,factor,abs_inv,abs_div,abs_mul,abs_of_pos hp,inv_mul_eq_div,
        div_le_iff₀ hp,inv_le_one₀ hp] <;> linarith [abs_nonneg (a n),abs_nonneg (b n),abs_nonneg (c n)]
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  obtain ⟨q,_,i,hi,h⟩ := isCompact_Icc.tendsto_subseq' box.frequently
  have u := tendsto_pi_nhds.mp h
  exact ⟨i,q 0,q 1,q 2,q 3,hi.tendsto_atTop,u 0,u 1,u 2,u 3⟩

abbrev Along (j : ℕ → ℕ) (r f : SeqR) (x : ℝ) :=
  Lim (fun n => r n*f (j n)) x

private theorem advance {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {r : SeqR} {x dx : ℝ}
    (h : Along j r a x) (hd : Along j r (D a) dx) :
    Lim (fun n => r n*a (j n+1)) x := by
  refine adjust (h.add (hd.div_atTop (time_top.comp hj))) (by ring) fun n => ?_
  simp only [Function.comp_apply,D]
  have := time_pos (j n)
  field_simp
  ring

-- The quadratic form in the derivative is the squared norm of the
-- three output parameter increments, with both direct weights counted.
theorem stable (h : ∀ {j : ℕ → ℕ}, Tendsto j atTop atTop →
    ∀ {r : SeqR} {w x y z : ℝ}, Lim r w → Along j r a x → Along j r b y → Along j r c z →
    Along j r (D a) (-4*(2*x-2*y+z)) ∧ Along j r (D b) (-9*(-x+3*y-2*z)) ∧
    Along j r (D c) (-11*(x-4*y+3*z))) :
    Lim a 0 ∧ Lim b 0 ∧ Lim c 0 := by
  have below (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, size a b c n < ε := by
    have uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        ε ≤ size a b c (n+1) → D (size a b c) n ≤ -δ := by
      by_contra bad
      have fail (k : ℕ) : ∃ n ≥ k, ¬(ε ≤ size a b c (n+1) → D (size a b c) n ≤ -(1/time k)) :=
        frequently_atTop.mp (not_eventually.mp fun u => bad ⟨_,one_div_pos.mpr (time_pos k),u⟩) k
      choose p hp hz using fail
      have ht : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
      obtain ⟨i,w,x,y,z,hi,hw,hx,hy,hz'⟩ := extract ht a b c
      let j := fun n => p (i n)
      let r := fun n => factor a b c (j n)
      have hj : Tendsto j atTop atTop := ht.comp hi
      change Lim r w at hw
      obtain ⟨dx,dy,dz⟩ := h hj hw hx hy hz'
      have ax := advance hj hx dx
      have ay := advance hj hy dy
      have az := advance hj hz' dz
      have hi₁ (n : ℕ) : ε ≤ size a b c (j n+1) := (Classical.not_imp.mp (hz (i n))).1
      have hi₂ (n : ℕ) : -(1/time (i n)) ≤ D (size a b c) (j n) :=
        (lt_of_not_ge (Classical.not_imp.mp (hz (i n))).2).le
      have s₁ := (((ax.pow 2).const_mul 99).add ((ay.pow 2).const_mul 88)).add ((az.pow 2).const_mul 36)
      have e₁ : w^2*ε ≤ 99*x^2+88*y^2+36*z^2 := by
        refine le_of_tendsto_of_tendsto ((hw.pow 2).mul_const ε) s₁ (Eventually.of_forall fun n => ?_)
        have l := mul_le_mul_of_nonneg_left (hi₁ n) (sq_nonneg (r n))
        unfold size at l
        linear_combination l
      have s₂ := (((dx.mul (ax.add hx)).const_mul 99).add
        ((dy.mul (ay.add hy)).const_mul 88)).add ((dz.mul (az.add hz')).const_mul 36)
      have neg : Lim (fun n => -(1/time (i n))) 0 := by
        simpa using ((const 1).div_atTop (time_top.comp hi)).neg
      have e₂ := le_of_tendsto_of_tendsto ((hw.pow 2).mul neg) s₂ (Eventually.of_forall
        fun n => by
          have l := mul_le_mul_of_nonneg_left (hi₂ n) (sq_nonneg (r n))
          simp only [D,size] at l ⊢
          linear_combination l)
      have zero : x^2+(-x+2*y-z)^2+2*(z-y)^2 ≤ 0 := by linarith only [e₂]
      have ex : x = 0 := by nlinarith [sq_nonneg (-x+2*y-z),sq_nonneg (z-y)]
      have ez : z = y := by nlinarith [sq_nonneg (-x+2*y-z)]
      have ey : y = 0 := by rw [ex,ez] at zero; nlinarith
      have ew : w = 0 := by
        rw [ex,ez,ey] at e₁
        apply Classical.byContradiction; intro hn
        linarith [mul_pos (sq_pos_of_ne_zero hn) he]
      have un := ((hw.add hx.abs).add hy.abs).add hz'.abs
      rw [ex,ez,ey,ew] at un
      norm_num at un
      have eq : Lim (fun _ => 1) 0 := by
        refine un.congr' (Eventually.of_forall fun n => ?_)
        change r n + |r n*a (j n)| + |r n*b (j n)| + |r n*c (j n)| = 1
        have rp : 0 < r n := by unfold r factor; positivity
        simp only [abs_mul,abs_of_pos rp]
        unfold r factor
        have : 0 < 1+|a (j n)|+|b (j n)|+|c (j n)| := by positivity
        field_simp
      exact one_ne_zero (tendsto_nhds_unique (const _) eq)
    obtain ⟨δ,hd,hδ⟩ := uniform
    have k := XorDrift.reject (f := fun n => size a b c n-ε) (w := fun _ => 1) s_top
      (Eventually.of_forall fun _ => zero_lt_one) (by simpa using logs : Lim (fun n => 1*D s n) 1)
      hd (by
        filter_upwards [hδ] with n hn he'
        have l := hn (sub_nonneg.mp he')
        simp only [D] at l ⊢
        linarith only [l])
    exact k.mono fun _ hn => sub_neg.mp hn
  have small (f : SeqR) (hl : ∀ n, f n ^ 2 ≤ size a b c n) : Lim f 0 := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [below _ (pow_pos he 2)] with n hn
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> nlinarith [hl n]
  exact ⟨small a (by intro n; unfold size; nlinarith [sq_nonneg (b n),sq_nonneg (c n)]),
    small b (by intro n; unfold size; nlinarith [sq_nonneg (a n),sq_nonneg (c n)]),
    small c (by intro n; unfold size; nlinarith [sq_nonneg (a n),sq_nonneg (b n)])⟩

end
end GeneralizedIntervalArithmetic.XorTracking
