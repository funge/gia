import GradientInteriorProgram
import GradientBox

namespace GeneralizedIntervalArithmetic.GradientInterior
open GradientBox GradientLine

theorem shiftedUnits_eq (w : Binary64.Word) : shiftedUnits w = Binary64.units w := by
  simp only [shiftedUnits, Binary64.units, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow,
    Nat.cast_ofNat]

noncomputable def Form.atParam (a : Form) (t : ℝ) : ℝ := a.start + t * a.delta

/-- For the integer model, the selected parameter is strictly interior,
crosses the requested threshold and minimizes or maximizes the product.
The actual certificate separately checks the directed sample. -/
theorem vertex_sound {a b : Form} {lower : Bool} {threshold num den : Int}
    (hr : vertex a b lower threshold = some (num,den)) :
    let t := (num : ℝ) / den
    let f := fun u => a.atParam u * b.atParam u
    0 < den ∧ t ∈ Set.Ioo (0:ℝ) 1 ∧
      (if lower then f t ≤ threshold ∧ ∀ u, f t ≤ f u
       else (threshold : ℝ) ≤ f t ∧ ∀ u, f u ≤ f t) := by
  let A := a.delta * b.delta
  let B := a.start*b.delta + b.start*a.delta
  have key : 0 < num ∧ num < den ∧ 2*A*num = -B*den ∧
      (if lower then 0 < A ∧ 2*den*(a.start*b.start-threshold) + B*num ≤ 0
       else A < 0 ∧ 0 ≤ 2*den*(a.start*b.start-threshold) + B*num) := by
    cases lower <;> simp only [vertex, Bool.false_eq_true, if_false, if_true] at hr ⊢
    all_goals
      split at hr <;> try contradiction
      rename_i test
      cases Option.some.inj hr
      refine ⟨test.1,test.2.1,?_,test.2.2⟩
      unfold A B
      ring
  intro t f
  obtain ⟨hn,hnd,he,h⟩ := key
  have hd := hn.trans hnd
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  have eq : 2*(A:ℝ)*t = -B := by
    unfold t
    rw [← mul_div_assoc, div_eq_iff hd'.ne']
    exact_mod_cast he
  have diff (u : ℝ) : f u - f t = (A:ℝ)*(u-t)^2 := by
    dsimp [f,Form.atParam,A,B] at eq ⊢
    push_cast at eq ⊢
    linear_combination (u-t) * eq
  have value : 2*(den:ℝ)*(f t-threshold) =
      2*den*((a.start:ℝ)*b.start-threshold) + (B:ℝ)*num := by
    have ht : (den:ℝ)*t = num := mul_div_cancel₀ _ hd'.ne'
    dsimp [f,Form.atParam,A,B] at eq ⊢
    push_cast at eq ⊢
    linear_combination (den:ℝ)*t * eq + ((a.start:ℝ)*b.delta + (b.start:ℝ)*a.delta) * ht
  refine ⟨hd,⟨div_pos (by exact_mod_cast hn) hd', (div_lt_one hd').mpr (by exact_mod_cast hnd)⟩,?_⟩
  split at h <;> rename_i hl <;> simp only [hl,if_true,if_false]
  · have hv : 2*(den:ℝ)*(f t-threshold) ≤ 0 := by rw [value]; exact_mod_cast h.2
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right hv (by positivity)),fun u =>
      sub_nonneg.mp ((diff u).symm ▸ mul_nonneg (by exact_mod_cast h.1.le) (sq_nonneg _))⟩
  · have hv : 0 ≤ 2*(den:ℝ)*(f t-threshold) := by rw [value]; exact_mod_cast h.2
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hv (by positivity)),fun u =>
      sub_nonpos.mp ((diff u).symm ▸ mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast h.1.le) (sq_nonneg _))⟩

theorem suggest_limit {F : Type} {n h k : ℕ} (m : Model n h k) (units : F → Int)
    (word : Binary64.Word → F) (hint : Vector Influence n) (tol : F)
    (X : Box F n) (G : Table F (Coord n h k)) :
    (suggest m units word hint tol X G).length ≤ 2 := by
  simp only [suggest, Id.run]
  split <;> try exact Nat.zero_le _
  split <;> try exact Nat.zero_le _
  simp only [Bind.bind, Pure.pure]
  apply le_trans (List.length_filterMap_le _ _)
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

end GeneralizedIntervalArithmetic.GradientInterior
