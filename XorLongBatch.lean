import XorLongSigmoid
import XorGridStep

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid
open SigmoidXorBatch (X Y θ)
open SigmoidXorStep (L)
open SigmoidBatch (grad)
open SigmoidBackprop (Params)

variable {p : ℕ} {m : Five I} {q : Params ℝ 2 1}

theorem batch (h : Covers p m q) :
    Enc p (evalBatch p m).1 (L q) ∧ Covers p (evalBatch p m).2 (grad .sum X Y q) :=
  batchWith_sound (act p) act_sound h

theorem update (h : Covers p m q) :
    Covers p (exactNext m (evalBatch p m).2) (SigmoidStep.step (1/2) .sum X Y q) := by
  obtain ⟨d,w,b,v,c⟩ := (batch h).2
  obtain ⟨hd,hw,hb,hv,hc⟩ := h
  exact ⟨fun i => minus (hd i) (halve (d i)),fun i => minus (hw i) (halve (w i)),
    minus hb (halve b),minus hv (halve v),minus hc (halve c)⟩

theorem initial : Covers P init.1 θ := by
  have eq : θ = ((fun _ => ((-42/10:ℚ):ℝ)),(fun _ _ => ((-64/10:ℚ):ℝ)),
      (fun _ => ((22/10:ℚ):ℝ)),(fun _ => ((-94/10:ℚ):ℝ)),((63/10:ℚ):ℝ)) := rfl
  rw [eq]
  change Covers P (XorGrid.initial P) _
  norm_num [Covers,XorGrid.initial,P,Enc,scale]

-- Reduce the precision only for the reported losses, never for the
-- parameters carried into the next step.
theorem shrink_sound {a : I} {x : ℝ} (h : Enc P a x) : Enc Q (shrink a) x := by
  have eq : (scale P:ℝ) = (scale Q:ℝ)*scale (P-Q) := by
    rw [← Nat.cast_mul]
    unfold scale
    rw [← pow_add, Nat.add_sub_of_le (show Q ≤ P by decide)]
  have hv (z : ℤ) : val Q (rnd false z (scale (P-Q))) ≤ val P z ∧
      val P z ≤ val Q (rnd true z (scale (P-Q))) := by
    unfold val
    rw [eq,mul_comm (scale Q:ℝ),← div_div]
    exact ⟨rounding Q false z _,rounding Q true z _⟩
  obtain ⟨l,r⟩ := ends h
  exact ⟨(div_le_iff₀ (pos Q)).mp ((hv _).1.trans l),
    (le_div_iff₀ (pos Q)).mp (r.trans (hv _).2)⟩

-- This is an exact implementation change on every input word,
-- including signed zeros and rejected words.
theorem units_eq : units = Binary64.units := by
  funext w
  simp [units,Binary64.units]

theorem coord_eq : coord = XorGrid.coord := by
  funext p w
  simp only [coord,XorGrid.coord,units_eq]

theorem onGrid_eq : onGrid = XorGrid.onGrid := by
  funext p w
  simp only [onGrid,XorGrid.onGrid,units_eq,coord_eq]
  rfl

theorem trace_eq : trace = XorGrid.trace := by
  funext p w g
  simp only [trace,XorGrid.trace,coord_eq]

private theorem cell_eq : cell = XorGrid.cell := by
  funext p x w ties
  simp only [cell,XorGrid.cell,units_eq]
  rfl

private theorem half_eq : exactHalf = XorGrid.exactHalf := by
  funext g h
  simp only [exactHalf,XorGrid.exactHalf,units_eq]
  rfl

theorem valid_eq : valid = XorGrid.valid := by
  funext p w g
  simp only [valid,XorGrid.valid,trace_eq,onGrid_eq,cell_eq,half_eq,coord_eq]

theorem tight_eq : tight = XorGrid.tight := by
  let test := fun (f : Word → Option ℤ) (p : ℕ) (x : I) =>
    let a := pair p x
    match f a.1,f a.2 with
    | some l,some h => decide (l * scale p < x.1 * U ∧ x.2 * U < h * scale p)
    | _,_ => false
  exact congrArg test units_eq

theorem losses_eq : losses = XorGrid.losses := by
  funext p a b
  simp only [losses,XorGrid.losses,tight_eq]

end GeneralizedIntervalArithmetic.XorFast
