import GradientSubtreeBounds

namespace GeneralizedIntervalArithmetic.GradientSubtree
open GradientRational GradientClip GradientBox GradientInterior
open GradientBoundary (Pattern first second signed planes)
open GradientLine (Coord)
open GradientOptimal (scale)
open GradientWidth (Inside)

variable {n h k r : ℕ} {I : Box Int n} {m : Model n h k} {s : Pattern h k}
  {fs : List (GradientWitness.Factor n)}
  {A B C D : QInterval} {v : ℝ}

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

private def End (A : QInterval) (x : ℝ) := x = A.lo ∨ x = A.hi

private theorem End.mem (e : End A v) : A.Contains v := by
  have h : (A.lo : ℝ) ≤ A.hi := Rat.cast_le.mpr A.ordered
  rcases e with rfl | rfl
  · exact ⟨le_rfl,h⟩
  exact ⟨h,le_rfl⟩

private theorem keep (h : Inside A B) (hv : A.Contains v) : B.Contains v :=
  ⟨(Rat.cast_le.mpr h.1).trans hv.1,hv.2.trans (Rat.cast_le.mpr h.2)⟩

private theorem from_ends (h : ∀ x, End A x → B.Contains x) : Inside A B :=
  ⟨Rat.cast_le.mp (h _ (.inl rfl)).1,Rat.cast_le.mp (h _ (.inr rfl)).2⟩

private theorem product_inside (h : ∀ x, End A x → ∀ y, End B y → C.Contains (x*y)) :
    Inside (A.mul B) C := by
  have ll := h _ (.inl rfl) _ (.inl rfl)
  have lu := h _ (.inl rfl) _ (.inr rfl)
  have ul := h _ (.inr rfl) _ (.inl rfl)
  have uu := h _ (.inr rfl) _ (.inr rfl)
  simp only [QInterval.Contains,← Rat.cast_mul,Rat.cast_le] at ll lu ul uu
  exact ⟨le_min (le_min ll.1 lu.1) (le_min ul.1 uu.1),
    max_le (max_le ll.2 lu.2) (max_le ul.2 uu.2)⟩

private theorem product_mono (h : Inside A C) (g : Inside B D) :
    Inside (A.mul B) (C.mul D) :=
  product_inside fun _ x _ y => mul_encloses (keep h x.mem) (keep g y.mem)

private theorem self_inside (a : QInterval) : Inside a a := ⟨le_rfl,le_rfl⟩

private theorem term_ends (w : Int) (a : QInterval) :
    (∃ x, a.Contains x ∧ (w:ℝ)*x = ((fixed w).mul a).lo) ∧
    (∃ x, a.Contains x ∧ (w:ℝ)*x = ((fixed w).mul a).hi) := by
  have l : a.Contains (a.lo : ℝ) := End.mem (.inl rfl)
  have u : a.Contains (a.hi : ℝ) := End.mem (.inr rfl)
  simp only [fixed,QInterval.point,QInterval.mul,min_self,max_self,Rat.cast_min,
    Rat.cast_max,Rat.cast_mul,Rat.cast_intCast]
  rcases le_total ((w:ℝ)*a.lo) ((w:ℝ)*a.hi) with h | h
  · exact ⟨⟨_,l,(min_eq_left h).symm⟩,⟨_,u,(max_eq_right h).symm⟩⟩
  exact ⟨⟨_,u,(min_eq_right h).symm⟩,⟨_,l,(max_eq_left h).symm⟩⟩

/-- Independent linear interval arithmetic can realize both endpoints
by choosing each term separately. -/
private theorem weighted_end (w : Fin r → Int) (c : Int) (a : Fin r → QInterval)
    (e : End (weighted w c a) v) :
    ∃ x : Fin r → ℝ, (∀ i, (a i).Contains (x i)) ∧ (∑ i, (w i:ℝ)*x i) + c = v := by
  rcases e with rfl | rfl
  · choose x hx he using fun i => (term_ends (w i) (a i)).1
    exact ⟨x,hx,by simp only [weighted,get,he,Rat.cast_add,Rat.cast_sum,Rat.cast_intCast]⟩
  choose x hx he using fun i => (term_ends (w i) (a i)).2
  exact ⟨x,hx,by simp only [weighted,get,he,Rat.cast_add,Rat.cast_sum,Rat.cast_intCast]⟩

private theorem weighted_values (w : Fin r → Int) (c : Int) {a : Fin r → QInterval}
    {x : Fin r → ℝ} (h : ∀ i, (a i).Contains (x i)) :
    (weighted w c a).Contains ((∑ i, (w i:ℝ)*x i) + c) := by
  have hm (i) := mul_encloses (show (fixed (w i)).Contains (w i) by
    simp [fixed,QInterval.point,QInterval.Contains]) (h i)
  simp only [weighted,get,QInterval.Contains,Rat.cast_add,Rat.cast_sum,Rat.cast_intCast]
  exact ⟨add_le_add_right (Finset.sum_le_sum fun i _ => (hm i).1) _,
    add_le_add_right (Finset.sum_le_sum fun i _ => (hm i).2) _⟩

private theorem extent_closed (hi : low I ≤ high I) (hn : (region I fs).Nonempty)
    (a : GradientWitness.Factor n) (e : End (extent a (points I fs)) v) :
    ∃ x ∈ closure (region I fs), val a x = v := by
  rcases e with rfl | rfl
  · exact (extent_exact hi hn a).lower
  exact (extent_exact hi hn a).upper

/-- The extremizing input for the affine part is shared. An independent
interval sum can reproduce its contributions plus each remainder. -/
private theorem combine_inside (hi : low I ≤ high I) (hn : (region I fs).Nonempty)
    (w : Fin r → Int) (c : Int) {f : Fin r → Shared n} {a : Fin r → QInterval}
    (h : ∀ i, Inside ((f i).bounds (points I fs)) (a i)) :
    Inside ((combine w c f).bounds (points I fs)) (weighted w c a) := by
  let g := combine w c f
  have aux (x : ℝ) (hx : End (extent g.part (points I fs)) x) (y : ℝ) (hy : End g.rest y) :
      (weighted w c a).Contains (x+y) := by
    obtain ⟨p,hp,rfl⟩ := extent_closed hi hn _ hx
    obtain ⟨z,hz,rfl⟩ := weighted_end w 0 (fun i => (f i).rest) hy
    have hv (i) := keep (h i)
      (add_encloses ((extent_exact hi hn (f i).part).encloses p hp) (hz i))
    convert weighted_values w c hv using 1
    simp only [g,combine,linear_val,Int.cast_zero,add_zero,mul_add,Finset.sum_add_distrib]
    ring
  apply from_ends
  rintro _ (rfl | rfl) <;> simp only [Shared.bounds,QInterval.add,Rat.cast_add]
  · exact aux _ (.inl rfl) _ (.inl rfl)
  exact aux _ (.inr rfl) _ (.inr rfl)

private theorem relu_inside (hi : low I ≤ high I) (hn : (region I fs).Nonempty)
    (f : Shared n) (h : Inside (f.bounds (points I fs)) A) :
    Inside ((rectify (f.bounds (points I fs)) f).bounds (points I fs)) (A.maximum (fixed 0)) := by
  let z := f.bounds (points I fs)
  have hz : Inside (z.maximum (fixed 0)) (A.maximum (fixed 0)) :=
    ⟨max_le_max h.1 le_rfl,max_le_max h.2 le_rfl⟩
  have zero : extent (constant 0) (points I fs) = fixed 0 := by
    obtain ⟨_,⟨_,_,l⟩,⟨_,_,u⟩⟩ := extent_exact hi hn (constant 0)
    simp only [const_val,Int.cast_zero,eq_comm (a := (0:ℝ)),Rat.cast_eq_zero] at l u
    generalize extent (constant 0) (points I fs) = t at *
    cases t
    simp_all [fixed,QInterval.point]
  have eq (r : QInterval) : (Shared.mk (constant (n := n) 0) r).bounds (points I fs) = r := by
    simp [Shared.bounds,zero,QInterval.add,fixed,QInterval.point]
  change Inside ((rectify z f).bounds _) _
  unfold rectify
  split
  · rename_i hu
    unfold pureForm
    rw [eq]
    simpa [QInterval.maximum,fixed,QInterval.point,hu,z.ordered.trans hu] using hz
  split
  · rename_i hl
    simpa [QInterval.maximum,fixed,QInterval.point,hl,hl.trans z.ordered,z] using hz
  rw [eq]
  exact hz

/-- The affine pass refines the independent second preactivations
and residual even before either activation mask is complete. -/
theorem sharedForward_inside (hi : low I ≤ high I) (hn : (region I fs).Nonempty)
    (m : Model n h k) :
    let ps := points I fs
    let z := Vector.ofFn fun j => extent (first m j) ps
    let a := Vector.ofFn fun j : Fin h => z[j].maximum (fixed 0)
    let u := Vector.ofFn fun l => weighted (m.U l) (m.d l*scale^2) fun j => a[j]
    let v := sharedForward m ps z
    (∀ l : Fin k, Inside v.1[l] u[l]) ∧
      Inside v.2 (weighted m.v (m.offset*scale^3) fun l => u[l].maximum (fixed 0)) := by
  intro ps z a u v
  have ha (j : Fin h) : Inside ((firstForms m z)[j].bounds ps) a[j] := by
    have hz : (pureForm (first m j)).bounds ps = z[j] := by
      simp [z,get,pureForm,Shared.bounds,fixed,QInterval.add,QInterval.point]
    simp only [a,firstForms,get,← hz]
    exact relu_inside hi hn _ (self_inside _)
  have hu (l : Fin k) : Inside ((secondForms m z)[l].bounds ps) u[l] := by
    simp only [secondForms,u,get]
    exact combine_inside hi hn _ _ ha
  simp only [v,sharedForward,sharedData,get]
  exact ⟨hu,combine_inside hi hn _ _ (fun l => relu_inside hi hn _ (hu l))⟩

private theorem mask_mono (h : Inside A B) (g : Inside C D)
    (hv : A.Contains v) (ne : v ≠ 0) : Inside (masked A C) (masked B D) := by
  unfold masked
  by_cases neg : B.hi ≤ 0
  · rw [if_pos neg,if_pos (h.2.trans neg)]
    exact self_inside _
  rw [if_neg neg]
  split
  · rename_i n
    split
    · rename_i p
      have l : 0 ≤ v := (Rat.cast_nonneg.mpr (p.trans h.1)).trans hv.1
      exact (ne (le_antisymm (hv.2.trans (Rat.cast_nonpos.mpr n)) l)).elim
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  split
  · split
    · exact g
    exact ⟨(min_le_right _ _).trans g.1,g.2.trans (le_max_right _ _)⟩
  rename_i nonpos
  rw [if_neg (fun p => nonpos (p.trans h.1))]
  exact ⟨min_le_min le_rfl g.1,max_le_max le_rfl g.2⟩

private theorem mask_factor (z a e : QInterval) :
    Inside ((masked z a).mul e) (masked z (a.mul e)) := by
  unfold masked
  split
  · simp [Inside,fixed,QInterval.point,QInterval.mul]
  split
  · exact self_inside _
  apply product_inside
  intro x hx y hy
  have alt : End (fixed 0) x ∨ End a x := by
    rcases hx with rfl | rfl
    · rcases min_choice (fixed 0).lo a.lo with h | h <;> simp only [QInterval.hull,h]
      · exact .inl (.inl rfl)
      exact .inr (.inl rfl)
    rcases max_choice (fixed 0).hi a.hi with h | h <;> simp only [QInterval.hull,h]
    · exact .inl (.inr rfl)
    exact .inr (.inr rfl)
  apply hull_encloses
  rcases alt with hz | ha
  · left
    rcases hz with rfl | rfl <;> simp [fixed,QInterval.point,QInterval.Contains]
  exact .inr (mul_encloses ha.mem hy.mem)

private theorem delta_inside {u w : Vector QInterval k}
    (hu : ∀ l : Fin k, Inside u[l] w[l]) (he : Inside A B)
    (nz : ∀ l : Fin k, ∃ v, u[l].Contains v ∧ v ≠ 0) (j : Fin h) :
    Inside (sharedDelta m u A j)
      (weighted (fun l => m.U l j) 0 (fun l => masked w[l] ((fixed (m.v l)).mul B))) := by
  apply product_inside
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := weighted_end (fun l => m.U l j) 0 _ hx
  have aux (l : Fin k) : (masked w[l] ((fixed (m.v l)).mul B)).Contains (z l * y) := by
    obtain ⟨_,hv,ne⟩ := nz l
    exact keep (mask_mono (hu l) (product_mono (self_inside _) he) hv ne)
      (keep (mask_factor _ _ _) (mul_encloses (hz l) hy.mem))
  simpa only [Int.cast_zero,add_zero,Finset.sum_mul,mul_assoc] using
    weighted_values (fun l => m.U l j) 0 aux

set_option maxHeartbeats 450000 in
/-- On the same clipped node with a strict completion, the affine
screening bound is contained in the original bound for every block.
The strict witness rules out a zero-only interval when comparing masks. -/
theorem envelope_inside (hi : low I ≤ high I)
    {x : GradientZonotope.Vec n} (hx : x ∈ region I fs)
    (hs : x ∈ region I (planes m s)) (q : Coord n h k) :
    Inside ((envelope m (points I fs) true).get q) ((envelope m (points I fs)).get q) := by
  let ps := points I fs
  let z := Vector.ofFn fun j => extent (first m j) ps
  let a := Vector.ofFn fun j : Fin h => z[j].maximum (fixed 0)
  let w := Vector.ofFn fun l => weighted (m.U l) (m.d l*scale^2) fun j => a[j]
  let e := weighted m.v (m.offset*scale^3) fun l => w[l].maximum (fixed 0)
  let u := (sharedForward m ps z).1
  let err := (sharedForward m ps z).2
  obtain ⟨_,h₁,h₂⟩ := GradientBoundary.in_region.mp hs
  have hz (j : Fin h) : z[j].Contains (val (first m j) x) := by
    simp only [z,get]
    exact extent_sound (support hx) _
  have signs {b : Bool} {a : GradientWitness.Factor n} (h : 0 < val (signed b a) x) :
      val a x ≠ 0 := by
    intro eq
    cases b <;> simp [signed,times_val,eq] at h
  have nz (l : Fin k) : ∃ v, u[l].Contains v ∧ v ≠ 0 :=
    ⟨_,(sharedForward_sound (support hx) h₁ h₂ hz).1 l,signs (h₂ l)⟩
  have hf := sharedForward_inside hi ⟨x,hx⟩ m
  have hu (l : Fin k) : Inside u[l] w[l] := hf.1 l
  have he : Inside err e := hf.2
  let d := Vector.ofFn fun l : Fin k => masked u[l] ((fixed (m.v l)).mul err)
  let old := Vector.ofFn fun l : Fin k => masked w[l] ((fixed (m.v l)).mul e)
  have hd (l : Fin k) : Inside d[l] old[l] := by
    obtain ⟨_,hv,ne⟩ := nz l
    simp only [d,old,get]
    exact mask_mono (hu l) (product_mono (self_inside _) he) hv ne
  let g := Vector.ofFn fun j : Fin h => masked z[j] (sharedDelta m u err j)
  let prev := Vector.ofFn fun j : Fin h =>
    masked z[j] (weighted (fun l => m.U l j) 0 fun l => old[l])
  have hg (j : Fin h) : Inside g[j] prev[j] := by
    have eq : (fun l : Fin k => old[l]) = fun l => masked w[l] ((fixed (m.v l)).mul e) :=
      funext fun l => get _ l
    rw [show g[j] = _ from get _ j,show prev[j] = _ from get _ j,eq]
    exact mask_mono (self_inside _) (delta_inside (m := m) hu he nz j) (hz j) (signs (h₁ j))
  let inputs := Vector.ofFn fun i : Fin n => extent (axis i) ps
  match q with
  | .weight₁ j i => exact product_mono (hg j) (self_inside inputs[i])
  | .bias₁ j => exact product_mono (hg j) (self_inside (fixed scale))
  | .weight₂ l j => exact product_mono (hd l) (self_inside a[j])
  | .bias₂ l => exact product_mono (hd l) (self_inside (fixed (scale^2)))
  | .output l =>
    have hb : Inside (u[l].maximum (fixed 0)) (w[l].maximum (fixed 0)) :=
      ⟨max_le_max (hu l).1 le_rfl,max_le_max (hu l).2 le_rfl⟩
    exact product_mono he hb
  | .bias => exact product_mono he (self_inside (fixed (scale^3)))

end GeneralizedIntervalArithmetic.GradientSubtree
