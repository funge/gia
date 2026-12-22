import AdaptiveGradientProgram
import DirectedGradient

namespace GeneralizedIntervalArithmetic.AdaptiveGradient
open HardwareAddition DirectedRefinement DirectedGradient GradientLine
open HardwareAffine (Form hull)
open ReluTwoHidden (loss pairing gradient)

variable {F : Type} {decode : F → Option ℝ} {e : Engine F Id} {a b : QAffine}
    {I J : Form F} {P Q R : Bounds F} {S : Option (Bounds F)} {C : Cut F}

def Encloses (decode : F → Option ℝ) (P : Bounds F) (a b : QAffine) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, Contains decode P (a.value t * b.value t)

def region (decode : F → Option ℝ) (P : Bounds F) := {x | Contains decode P x}

theorem tighten_spec (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hp : Encloses decode P a b) :
    Encloses decode (tighten e I J P) a b ∧
    region decode (tighten e I J P) ⊆ region decode P := by
  simp only [tighten, Bind.bind, Pure.pure]
  cases hc : cover e.toOps 0 I J with
  | none => exact ⟨hp, Set.Subset.rfl⟩
  | some T =>
    have h := cover_sound s.ops ha hb hc
    constructor
    · intro t ht
      obtain ⟨l,u,hl,hu,hp'⟩ := hp t ht
      obtain ⟨r,v,hr,hv,ht'⟩ := h t ht
      exact ⟨_,_,s.ops.mx _ _ _ _ hl hr,s.ops.mn _ _ _ _ hu hv,
        max_le hp'.1 ht'.1,le_min hp'.2 ht'.2⟩
    · obtain ⟨l,u,hl,hu,_⟩ := hp 0 ⟨le_rfl,zero_le_one⟩
      obtain ⟨r,v,hr,hv,_⟩ := h 0 ⟨le_rfl,zero_le_one⟩
      rintro x ⟨i,j,ei,ej,hx⟩
      cases Option.some.inj ((s.ops.mx _ _ _ _ hl hr).symm.trans ei)
      cases Option.some.inj ((s.ops.mn _ _ _ _ hu hv).symm.trans ej)
      exact ⟨_,_,hl,hu,(le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩

theorem hull_least (s : Valid decode e) {x y : ℝ}
    (hx : Contains decode P x) (hy : Contains decode Q y)
    (hP : region decode P ⊆ region decode R) (hQ : region decode Q ⊆ region decode R) :
    region decode (hull e.mn e.mx ⟨P,Q⟩) ⊆ region decode R := by
  obtain ⟨l,u,hl,hu,h⟩ := hx
  obtain ⟨r,v,hr,hv,g⟩ := hy
  obtain ⟨a,b,ha,hb,al,_⟩ := hP (show Contains decode P l from
    ⟨_,_,hl,hu,le_rfl,h.1.trans h.2⟩)
  have bound {z : ℝ} (hz : Contains decode R z) : a ≤ z ∧ z ≤ b := by
    obtain ⟨i,j,ei,ej,hz⟩ := hz
    cases Option.some.inj (ha.symm.trans ei)
    cases Option.some.inj (hb.symm.trans ej)
    exact hz
  have ub := bound (hP (show Contains decode P u from ⟨_,_,hl,hu,h.1.trans h.2,le_rfl⟩))
  have ar := bound (hQ (show Contains decode Q r from ⟨_,_,hr,hv,le_rfl,g.1.trans g.2⟩))
  have vb := bound (hQ (show Contains decode Q v from ⟨_,_,hr,hv,g.1.trans g.2,le_rfl⟩))
  rintro z ⟨i,j,ei,ej,hz⟩
  cases Option.some.inj ((s.ops.mn _ _ _ _ hl hr).symm.trans ei)
  cases Option.some.inj ((s.ops.mx _ _ _ _ hu hv).symm.trans ej)
  exact ⟨_,_,ha,hb,(le_min al ar.1).trans hz.1,hz.2.trans (max_le ub.2 vb.2)⟩

def left (a : QAffine) : QAffine := ⟨a.atZero,mid a⟩
def right (a : QAffine) : QAffine := ⟨mid a,a.atOne⟩

theorem restrict_values {pred : ℝ → Prop}
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, pred (a.value t * b.value t)) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, pred ((left a).value t * (left b).value t)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, pred ((right a).value t * (right b).value t)) := by
  constructor
  · rintro t ⟨hl,hu⟩
    have eq (q : QAffine) : (left q).value t = q.value (t/2) := by
      simp [left, QAffine.value, mid]
      ring
    rw [eq,eq]
    exact hp _ ⟨by linarith,by linarith⟩
  · rintro t ⟨hl,hu⟩
    have eq (q : QAffine) : (right q).value t = q.value ((1+t)/2) := by
      simp [right, QAffine.value, mid]
      ring
    rw [eq,eq]
    exact hp _ ⟨by linarith,by linarith⟩

theorem restrict (hp : Encloses decode P a b) :
    Encloses decode P (left a) (left b) ∧ Encloses decode P (right a) (right b) :=
  restrict_values (pred := Contains decode P) hp

private theorem cut_sound (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hc : bisect e I J P S = some C) :
    Contains decode C.a (mid a) ∧ Contains decode C.b (mid b) := by
  simp only [bisect, Bind.bind, Pure.pure] at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  rename_i A hA
  split at hc <;> try contradiction
  rename_i B hB
  split_ifs at hc
  cases Option.some.inj hc
  exact ⟨midpoint_sound s.ops ha hA, midpoint_sound s.ops hb hB⟩

private theorem children (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hp : Encloses decode P a b) (hc : bisect e I J P S = some C) :
    let L : Form F := ⟨I.atZero,C.a⟩
    let M : Form F := ⟨J.atZero,C.b⟩
    let R : Form F := ⟨C.a,I.atOne⟩
    let N : Form F := ⟨C.b,J.atOne⟩
    Covers decode L (left a) ∧ Covers decode M (left b) ∧
    Covers decode R (right a) ∧ Covers decode N (right b) ∧
    (Encloses decode (tighten e L M P) (left a) (left b) ∧
      region decode (tighten e L M P) ⊆ region decode P) ∧
    (Encloses decode (tighten e R N P) (right a) (right b) ∧
      region decode (tighten e R N P) ⊆ region decode P) := by
  obtain ⟨ma,mb⟩ := cut_sound s ha hb hc
  have l : Covers decode ⟨I.atZero,C.a⟩ (left a) := ⟨ha.1,ma⟩
  have m : Covers decode ⟨J.atZero,C.b⟩ (left b) := ⟨hb.1,mb⟩
  have r : Covers decode ⟨C.a,I.atOne⟩ (right a) := ⟨ma,ha.2⟩
  have n : Covers decode ⟨C.b,J.atOne⟩ (right b) := ⟨mb,hb.2⟩
  exact ⟨l,m,r,n,tighten_spec s l m (restrict hp).1,tighten_spec s r n (restrict hp).2⟩

theorem walk_sound (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hp : Encloses decode P a b) (d : ℕ) :
    Encloses decode (walk e d I J P S) a b := by
  induction d generalizing a b I J P S with
  | zero => exact hp
  | succ d ih =>
    simp only [walk, Bind.bind, Pure.pure]
    cases hc : bisect e I J P S with
    | none => exact hp
    | some C =>
      obtain ⟨l,m,r,n,hl,hr⟩ := children s ha hb hp hc
      exact halves_sound s.ops (a := a) (b := b) (ih (S := C.samples) l m hl.1)
        (ih (S := C.samples) r n hr.1)

theorem hull_mono (s : Valid decode e) {P' Q' : Bounds F} {x y : ℝ}
    (hx : Contains decode P x) (hy : Contains decode Q y)
    (hp : region decode P ⊆ region decode P') (hq : region decode Q ⊆ region decode Q') :
    region decode (hull e.mn e.mx ⟨P,Q⟩) ⊆ region decode (hull e.mn e.mx ⟨P',Q'⟩) :=
  hull_least s hx hy (fun _ h => (join s.ops (hp h) (hq hy)).1)
    (fun _ h => (join s.ops (hp hx) (hq h)).2)

theorem walk_nested (s : Valid decode e) (ha : Covers decode I a)
    (hb : Covers decode J b) (hp : Encloses decode P a b) (d : ℕ) :
    region decode (walk e (d+1) I J P S) ⊆ region decode (walk e d I J P S) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  induction d generalizing I J P S a b with
  | zero =>
    simp only [walk,Bind.bind,Pure.pure]
    cases hc : bisect e I J P S with
    | none => exact Set.Subset.rfl
    | some C =>
      obtain ⟨_,_,_,_,hl,hr⟩ := children s ha hb hp hc
      exact hull_least s (hl.1 0 h0) (hr.1 0 h0) hl.2 hr.2
  | succ d ih =>
    rw [walk]
    conv => rhs; rw [walk]
    simp only [Bind.bind,Pure.pure]
    cases hc : bisect e I J P S with
    | none => exact Set.Subset.rfl
    | some C =>
      obtain ⟨l,m,r,n,hl,hr⟩ := children s ha hb hp hc
      exact hull_mono s (walk_sound (S := C.samples) s l m hl.1 (d+1) 0 h0)
        (walk_sound (S := C.samples) s r n hr.1 (d+1) 0 h0)
        (ih l m hl.1) (ih r n hr.1)

private noncomputable def accepted (e : Engine F Id) (I J : Form F) (P : Bounds F) : ℕ → Bounds F
  | 0 => P
  | d+1 => walk e d I J (tighten e I J P) (seed e I J)

private theorem run_eq (e : Engine F Id) (I J : Form F) (d : ℕ) :
    run e I J d = (enclose e I J 0).map fun P =>
      if !e.lt P.lo P.hi then P else accepted e I J P d := by
  simp only [run, Bind.bind, Pure.pure]
  cases enclose e I J 0 with
  | none => rfl
  | some P =>
    cases h : e.lt P.lo P.hi <;> cases d with
    | zero => simp [h,accepted]
    | succ d => cases d <;> simp [h,accepted,walk,Bind.bind,Pure.pure]

/-- For fixed inputs and operations, increasing the depth cap preserves
success and cannot widen either endpoint. -/
theorem nested (s : Valid decode e) (ha : Covers decode I a) (hb : Covers decode J b)
    {d : ℕ} (hr : run e I J d = some R) :
    ∃ T, run e I J (d+1) = some T ∧ region decode T ⊆ region decode R := by
  rw [run_eq] at hr ⊢
  cases hp : enclose e I J 0 with
  | none => rw [hp] at hr; contradiction
  | some P =>
    rw [hp] at hr
    cases Option.some.inj hr
    refine ⟨_,rfl,?_⟩
    dsimp only
    split
    · exact Set.Subset.rfl
    have h : Encloses decode P a b := DirectedGradient.product_sound s ha hb hp
    obtain ⟨ht,hs⟩ := tighten_spec s ha hb h
    cases d with
    | zero => exact hs
    | succ d => exact walk_nested s ha hb ht d

theorem run_sound (s : Valid decode e) (ha : Covers decode I a) (hb : Covers decode J b)
    {d : ℕ} (hr : run e I J d = some R) : Encloses decode R a b := by
  rw [run_eq] at hr
  obtain ⟨P,hp,eq⟩ := Option.map_eq_some_iff.mp hr
  subst R
  have h : Encloses decode P a b := DirectedGradient.product_sound s ha hb hp
  split
  · exact h
  cases d with
  | zero => exact h
  | succ d => exact walk_sound s ha hb (tighten_spec s ha hb h).1 d

/-- Sampling affects where we spend work. Each stopped cell retains a
bound on its full closed interval regardless of sample quality. -/
theorem enclose_sound {n h k : ℕ} {L : Line n h k}
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {X : Fin n → Form F} {G : Factors F n h k}
    (s : Valid decode e) (m : Represents decode L W b U d v c X T)
    (hg : factors e W b U d v c X T = some G) (q : Coord n h k) {depth : ℕ}
    (hr : run e (G q).1 (G q).2 depth = some R) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasFDerivAt (loss (L.input t) L.target)
      (pairing (gradient L.params (L.input t) L.target)) L.params ∧
    Contains decode R (L.coeff q t) := by
  obtain ⟨safe,h⟩ := factors_sound s m hg
  obtain ⟨deriv,eq⟩ := L.factors_sound safe ht
  rw [eq q]
  exact ⟨deriv, run_sound s (h q).1 (h q).2 hr t ht⟩

end GeneralizedIntervalArithmetic.AdaptiveGradient
