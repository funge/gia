import GradientEdge

namespace GeneralizedIntervalArithmetic.GradientEdge
open GradientLine ReluTwoHidden

variable {n h k : ℕ}

private def emptySide (_ : Fin 0) : Bool := false

def sides : (n : ℕ) → List (Fin n → Bool)
  | 0 => [emptySide]
  | n+1 => (sides n).flatMap fun s => [Fin.cases false s, Fin.cases true s]

private theorem all_sides (s : Fin n → Bool) : s ∈ sides n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨fun i => s i.succ, ih _, ?_⟩
    cases hb : s 0
    · exact List.mem_cons.mpr (.inl (funext fun i => Fin.cases hb (fun _ => rfl) i))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr
        (funext fun i => Fin.cases hb (fun _ => rfl) i)))

variable (L : Line n h k)

/-- Interpret each input pair as independent ordered endpoints. -/
noncomputable def low : Point n := fun i => (L.X i).atZero
noncomputable def high : Point n := fun i => (L.X i).atOne

@[inline]
def path (s : Fin n → Bool) (axis : Option (Fin n)) : Line n h k :=
  { L with X := fun i => if some i = axis then L.X i else
      let c := if s i then (L.X i).atOne else (L.X i).atZero
      ⟨c,c⟩ }

/-- One orientation per edge. Include point paths so that an empty input
vector and vertices with no free coordinate need no special evaluator. -/
def paths : List (Line n h k) :=
  (sides n).flatMap fun s => path L s none ::
    ((List.finRange n).filter fun i => !(s i)).map fun i => path L s (some i)

private theorem of_path {E : Line n h k} (he : E ∈ paths L) :
    ∃ s a, E = path L s a := by
  obtain ⟨s,_,hm⟩ := List.mem_flatMap.mp he
  rcases List.mem_cons.mp hm with h | h
  · exact ⟨s,none,h⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨s,some i,rfl⟩

private theorem point_path (s : Fin n → Bool) (a : Option (Fin n)) (i : Fin n)
    (h : some i ≠ a) (t : ℝ) :
    (path L s a).input t i = if s i then high L i else low L i := by
  cases hs : s i <;> simp [path, Line.input, h, hs, high, low, QAffine.value] <;> ring

def Ordered : Prop := ∀ i, (L.X i).atZero ≤ (L.X i).atOne
instance : Decidable (Ordered L) := by unfold Ordered; infer_instance

private theorem inside (ho : Ordered L) {E : Line n h k} (he : E ∈ paths L)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : E.input t ∈ box (low L) (high L) := by
  obtain ⟨s,a,rfl⟩ := of_path L he
  intro i
  have h : low L i ≤ high L i := Rat.cast_le.mpr (ho i)
  by_cases hi : some i = a
  · have hp : (path L s a).input t i = (1-t)*low L i + t*high L i := by
      simp [path, Line.input, hi, low, high, QAffine.value]
    rw [hp]
    constructor <;> nlinarith [ht.1,ht.2]
  rw [point_path L s a i hi]
  split <;> simp [h]

private theorem parameter {x : ℝ} (i : Fin n) (hx : x ∈ Set.Icc (low L i) (high L i)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (L.X i).value t = x := by
  by_cases h : x = low L i
  · exact ⟨0, by norm_num, by simp [h, QAffine.value, low]⟩
  have hp := hx.1.lt_of_ne (Ne.symm h)
  have hd := sub_pos.mpr (hp.trans_le hx.2)
  refine ⟨(x - low L i) / (high L i - low L i),
    ⟨(div_pos (sub_pos.mpr hp) hd).le,(div_le_one hd).mpr (sub_le_sub_right hx.2 _)⟩,?_⟩
  change (1 - _) * low L i + _ * high L i = x
  field_simp
  ring

theorem cover {x : Point n} (hx : OnEdge (low L) (high L) x) :
    ∃ E ∈ paths L, ∃ t ∈ Set.Icc (0:ℝ) 1, E.input t = x := by
  have axis : ∃ a : Option (Fin n), ∀ i ∈ free (low L) (high L) x, some i = a := by
    by_cases h : (free (low L) (high L) x).Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨some i,fun j hj => congrArg some (Finset.card_le_one.mp hx.2 j hj i hi)⟩
    · exact ⟨none,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨a,ha⟩ := axis
  let s := fun i => decide (some i ≠ a ∧ x i ≠ low L i)
  refine ⟨path L s a, List.mem_flatMap.mpr ⟨s,all_sides s,?_⟩,?_⟩
  · cases a with
    | none => exact List.mem_cons_self
    | some i =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [s]⟩,rfl⟩)
  have ht : ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i, some i = a → (L.X i).value t = x i := by
    cases a with
    | none => exact ⟨0,by norm_num,by simp⟩
    | some i =>
      obtain ⟨t,ht,he⟩ := parameter L i (hx.1 i)
      exact ⟨t,ht,fun j h => by cases Option.some.inj h; exact he⟩
  obtain ⟨t,ht,he⟩ := ht
  refine ⟨t,ht,funext fun i => ?_⟩
  by_cases hi : some i = a
  · simpa [Line.input, path, hi] using he i hi
  rw [point_path L s a i hi]
  by_cases hl : x i = low L i
  · simp [s,hl]
  have hu : x i = high L i := by
    by_contra hne
    exact hi (ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hne⟩))
  simp [s,hi,hl,hu.symm]

/-- Check strict signs and agreement with the same reference masks on
every path. The signs on a single diagonal alone would be insufficient. -/
def Compatible (E : Line n h k) : Prop :=
  E.Safe ∧ (∀ j, gate (E.z₁ j) = gate (L.z₁ j)) ∧ (∀ l, gate (E.z₂ l) = gate (L.z₂ l))

instance (E : Line n h k) : Decidable (Compatible L E) := by unfold Compatible; infer_instance

def Safe : Prop := Ordered L ∧ ∀ E ∈ paths L, Compatible L E

instance : Decidable (Safe L) := by unfold Safe; infer_instance

theorem strict (hs : Safe L) :
    ∀ x ∈ box (low L) (high L),
      Strict L.params (fun j => gate (L.z₁ j)) (fun l => gate (L.z₂ l)) x := by
  apply strict_box
  intro x hx
  obtain ⟨E,he,t,ht,rfl⟩ := cover L hx
  obtain ⟨hs,hg,hr⟩ := hs.2 E he
  have ep : E.params = L.params := by obtain ⟨s,a,rfl⟩ := of_path L he; rfl
  rw [← ep]
  have first (j : Fin h) : (E.z₁ j).value t = firstPreactivation E.params (E.input t) j :=
    affine_value _ _ _ _
  have second (l : Fin k) : (E.z₂ l).value t = secondPreactivation E.params (E.input t) l := by
    have ha (j : Fin h) : (E.a₁ j).value t = firstActivation E.params (E.input t) j := by
      have e := (strict_value (hs.1 j) ht).2.2
      rw [first] at e
      exact e
    rw [Line.z₂,affine_value, funext ha]
    rfl
  constructor
  · intro j
    have a := strict_value (hs.1 j) ht
    rw [first, hg] at a
    exact ⟨a.1,a.2.1.symm⟩
  · intro l
    have a := strict_value (hs.2 l) ht
    rw [second, hr] at a
    exact ⟨a.1,a.2.1.symm⟩

structure Witness (n : ℕ) where
  input : Fin n → ℚ
  value : ℚ

@[inline]
def sample (q : Coord n h k) (t : ℚ) : Witness n :=
  let (a,b) := L.factors q
  ⟨fun i => (L.X i).valueRat t, a.valueRat t * b.valueRat t⟩

def samples (q : Coord n h k) : List (Witness n) :=
  let (a,b) := L.factors q
  [sample L q 0, sample L q 1, sample L q (GradientProduct.candidate a b)]

def candidates (q : Coord n h k) := (paths L).flatMap (fun E => samples E q)

def extrema? (q : Coord n h k) : Option (Witness n × Witness n) := do
  guard (Safe L)
  let C := candidates L q
  let a ← C.argmin Witness.value
  let b ← C.argmax Witness.value
  return (a,b)

noncomputable def coeff (q : Coord n h k) (x : Point n) : ℝ :=
  q.get (gradient L.params x L.target)

def Attained (q : Coord n h k) (w : Witness n) : Prop :=
  (fun i => (w.input i : ℝ)) ∈ box (low L) (high L) ∧
    coeff L q (fun i => w.input i) = w.value

private theorem attained (hs : Safe L) (q : Coord n h k) {w : Witness n}
    (hw : w ∈ candidates L q) : Attained L q w := by
  obtain ⟨E,he,hw⟩ := List.mem_flatMap.mp hw
  have ep : E.params = L.params ∧ E.target = L.target := by
    obtain ⟨s,a,rfl⟩ := of_path L he
    exact ⟨rfl,rfl⟩
  have aux (t : ℚ) (ht : (t : ℝ) ∈ Set.Icc (0:ℝ) 1) : Attained L q (sample E q t) := by
    have eq : (fun i => ((sample E q t).input i : ℝ)) = E.input t :=
      funext fun i => affine_valueRat_cast (E.X i) t
    unfold Attained
    rw [eq]
    refine ⟨inside L hs.1 he ht, ?_⟩
    rw [coeff, ← ep.1, ← ep.2]
    change E.coeff q t = _
    rw [(E.factors_sound (hs.2 E he).1 ht).2 q]
    simp [sample, GradientProduct.value, affine_valueRat_cast]
  simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact aux _ (by norm_num)
  · exact aux _ (by norm_num)
  · exact aux _ (by simp [GradientProduct.candidate])

private theorem edge_range (hs : Safe L) (q : Coord n h k) {a b : ℚ}
    (hc : ∀ w ∈ candidates L q, a ≤ w.value ∧ w.value ≤ b)
    {x : Point n} (hx : OnEdge (low L) (high L) x) :
    coeff L q x ∈ Set.Icc (a:ℝ) (b:ℝ) := by
  obtain ⟨E,he,t,ht,rfl⟩ := cover L hx
  have ep : E.params = L.params ∧ E.target = L.target := by
    obtain ⟨s,j,rfl⟩ := of_path L he
    exact ⟨rfl,rfl⟩
  let f := E.factors q
  have sub : ∀ w ∈ samples E q, a ≤ w.value ∧ w.value ≤ b :=
    fun w hw => hc w (List.mem_flatMap.mpr ⟨E,he,hw⟩)
  have h0 := sub (sample E q 0) (by simp [samples])
  have h1 := sub (sample E q 1) (by simp [samples])
  have hv := sub (sample E q (GradientProduct.candidate f.1 f.2)) (by simp [f,samples])
  simp [sample, QAffine.valueRat] at h0 h1
  have bounds : a ≤ (GradientProduct.range f.1 f.2).lo ∧
      (GradientProduct.range f.1 f.2).hi ≤ b :=
    ⟨le_min (le_min h0.1 h1.1) hv.1,max_le (max_le h0.2 h1.2) hv.2⟩
  rw [coeff, ← ep.1, ← ep.2]
  have r := (E.exact_range (hs.2 E he).1 q).encloses t ht
  exact ⟨(Rat.cast_le.mpr bounds.1).trans r.1,r.2.trans (Rat.cast_le.mpr bounds.2)⟩

/-- The returned rational inputs attain the two values. Every real input
has the total parameter derivative and lies between those same values. -/
theorem extrema_sound {q : Coord n h k} {a b : Witness n}
    (hr : extrema? L q = some (a,b)) :
    Attained L q a ∧ Attained L q b ∧
    ∀ x ∈ box (low L) (high L),
      HasFDerivAt (loss x L.target) (pairing (gradient L.params x L.target)) L.params ∧
      coeff L q x ∈ Set.Icc (a.value:ℝ) (b.value:ℝ) := by
  simp only [extrema?, guard, Bind.bind, Option.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i hguard
  have hs : Safe L := by
    by_contra hbad
    simp [hbad] at hguard
  cases ha : (candidates L q).argmin Witness.value with
  | none => simp [ha] at hr
  | some u =>
    cases hb : (candidates L q).argmax Witness.value with
    | none => simp [ha,hb] at hr
    | some v =>
      simp [ha,hb] at hr
      obtain ⟨rfl,rfl⟩ := hr
      have h₁ : u ∈ (candidates L q).argmin Witness.value := ha
      have h₂ : v ∈ (candidates L q).argmax Witness.value := hb
      have hc : ∀ w ∈ candidates L q, u.value ≤ w.value ∧ w.value ≤ v.value :=
        fun w hw => ⟨le_of_not_gt (List.not_lt_of_mem_argmin hw h₁),
          le_of_not_gt (List.not_lt_of_mem_argmax hw h₂)⟩
      refine ⟨attained L hs q (List.argmin_mem h₁),attained L hs q (List.argmax_mem h₂),?_⟩
      intro x hx
      have H := strict L hs
      refine ⟨hasFDerivAt_loss _ _ _ (fun j => ((H x hx).1 j).1)
        (fun l => ((H x hx).2 l).1),?_⟩
      obtain ⟨hf,g,hg,hval⟩ := factors H L.target q
      obtain ⟨y,z,hy,hz,h⟩ := edge_between hf hg hx
      rw [← hval x hx, ← hval y hy.1, ← hval z hz.1] at h
      exact ⟨(edge_range L hs q hc hy).1.trans h.1,h.2.trans (edge_range L hs q hc hz).2⟩

/-- Interface to the width decomposition and outward rounding results.
The ordered interval here has no dependency or intermediate rounding error. -/
theorem exact_range {q : Coord n h k} {a b : Witness n}
    (hr : extrema? L q = some (a,b)) :
    ∃ h : a.value ≤ b.value,
      GradientWidth.Exact (box (low L) (high L)) (coeff L q) ⟨a.value,b.value,h⟩ := by
  obtain ⟨⟨ha,ea⟩,⟨hb,eb⟩,hc⟩ := extrema_sound L hr
  have hab : a.value ≤ b.value := Rat.cast_le.mp (ea.symm.trans_le (hc _ ha).2.2)
  exact ⟨hab,fun x hx => (hc x hx).2,⟨_,ha,ea⟩,⟨_,hb,eb⟩⟩

theorem succeeds_iff (q : Coord n h k) : (extrema? L q).isSome = true ↔ Safe L := by
  have ne : candidates L q ≠ [] := by
    let s : Fin n → Bool := fun _ => false
    have mem : sample (path L s none) q 0 ∈ candidates L q :=
      List.mem_flatMap.mpr ⟨path L s none,
        List.mem_flatMap.mpr ⟨s,all_sides s,List.mem_cons_self⟩,by simp [samples]⟩
    exact List.ne_nil_of_mem mem
  by_cases h : Safe L
  · cases ha : (candidates L q).argmin Witness.value with
    | none => exact (ne (List.argmin_eq_none.mp ha)).elim
    | some u =>
      cases hb : (candidates L q).argmax Witness.value with
      | none => exact (ne (List.argmax_eq_none.mp hb)).elim
      | some v => simp [extrema?,guard,h,ha,hb]
  · simp [extrema?,guard,h]

end GeneralizedIntervalArithmetic.GradientEdge
