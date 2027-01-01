import Binary64Even

namespace GeneralizedIntervalArithmetic.XorTerminal
open Binary64 (Word)
open Binary64Key (key signBit magnitude)
open Binary64Step (NearestEven value)
open GradientOptimal (order key_range)

noncomputable section

abbrev val (w : Word) : ℝ := value w
def Valid (w : Word) := Binary64.real w = some (val w)

theorem valid_iff (w : Word) : Valid w ↔ Binary64Key.finite w = true := by
  rw [Binary64Key.finite_iff]
  unfold Valid Binary64.real val value
  cases Binary64.decode w <;> simp

private theorem valid_zero : Valid 0 := (valid_iff _).mpr (by decide)
private theorem val_zero : val 0 = 0 := by
  simp only [val,show value 0 = 0 by decide +kernel,Rat.cast_zero]

theorem valid_size {w : Word} (hw : Valid w) : w < 2^64 :=
  ((key_range w).mp ((valid_iff w).mp hw)).1

-- An interior key has a finite representative, choosing +0 at the origin.
private theorem between_keys {a b : Word} (ha : Valid a) (hb : Valid b)
    (gap : key a + 1 < key b) : ∃ m, Valid m ∧ val a < val m ∧ val m < val b := by
  have l := ((key_range a).mp ((valid_iff a).mp ha)).2.1
  have u := ((key_range b).mp ((valid_iff b).mp hb)).2.2
  let k := key a + 1
  have kl : signBit - 0x7ff0000000000000 < k := by unfold k; omega
  have ku : k < signBit + 0x7ff0000000000000 := gap.trans u
  let m := if k < signBit then 2^64-k else k-signBit
  have eq : key m = k := by
    unfold key magnitude m
    unfold signBit at *
    split_ifs <;> omega
  have hm : Valid m := by
    rw [valid_iff,key_range,eq]
    refine ⟨?_,kl,ku⟩
    unfold m
    unfold signBit at *
    split <;> omega
  exact ⟨m,hm,lt_of_not_ge (mt (order hm ha).mpr (by unfold k at eq; omega)),
    lt_of_not_ge (mt (order hb hm).mpr (by unfold k at eq; omega))⟩

private theorem parity (w : Word) : Binary64Format.significand w % 2 = key w % 2 := by
  unfold Binary64Format.significand Binary64.fraction key magnitude signBit
  split_ifs <;> omega

-- A tie between distinct numerical values must involve consecutive keys.
private theorem adjacent {x : ℝ} {a b : Word} (ha : Valid a) (hb : Valid b)
    (eq : |x-val a| = |x-val b|) (low : ∀ m, Valid m → |x-val a| ≤ |x-val m|) :
    key a + 1 ≥ key b := by
  by_contra! gap
  obtain ⟨m,hm,am,mb⟩ := between_keys ha hb gap
  have : |x-val m| < |x-val a| := by
    rw [abs_lt]
    constructor <;> linarith [neg_le_abs (x-val b),le_abs_self (x-val a)]
  exact (not_le_of_gt this) (low m hm)

/-- A total mathematical choice of nearest finite binary64 word, including
the even tie rule. Only small finite arguments will be used for training. -/
theorem nearest_exists (x : ℝ) : ∃ w, NearestEven x w := by
  classical
  let F := (Finset.range (2^64)).filter (fun w => Binary64Key.finite w = true)
  have mem (w) : w ∈ F ↔ Valid w := by
    simp only [F,Finset.mem_filter,Finset.mem_range,← valid_iff]
    exact ⟨And.right,fun h => ⟨valid_size h,h⟩⟩
  let d := fun w => |x-val w|
  have zero : 0 ∈ F := (mem _).mpr ((valid_iff _).mpr (by decide))
  obtain ⟨r,hr,low⟩ := Finset.exists_min_image F d ⟨0,zero⟩
  let G := F.filter (fun w => d w = d r)
  have gr : r ∈ G := Finset.mem_filter.mpr ⟨hr,rfl⟩
  obtain ⟨w,hw,best⟩ := Finset.exists_min_image G (fun v => key v % 2) ⟨r,gr⟩
  obtain ⟨fw,ew⟩ := Finset.mem_filter.mp hw
  have vw := (mem _).mp fw
  refine ⟨w,vw,?_⟩
  intro v y hv ne
  obtain ⟨q,hq,rfl⟩ := GradientOptimal.unpack hv
  have eq : (q:ℝ) = val v := by simp [val,value,hq]
  rw [eq] at ne ⊢
  have vv : Valid v := by rw [Valid,← eq]; exact hv
  have fv := (mem _).mpr vv
  refine ⟨ew.le.trans (low v fv),?_⟩
  intro tie
  have bv := best v (Finset.mem_filter.mpr ⟨fv,(show d w = d v from tie).symm.trans ew⟩)
  have least (m) (hm : Valid m) : |x-val w| ≤ |x-val m| :=
    ew.le.trans (low m ((mem _).mpr hm))
  have ab := adjacent vw vv tie least
  have ba := adjacent vv vw tie.symm (fun m h => tie.ge.trans (least m h))
  have diff : key v ≠ key w := fun e =>
    ne (le_antisymm ((order vv vw).mp e.le) ((order vw vv).mp e.ge))
  rw [parity]
  omega

def roundWord (x : ℝ) : Word := (nearest_exists x).choose
theorem roundWord_spec (x : ℝ) : NearestEven x (roundWord x) := (nearest_exists x).choose_spec

theorem distance {x : ℝ} {w v : Word} (hw : NearestEven x w) (hv : Valid v) :
    |x - val w| ≤ |x - val v| := by
  by_cases e : val v = val w
  · rw [e]
  exact (hw.2 _ _ hv e).1

/-- Two conforming implementations can differ in the sign of zero only. -/
theorem unique_value {x : ℝ} {w v : Word} (hw : NearestEven x w) (hv : NearestEven x v) :
    val w = val v := by
  by_contra ne
  have e := le_antisymm (distance hw hv.1) (distance hv hw.1)
  have a := (hw.2 _ _ hv.1 (Ne.symm ne)).2 e
  have b := (hv.2 _ _ hw.1 ne).2 e.symm
  rw [parity] at a b
  have ab := adjacent hw.1 hv.1 e (fun _ => distance hw)
  have ba := adjacent hv.1 hw.1 e.symm (fun _ => distance hv)
  have eq : key w = key v := by omega
  exact ne (le_antisymm ((order hw.1 hv.1).mp eq.le) ((order hv.1 hw.1).mp eq.ge))

theorem unique_word {x : ℝ} {w v : Word} (hw : NearestEven x w) (hv : NearestEven x v)
    (nz : val v ≠ 0) : w = v := by
  have e := unique_value hw hv
  have k := le_antisymm ((order hw.1 hv.1).mpr e.le) ((order hv.1 hw.1).mpr e.ge)
  have a := valid_size hw.1
  have b := valid_size hv.1
  have z := valid_zero
  have zv := val_zero
  have ne : key v ≠ signBit := by
    intro eq
    rw [← Binary64Key.key_zero.1] at eq
    exact nz ((le_antisymm ((order hv.1 z).mp eq.le) ((order z hv.1).mp eq.ge)).trans zv)
  have raw (i : ℕ) (hi : i < 2^64) :
      key i = if i < 2^63 then 2^63 + i else 2^64-i := by
    unfold key magnitude signBit
    split <;> omega
  rw [raw w a,raw v b] at k
  rw [raw v b] at ne
  unfold signBit at ne
  have injective (i j : ℕ) (hi : i < 2^64) (hj : j < 2^64)
      (hk : (if i < 2^63 then 2^63+i else 2^64-i) = (if j < 2^63 then 2^63+j else 2^64-j))
      (hn : (if j < 2^63 then 2^63+j else 2^64-j) ≠ 2^63) : i = j := by
    split_ifs at hk hn <;> omega
  exact injective w v a b k ne

/-- A raw-word interval with one sign and one spacing. Include the word
immediately above the top to check the outer face. -/
structure Band where
  lo : Word
  hi : Word
  neg : Bool
  exp : ℕ

namespace Band
def good (a : Band) : Prop :=
  a.lo ≤ a.hi ∧ a.hi+1 < 2^64 ∧ 0 < a.exp ∧ a.exp ≤ 1075 ∧
  a.lo / 2^52 = a.exp + (if a.neg then 2048 else 0) ∧
  (a.hi+1) / 2^52 = a.lo / 2^52
instance (a : Band) : Decidable a.good := by unfold good; infer_instance

def has (a : Band) (w : Word) := a.lo ≤ w ∧ w ≤ a.hi
def unit (a : Band) : ℚ := 1 / 2^(1075-a.exp)
def orient (a : Band) (x : ℝ) := if a.neg then -x else x

variable {a : Band} {w : Word}

private theorem fields (h : a.good) (hw : a.lo ≤ w ∧ w ≤ a.hi+1) :
    Binary64.exponent w = a.exp ∧ (w < 2^63 ↔ a.neg = false) ∧
    w / 2^52 = a.lo / 2^52 := by
  obtain ⟨_,_,_,em,l,u⟩ := h
  have d : w / 2^52 = a.lo / 2^52 := le_antisymm
    ((Nat.div_le_div_right hw.2).trans u.le) (Nat.div_le_div_right hw.1)
  refine ⟨?_,?_,d⟩
  · rw [Binary64.exponent,d,l]
    split <;> omega
  · rw [show w < 2^63 ↔ w / 2^52 < 2048 by rw [Nat.div_lt_iff_lt_mul (by decide)]; rfl,d,l]
    have lim : a.exp < 2048 := em.trans_lt (by decide)
    cases a.neg <;> simp [lim]

theorem valid (h : a.good) (hw : a.lo ≤ w ∧ w ≤ a.hi+1) : Valid w := by
  rw [valid_iff,Binary64Key.finite_iff]
  exact Binary64.finite w (hw.2.trans_lt h.2.1) (by rw [(fields h hw).1]; have := h.2.2.2.1; omega)

private theorem decode (h : a.good) (hw : a.lo ≤ w ∧ w ≤ a.hi+1) :
    a.orient (val w) = (2^52 + (Binary64.fraction w : ℝ)) * a.unit := by
  obtain ⟨e,sg,_⟩ := fields h hw
  have size := valid_size (valid h hw)
  have he := h.2.2.1
  have lim := h.2.2.2.1
  unfold orient val value Binary64.decode Binary64.sign unit
  simp only [e,sg,ne_of_gt he,lim,not_le_of_gt size,show a.exp ≠ 2047 by omega,
    false_or,↓reduceIte,Option.getD_some]
  cases hn : a.neg <;> simp <;> ring

theorem spacing (h : a.good) (hw : a.has w) :
    a.orient (val (w+1)) = a.orient (val w) + a.unit := by
  have h₀ : a.lo ≤ w ∧ w ≤ a.hi+1 := ⟨hw.1,Nat.le_succ_of_le hw.2⟩
  have h₁ : a.lo ≤ w+1 ∧ w+1 ≤ a.hi+1 := ⟨Nat.le_succ_of_le hw.1,Nat.succ_le_succ hw.2⟩
  have eq : Binary64.fraction (w+1) = Binary64.fraction w + 1 := by
    have eq := (fields h h₀).2.2.trans (fields h h₁).2.2.symm
    have a₀ := Nat.mod_add_div w (2^52)
    have a₁ := Nat.mod_add_div (w+1) (2^52)
    rw [← eq] at a₁
    unfold Binary64.fraction
    omega
  rw [decode h h₁,decode h h₀,eq,Nat.cast_add,Nat.cast_one]
  ring

-- Compare even against a candidate outside the band. The anchor is a
-- nonzero normal, so the two encodings of zero cannot create an ambiguity.
theorem compare (h : a.good) (hw : a.lo ≤ w ∧ w ≤ a.hi+1)
    {v : Word} (hv : Valid v) (sign : 0 < a.orient (val v)) :
    (a.orient (val w) ≤ a.orient (val v) ↔ w ≤ v) ∧
    (a.orient (val v) ≤ a.orient (val w) ↔ v ≤ w) := by
  have sw := (fields h hw).2.1
  have sz := valid_size hv
  have tw := valid_size (valid h hw)
  have z := valid_zero
  have zv := val_zero
  have p := order (valid h hw) hv
  have q := order hv (valid h hw)
  have r := order hv z
  have t := order z hv
  rw [zv] at r t
  unfold orient at *
  cases hn : a.neg <;> simp only [hn,Bool.false_eq_true,↓reduceIte,neg_le_neg_iff,neg_pos] at sign sw ⊢
  · rw [← p,← q]
    have sv : v < signBit := by
      by_contra bad
      have := mt r.mp (not_le_of_gt sign)
      rw [Binary64Key.key_zero.1,key,if_neg bad] at this
      exact this (Nat.sub_le _ _)
    have ww : w < signBit := sw.mpr trivial
    exact ⟨Binary64Key.nonnegative_order ww sv,Binary64Key.nonnegative_order sv ww⟩
  · rw [← q,← p]
    have sv : signBit ≤ v := by
      apply le_of_not_gt
      intro bad
      have := mt t.mp (not_le_of_gt sign)
      rw [Binary64Key.key_zero.1,key,if_pos bad] at this
      exact this (Nat.le_add_right _ _)
    have ww : signBit ≤ w := le_of_not_gt (fun h => Bool.noConfusion (sw.mp h))
    exact ⟨Binary64Key.negative_order sv sz ww tw,Binary64Key.negative_order ww tw sv sz⟩

theorem positive (h : a.good) (hw : a.lo ≤ w ∧ w ≤ a.hi+1) :
    0 < a.orient (val w) := by
  rw [decode h hw]
  unfold unit
  positivity

end Band

/-- Simultaneous training uses this scalar operation on each old word and
its exact gradient. Halving the rounded gradient is an exact real operation. -/
def update (R : ℝ → Word) (w : Word) (g : ℝ) := R (val w - val (R g)/2)

namespace Band
variable {a : Band} {w : Word} {R : ℝ → Word}

private theorem closest (a : Band) (r : ∀ x, NearestEven x (R x)) (x : ℝ)
    {u : Word} (hu : Valid u) :
    |a.orient x - a.orient (val (R x))| ≤ |a.orient x - a.orient (val u)| := by
  have d := distance (r x) hu
  unfold orient
  split
  · rw [neg_sub_neg,neg_sub_neg,abs_sub_comm (val (R x)),abs_sub_comm (val u)]
    exact d
  exact d

/-- A representable comparison value bounds the rounded gradient without
estimating relative error. The gradient has sign opposite to the parameter. -/
theorem gradient (hR : ∀ x, NearestEven x (R x)) {g : ℝ} {u : Word} (hu : Valid u)
    (bounds : a.orient (val u) ≤ a.orient g ∧ a.orient g ≤ 0) :
    a.orient (val u) ≤ a.orient (val (R g)) ∧ a.orient (val (R g)) ≤ 0 := by
  have z := valid_zero
  have zv : a.orient (val 0) = 0 := by simp [orient,val_zero]
  have lo := a.closest hR g hu
  have hi := a.closest hR g z
  rw [zv,sub_zero,abs_of_nonpos bounds.2,abs_le] at hi
  rw [abs_of_nonneg (sub_nonneg.mpr bounds.1),abs_le] at lo
  constructor <;> linarith

/-- The updated raw word either stays put or advances one spacing in
magnitude. Strictly below the midpoint it must stay put. -/
theorem motion (hR : ∀ x, NearestEven x (R x)) (h : a.good) (hw : a.has w)
    {g : ℝ} (small : -(2*(a.unit:ℝ)) ≤ a.orient (val (R g)))
    (sgn : a.orient (val (R g)) ≤ 0) :
    w ≤ update R w g ∧ update R w g ≤ w+1 ∧
    (-(a.unit:ℝ) < a.orient (val (R g)) → update R w g = w) := by
  let x := val w - val (R g)/2
  have eq : a.orient x = a.orient (val w) - a.orient (val (R g))/2 := by
    unfold orient x
    split <;> ring
  have h₀ : a.lo ≤ w ∧ w ≤ a.hi+1 := ⟨hw.1,Nat.le_succ_of_le hw.2⟩
  have h₁ : a.lo ≤ w+1 ∧ w+1 ≤ a.hi+1 := ⟨Nat.le_succ_of_le hw.1,Nat.succ_le_succ hw.2⟩
  have lo := a.closest hR x (valid h h₀)
  have hi := a.closest hR x (valid h h₁)
  have sp := spacing h hw
  rw [abs_of_nonneg (show 0 ≤ a.orient x - a.orient (val w) by linarith),abs_le] at lo
  rw [abs_of_nonpos (show a.orient x - a.orient (val (w+1)) ≤ 0 by linarith),abs_le] at hi
  have ge : a.orient (val w) ≤ a.orient (val (R x)) := by linarith
  have pos := (positive h h₀).trans_le ge
  have cw := compare h h₀ (hR x).1 pos
  have cn := compare h h₁ (hR x).1 pos
  have low := cw.1.mp ge
  refine ⟨low,cn.2.mp (by linarith),?_⟩
  intro strict
  have out : ¬ w+1 ≤ R x := fun e => by have := cn.1.mpr e; linarith
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge out)) low

end Band
end
end GeneralizedIntervalArithmetic.XorTerminal
