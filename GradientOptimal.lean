import GradientOptimalProgram
import GradientLowRank
import GradientWitness
import Binary64Key
import ExactSign

namespace GeneralizedIntervalArithmetic.GradientOptimal
open HardwareAddition GradientBox GradientLine GradientInterior
open Binary64 (Word)
open ReluTwoHidden (Params)
open ReluNetworkInference (relu)

variable {n h k : ℕ}

section IntegerPass

/-- Every field uses the same scale. The last field represents output bias
minus target, so the last affine evaluation is the residual. -/
structure Represents (S : ℝ) (m : Model n h k) (p : Params n h k) (t : ℝ) : Prop where
  weights : ∀ j i, (m.W j i : ℝ) = p.1.1 j i*S
  biases : ∀ j, (m.b j : ℝ) = p.1.2 j*S
  second : ∀ l j, (m.U l j : ℝ) = p.2.1 l j*S
  offsets : ∀ l, (m.d l : ℝ) = p.2.2.1 l*S
  readout : ∀ l, (m.v l : ℝ) = p.2.2.2.1 l*S
  offset : (m.offset : ℝ) = (p.2.2.2.2 - t)*S

variable {S : Int} {m : Model n h k} {p : Params n h k} {t : ℝ}

private theorem dot_eq (a b : Fin n → Int) :
    (dot a b : ℝ) = ∑ i, (a i : ℝ) * b i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,Int.cast_add,Int.cast_mul,ih,Fin.sum_univ_succ]

private theorem atIndex (f : Fin n → Int) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

private theorem activated {z : Int} {a s : ℝ} (hs : 0 < s) (he : (z : ℝ) = a*s) :
    ((max 0 z : Int) : ℝ) = relu a * s := by
  simp [relu,Int.cast_max,he,max_mul_of_nonneg _ _ hs.le]

private theorem gated {z u : Int} {a s : ℝ} (hs : 0 < s) (he : (z : ℝ) = relu a*s) :
    ((if 0 < z then u else 0 : Int) : ℝ) = u * ReluBackprop.mask a := by
  have iff : 0 < z ↔ 0 < a := by
    rw [← Int.cast_pos (R := ℝ),he,mul_pos_iff_of_pos_right hs]
    simp [relu]
  simp [ReluBackprop.mask,iff,mul_ite]

/-- Exact evaluation at a single input. The box theorem separately
supplies strict masks and differentiability at that input. -/
theorem gradient_exact (hs : 0 < (S : ℝ)) (hm : Represents S m p t)
    {x : Fin n → Int} {y : Fin n → ℝ} (hx : ∀ i, (x i : ℝ) = y i*S) (q : Coord n h k) :
    ((gradient S m x).get q : ℝ) = q.get (ReluTwoHidden.gradient p y t) * (S : ℝ)^7 := by
  let a := Vector.ofFn fun j => max 0 (dot (m.W j) x + m.b j*S)
  let b := Vector.ofFn fun l => max 0 (dot (m.U l) (fun j => a[j]) + m.d l*S^2)
  let e := dot m.v (fun l => b[l]) + m.offset*S^3
  let d := Vector.ofFn fun l : Fin k => if 0 < b[l] then e*m.v l else (0 : Int)
  let g := Vector.ofFn fun j : Fin h =>
    if 0 < a[j] then dot (fun l => d[l]) (fun l => m.U l j) else 0
  let A := ReluTwoHidden.firstActivation p y
  let z := ReluTwoHidden.secondPreactivation p y
  let E := ReluTwoHidden.predict p y - t
  have ha (j) : ((a[j] : Int) : ℝ) = A j * (S : ℝ)^2 := by
    simp only [a,atIndex]
    apply activated (pow_pos hs _)
    simp only [Int.cast_add,dot_eq,Int.cast_mul,hm.weights,hm.biases,hx,
      ReluTwoHidden.firstPreactivation,LinearModelInference.predict,IntervalDotProduct.dot,
      add_mul,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring
  have hb (l) : ((b[l] : Int) : ℝ) = relu (z l) * (S : ℝ)^3 := by
    simp only [b,atIndex]
    apply activated (pow_pos hs _)
    simp only [Int.cast_add,dot_eq,Int.cast_mul,Int.cast_pow,hm.second,hm.offsets,ha,z,
      ReluTwoHidden.secondPreactivation,ReluBackprop.preactivation,LinearModelInference.predict,
      IntervalDotProduct.dot,add_mul,Finset.sum_mul,A]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring
  have he : (e : ℝ) = E * (S : ℝ)^4 := by
    have eq : E = (∑ l, p.2.2.2.1 l * relu (z l)) + (p.2.2.2.2 - t) := by
      simp only [E,ReluTwoHidden.predict,ReluBackprop.predict,LinearModelInference.predict,
        IntervalDotProduct.dot,add_sub_assoc]
      rfl
    simp only [e,Int.cast_add,dot_eq,Int.cast_mul,Int.cast_pow,hm.readout,hm.offset,hb,eq,
      add_mul,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intros
      ring
    · ring
  have hd (l) : ((d[l] : Int) : ℝ) =
      (E * p.2.2.2.1 l * ReluBackprop.mask (z l)) * (S : ℝ)^5 := by
    simp only [d,atIndex,gated (pow_pos hs 3) (hb l),Int.cast_mul,he,hm.readout]
    ring
  have hg (j) : ((g[j] : Int) : ℝ) = ReluTwoHidden.firstDelta p y t j * (S : ℝ)^6 := by
    simp only [g,atIndex,gated (a := ReluTwoHidden.firstPreactivation p y j)
      (pow_pos hs 2) (ha j),dot_eq,hd,hm.second,ReluTwoHidden.firstDelta_eq,Finset.sum_mul,E,z]
    apply Finset.sum_congr rfl
    intros
    ring
  match q with
  | .weight₁ j i =>
    change ((g[j] * x i : Int) : ℝ) = ReluTwoHidden.firstDelta p y t j * y i * _
    rw [Int.cast_mul,hg,hx]; ring
  | .bias₁ j =>
    change ((g[j] * S : Int) : ℝ) = ReluTwoHidden.firstDelta p y t j * _
    rw [Int.cast_mul,hg]; ring
  | .weight₂ l j =>
    change ((d[l] * a[j] : Int) : ℝ) = E * p.2.2.2.1 l * ReluBackprop.mask (z l) * A j * _
    rw [Int.cast_mul,hd,ha]; ring
  | .bias₂ l =>
    change ((d[l] * S^2 : Int) : ℝ) = E * p.2.2.2.1 l * ReluBackprop.mask (z l) * _
    rw [Int.cast_mul,Int.cast_pow,hd]; ring
  | .output l =>
    change ((e*b[l] : Int) : ℝ) = E * relu (z l) * _
    rw [Int.cast_mul,he,hb]; ring
  | .bias =>
    change ((e*S^3 : Int) : ℝ) = E * _
    rw [Int.cast_mul,Int.cast_pow,he]; ring

end IntegerPass

section Binary64Order
open Binary64Key

theorem scale_pos : 0 < (scale : ℝ) := by
  unfold scale
  positivity

private theorem unpack {w : Word} {x : ℝ} (hw : Binary64.real w = some x) :
    ∃ q : ℚ, Binary64.decode w = some q ∧ (q:ℝ) = x := by
  cases h : Binary64.decode w <;> simp [Binary64.real,h] at hw ⊢
  exact hw

theorem shifted_exact {w : Word} {x : ℝ} (hw : Binary64.real w = some x) :
    ∃ z, shiftedUnits w = some z ∧ (z : ℝ) = x*scale := by
  obtain ⟨q,hq,rfl⟩ := unpack hw
  obtain ⟨z,hz,he⟩ := ExactSign.units_exact hq
  refine ⟨_,(shiftedUnits_eq w).trans hz,?_⟩
  simpa only [ExactSign.scale,scale,Rat.cast_mul,Rat.cast_intCast,Int.cast_pow,
    Int.cast_ofNat,Rat.cast_pow,Rat.cast_ofNat] using congrArg (fun a : ℚ => (a : ℝ)) he

private theorem decodes {w : Word} {z : Int} (hz : shiftedUnits w = some z) :
    ∃ x, Binary64.real w = some x ∧ (z : ℝ) = x*scale := by
  have ok : ¬ (w ≥ 2^64 ∨ Binary64.exponent w = 2047) := by
    intro h
    simp only [shiftedUnits,if_pos h,reduceCtorEq] at hz
  obtain ⟨q,hq⟩ := Binary64.finite w (lt_of_not_ge (fun h => ok (.inl h))) (fun h => ok (.inr h))
  have hw : Binary64.real w = some q := by simp [Binary64.real,hq]
  obtain ⟨v,hv,he⟩ := shifted_exact hw
  cases Option.some.inj (hv.symm.trans hz)
  exact ⟨_,hw,he⟩

private theorem step (up : Bool) {w : Nat} {a : ℝ} (hw : Binary64.real w = some a) :
    neighbor up w < 2^64 ∧
    if up then key (neighbor up w) = key w + 1 else key (neighbor up w) + 1 = key w := by
  obtain ⟨q,hq,_⟩ := unpack hw
  have hf := (finite_iff w).mpr ⟨q,hq⟩
  simp only [finite,decide_eq_true_eq,magnitude,signBit] at hf
  have hk (a : Nat) (ha : a < 2^64) :
      key a = if a < 2^63 then 2^63 + a else 2^64 - a := by
    unfold key magnitude signBit
    split <;> omega
  have hm : w % 2^63 = if w < 2^63 then w else w - 2^63 := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (show 2^63 ≤ w from le_of_not_gt ‹_›),Nat.mod_eq_of_lt (by omega)]
  rw [hm] at hf
  have hn : neighbor up w < 2^64 := by
    unfold neighbor
    rw [hm]
    split_ifs at hf ⊢ <;> simp only [Binary64.Word] at * <;> omega
  refine ⟨hn,?_⟩
  rw [hk _ hn,hk _ hf.1]
  cases up <;> simp only [neighbor,hm,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs at hf ⊢ <;> simp only [Binary64.Word] at * <;> omega

/-- The key collapses the two signed zeros. A step always changes it by
one, including a step from either zero to a subnormal. -/
theorem neighbor_key (up : Bool) {w : Nat} {a : ℝ} (hw : Binary64.real w = some a) :
    if up then key (neighbor up w) = key w + 1 else key (neighbor up w) + 1 = key w := by
  exact (step up hw).2

private theorem order {w v : Word} {a b : ℝ}
    (hw : Binary64.real w = some a) (hv : Binary64.real v = some b) :
    key w ≤ key v ↔ a ≤ b := by
  obtain ⟨_,h₁,rfl⟩ := unpack hw
  obtain ⟨_,h₂,rfl⟩ := unpack hv
  rw [decoded_key_le h₁ h₂,Rat.cast_le]

/-- Among finite numbers strictly inward from the endpoint, no number
is closer than this neighbor. -/
theorem nearest {up : Bool} {w v : Word} {a b r : ℝ}
    (hw : Binary64.real w = some a) (hv : Binary64.real v = some b)
    (hr : Binary64.real (neighbor up w) = some r) :
    if up then a < b → r ≤ b else b < a → b ≤ r := by
  have hk := neighbor_key up hw
  cases up
  · change key (neighbor false w) + 1 = key w at hk
    change b < a → b ≤ r
    intro h
    have := mt (order hw hv).mp (not_le.mpr h)
    exact (order hv hr).mp (by omega)
  · change key (neighbor true w) = key w + 1 at hk
    change a < b → r ≤ b
    intro h
    have := mt (order hv hw).mp (not_le.mpr h)
    exact (order hr hv).mp (by omega)

theorem excludes_sound {up : Bool} {w v : Word} {a b x : ℝ} {z D : Int}
    (hw : Binary64.real w = some a) (hv : Binary64.real v = some b)
    (hd : 0 < (D : ℝ)) (hz : (z : ℝ) = x*scale*D)
    (ht : excludes up w z D = true) :
    if up then b ≤ x → b ≤ a else x ≤ b → a ≤ b := by
  have pos := mul_pos scale_pos hd
  simp only [excludes] at ht
  split at ht
  · rename_i h
    obtain ⟨k,hk,he⟩ := shifted_exact hw
    simp only [hk,Option.any_some,beq_iff_eq] at h
    have eq : a = x := by
      have hm : (k : ℝ)*D = z := by exact_mod_cast h
      rw [he,hz,mul_assoc,mul_assoc, mul_left_inj' pos.ne'] at hm
      exact hm
    subst x
    split <;> exact id
  split at ht <;> try contradiction
  rename_i k hk
  obtain ⟨r,hr,he⟩ := decodes hk
  have hnear := nearest hw hv hr
  cases up
  · have hm : (k : ℝ)*D < z := by exact_mod_cast (of_decide_eq_true ht : k*D < z)
    rw [he,hz,mul_assoc,mul_assoc,mul_lt_mul_right pos] at hm
    exact fun hx => le_of_not_gt fun h => (not_le.mpr hm) (hx.trans (hnear h))
  · have hm : (z : ℝ) < k*(D : ℝ) := by exact_mod_cast (of_decide_eq_true ht : z < k*D)
    rw [he,hz,mul_assoc,mul_assoc,mul_lt_mul_right pos] at hm
    exact fun hx => le_of_not_gt fun h => (not_le.mpr hm) ((hnear h).trans hx)

end Binary64Order
section Verification

variable {F : Type} {bits : F → Word} {X : Box F n} {p : Params n h k} {t : ℝ}
  {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
  {d v : Fin k → F} {c T : F} {G : Table F (Coord n h k)} {sides : Corners n}

noncomputable def decode (bits : F → Word) (a : F) := Binary64.real (bits a)

private theorem read_eq {a : F} {z : ℝ} (ha : decode bits a = some z) :
    (units bits a : ℝ) = z * scale := by
  obtain ⟨i,hi,he⟩ := shifted_exact ha
  simpa only [units,hi,Option.getD_some] using he

theorem model_rep (hm : GradientAffine.Model (decode bits) p t W b U d v c T) :
    Represents scale (model bits W b U d v c T) p t := by
  refine ⟨fun j i => read_eq (hm.weights j i),fun j => read_eq (hm.biases j),
    fun l j => read_eq (hm.second l j),fun l => read_eq (hm.offsets l),
    fun l => read_eq (hm.readout l),?_⟩
  change ((units bits c - units bits T : Int) : ℝ) = _
  rw [Int.cast_sub,read_eq hm.bias,read_eq hm.target,sub_mul]

variable {m : Model n h k}

private theorem lift_rep (hm : Represents scale m p t) (D : Int) :
    Represents ((scale*D : Int):ℝ) (liftModel m D) p t := by
  constructor <;> intros <;>
    simp only [liftModel,Int.cast_mul,hm.weights,hm.biases,hm.second,hm.offsets,
      hm.readout,hm.offset,mul_assoc]

/-- A checked point need not be representable in binary64, or even dyadic. -/
theorem score_sound (hm : Represents scale m p t) (hx : (domain (decode bits) X).Nonempty)
    {s} {xs : List (Point n)} (hs : s ∈ scores m (box bits X) xs) :
    ∃ y ∈ domain (decode bits) X, 0 < (s.divisor : ℝ) ∧
      ∀ q, (s.value q:ℝ) = q.get (ReluTwoHidden.gradient p y t) * scale * s.divisor := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  have ok := (List.mem_filter.mp hw).2
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,box] at ok
  have hd : 0 < (w.den:ℝ) := by exact_mod_cast ok.1
  let R := scale*w.den
  have hr : 0 < (R:ℝ) := by
    unfold R
    rw [Int.cast_mul]
    exact mul_pos scale_pos hd
  let y := fun i : Fin n => ((w.num[i]:Int):ℝ) / R
  have eq (i : Fin n) : ((w.num[i]:Int):ℝ) = y i * R := (div_mul_cancel₀ _ hr.ne').symm
  obtain ⟨x,hx⟩ := hx
  refine ⟨y,?_,?_,?_⟩
  · intro i
    obtain ⟨l,u,hl,hu,_⟩ := hx i
    have ab : (units bits (X i).lo:ℝ)*w.den ≤ ((w.num[i]:Int):ℝ) ∧
        ((w.num[i]:Int):ℝ) ≤ (units bits (X i).hi:ℝ)*w.den := by
      exact_mod_cast ok.2 i (List.mem_finRange i)
    rw [read_eq hl,read_eq hu,eq,mul_assoc l,mul_assoc u,← Int.cast_mul] at ab
    exact ⟨_,_,hl,hu,(mul_le_mul_right hr).mp ab.1,(mul_le_mul_right hr).mp ab.2⟩
  · change 0 < ((w.den*R^6 : Int):ℝ)
    rw [Int.cast_mul,Int.cast_pow]
    exact mul_pos hd (pow_pos hr 6)
  · intro q
    change ((gradient R (liftModel m w.den) (fun i => w.num[i])).get q : ℝ) =
      _ * _ * ((w.den*R^6:Int):ℝ)
    rw [gradient_exact hr (lift_rep hm _) eq]
    simp only [R,Int.cast_mul,Int.cast_pow]
    ring

/-- Least by inclusion among all closed finite binary64 enclosures.
Signed zeros denote the same real endpoint. -/
def Tightest (P : Bounds Word) (values : Set ℝ) : Prop :=
  ∃ l u, Binary64.real P.lo = some l ∧ Binary64.real P.hi = some u ∧
    values ⊆ Set.Icc l u ∧ ∀ v w a b, Binary64.real v = some a → Binary64.real w = some b →
      values ⊆ Set.Icc a b → a ≤ l ∧ u ≤ b

open Binary64Key in
private theorem key_range (w : Nat) : finite w = true ↔ w < 2^64 ∧
    signBit - 0x7ff0000000000000 < key w ∧ key w < signBit + 0x7ff0000000000000 := by
  simp only [finite,decide_eq_true_eq,key,signBit]
  split <;> omega

open Binary64Key in
private theorem inward {lo hi : Word} {l u : ℝ}
    (hl : Binary64.real lo = some l) (hu : Binary64.real hi = some u) (h : l < u) :
    ∃ r s, Binary64.real (neighbor true lo) = some r ∧
      Binary64.real (neighbor false hi) = some s ∧ l < r ∧ s < u := by
  have lt : key lo < key hi := lt_of_not_ge (mt (order hu hl).mp (not_le.mpr h))
  obtain ⟨q,hq,_⟩ := unpack hl
  obtain ⟨p,hp,_⟩ := unpack hu
  have lrange := (key_range lo).mp ((finite_iff lo).mpr ⟨q,hq⟩)
  have urange := (key_range hi).mp ((finite_iff hi).mpr ⟨p,hp⟩)
  obtain ⟨h₁,k₁⟩ := step true hl
  obtain ⟨h₂,k₂⟩ := step false hu
  change key (neighbor true lo) = key lo + 1 at k₁
  change key (neighbor false hi) + 1 = key hi at k₂
  obtain ⟨a,ha⟩ := (finite_iff _).mp ((key_range _).mpr ⟨h₁,by omega⟩)
  obtain ⟨b,hb⟩ := (finite_iff _).mp ((key_range _).mpr ⟨h₂,by omega⟩)
  have hr : Binary64.real (neighbor true lo) = some a := by simp [Binary64.real,ha]
  have hs : Binary64.real (neighbor false hi) = some b := by simp [Binary64.real,hb]
  exact ⟨_,_,hr,hs,lt_of_not_ge (mt (order hr hl).mpr (by omega)),
    lt_of_not_ge (mt (order hu hs).mpr (by omega))⟩

/-- Necessary and sufficient for a nonempty enclosed range. A singleton
already suffices. Otherwise each one-step contraction must exclude some
value, possibly at different inputs. No attained extrema are assumed. -/
theorem tightest_iff {P : Bounds Word} {V : Set ℝ} {l u : ℝ}
    (hl : Binary64.real P.lo = some l) (hu : Binary64.real P.hi = some u)
    (hne : V.Nonempty) (hv : V ⊆ Set.Icc l u) :
    Tightest P V ↔ l = u ∨ ∃ r s,
      Binary64.real (neighbor true P.lo) = some r ∧
      Binary64.real (neighbor false P.hi) = some s ∧
      (∃ x ∈ V, x < r) ∧ (∃ y ∈ V, s < y) := by
  obtain ⟨z,hz⟩ := hne
  have hz' := hv hz
  constructor
  · rintro ⟨a,b,ha,hb,_,least⟩
    cases Option.some.inj (hl.symm.trans ha)
    cases Option.some.inj (hu.symm.trans hb)
    rcases (hz'.1.trans hz'.2).eq_or_lt with h | h
    · exact Or.inl h
    obtain ⟨r,s,hr,hs,h₁,h₂⟩ := inward hl hu h
    refine Or.inr ⟨r,s,hr,hs,?_,?_⟩
    · by_contra! hn
      exact (not_le.mpr h₁) (least _ _ _ _ hr hu (fun x hx => ⟨hn x hx,(hv hx).2⟩)).1
    · by_contra! hn
      exact (not_le.mpr h₂) (least _ _ _ _ hl hs (fun y hy => ⟨(hv hy).1,hn y hy⟩)).2
  · intro h
    refine ⟨_,_,hl,hu,hv,?_⟩
    intro i j a b hi hj hab
    rcases h with h | ⟨r,s,hr,hs,⟨x,hx,hxr⟩,⟨y,hy,hsy⟩⟩
    · have := hab hz
      exact ⟨by linarith [this.1,hz'.2],by linarith [this.2,hz'.1]⟩
    exact ⟨le_of_not_gt fun ha => (not_le.mpr hxr) ((nearest hl hi hr ha).trans (hab hx).1),
      le_of_not_gt fun hb => (not_le.mpr hsy) ((hab hy).2.trans (nearest hu hj hs hb))⟩

variable {ok : (Fin n → ℝ) → Prop}

theorem verdict_sound (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hx : (domain (decode bits) X).Nonempty)
    (hp : Sound (decode bits) ok (fun y q => q.get (ReluTwoHidden.gradient p y t)) X G)
    (q : Coord n h k)
    (hc : (verdict bits (model bits W b U d v c T) X sides G).get q = true) :
    Tightest (raw bits (G q).box)
      ((fun y => q.get (ReluTwoHidden.gradient p y t)) '' domain (decode bits) X) := by
  have ⟨x,hx'⟩ := hx
  obtain ⟨l,u,hl,hu,_⟩ := hp.bounds x hx' q
  refine ⟨_,_,hl,hu,?_,?_⟩
  · rintro z ⟨y,hy,rfl⟩
    obtain ⟨a,b,ha,hb,h⟩ := hp.bounds y hy q
    cases Option.some.inj (hl.symm.trans ha)
    cases Option.some.inj (hu.symm.trans hb)
    exact h
  · intro i j a b hi hj hab
    simp only [verdict,check,Bool.and_eq_true,List.any_eq_true] at hc
    obtain ⟨⟨s,hs,ls⟩,⟨r,hr,ur⟩⟩ := hc
    obtain ⟨y,hy,ds,es⟩ := score_sound (model_rep hm) hx hs
    obtain ⟨z,hz,dr,er⟩ := score_sound (model_rep hm) hx hr
    exact ⟨(excludes_sound hl hi ds (es q) ls) (hab ⟨y,hy,rfl⟩).1,
           (excludes_sound hu hj dr (er q) ur) (hab ⟨z,hz,rfl⟩).2⟩

theorem mem_coordinates (q : Coord n h k) : q ∈ coordinates n h k := by
  cases q <;> simp [coordinates,List.mem_flatMap]

private theorem all_true {A : Type} (f : A → Id Bool) (xs : List A)
    (h : xs.allM f = true) : ∀ a ∈ xs, f a = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : f a <;> simp [List.allM,Bind.bind,ha,Pure.pure] at h
    exact fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha) (ih h b)

variable {e : DirectedGradient.Engine F Id} {tol : F} {ε : ℝ}

/-- A stop certifies the requested tolerance or finite-format optimality
for each coordinate. Optimality alone makes no tolerance claim. -/
theorem done_sound (s : DirectedGradient.Valid (decode bits) e)
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (ht : decode bits tol = some ε) (hn : 0 ≤ ε)
    (hx : (domain (decode bits) X).Nonempty)
    (hp : Sound (decode bits) ok (fun y q => q.get (ReluTwoHidden.gradient p y t)) X G)
    (hc : done e tol G (verdict bits (model bits W b U d v c T) X sides G).get = true)
    (q : Coord n h k) :
    let values := (fun y => q.get (ReluTwoHidden.gradient p y t)) '' domain (decode bits) X
    Accurate (decode bits) (G q).box values ε ∨ Tightest (raw bits (G q).box) values := by
  unfold done at hc
  have hq := all_true _ _ hc q (mem_coordinates q)
  split at hq
  · exact Or.inr (verdict_sound hm hx hp q ‹_›)
  · exact Or.inl (accurate s ht hn hx hp q hq)

open ReluTwoHidden (loss pairing)
open HardwareIntervalOps (OpSound)

/-- Apply the test to a successful adaptive low-rank evaluation. The
subdivision plan and the sample proposals are arbitrary. -/
theorem sampling_optimal {divide : GradientQuadratic.Divide F Id}
    {finite : F → Bool} {suggest : Suggest F (Coord n h k) n}
    {plan : Box F n → Option (Table F (Coord n h k)) → Id (Option (Fin n))}
    {pick : Box F n → Option (Fin n)} {cap : ℕ}
    (s : DirectedGradient.Valid (decode bits) e)
    (sf : FiniteSound (decode bits) finite) (sd : OpSound (decode bits) divide (· / ·))
    (hm : GradientAffine.Model (decode bits) p t W b U d v c T)
    (hx : (domain (decode bits) X).Nonempty)
    (hr : walkSampling e finite suggest sides
      (GradientLowRank.evaluate e divide pick W b U d v c T) plan cap X = some G)
    (q : Coord n h k)
    (hc : (verdict bits (model bits W b U d v c T) X sides G).get q = true) :
    (∀ y ∈ domain (decode bits) X,
      HasFDerivAt (loss y t) (pairing (ReluTwoHidden.gradient p y t)) p) ∧
    Tightest (raw bits (G q).box)
      ((fun y => q.get (ReluTwoHidden.gradient p y t)) '' domain (decode bits) X) := by
  have hp := sampling_sound s sf (GradientLowRank.evaluate_sound (pick := pick) s sd hm)
    (suggest := suggest) (sides := sides) (plan := plan) hx cap G hr
  exact ⟨hp.valid,verdict_sound hm hx hp q hc⟩

end Verification
end GeneralizedIntervalArithmetic.GradientOptimal
