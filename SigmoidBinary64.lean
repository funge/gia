import SigmoidGradient
import GradientBoundary

namespace GeneralizedIntervalArithmetic.SigmoidBinary64
open SigmoidBackprop
open Binary64 (Word)
open HardwareAddition (Bounds)
open GradientOptimal (scale scale_pos Lookup)
open GradientBoundary (ratio ratio_val)

variable {n h : ℕ}

/-- Adapt unscaled rationals to the existing S⁷ endpoint checker.
No floating-point exp, sigmoid or intermediate rounding is assumed. -/
def outward (b : QInterval) : Option (Bounds Word) :=
  GradientRational.rounded id id [ratio (b.lo * (scale:ℚ)^7),ratio (b.hi * (scale:ℚ)^7)]

theorem outward_sound {b : QInterval} {x : ℝ} (hx : b.Contains x)
    {B : Bounds Word} (hr : outward b = some B) : HardwareAddition.Contains Binary64.real B x := by
  obtain ⟨l,u,hl,hu,hc⟩ := GradientRational.rounded_sound hr
  have lo := (hc _ List.mem_cons_self).1
  have hi := (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
  simp only [ratio_val,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast] at lo hi
  have pos := pow_pos scale_pos 7
  exact ⟨_,_,hl,hu,((mul_le_mul_right pos).mp lo).trans hx.1,
    hx.2.trans ((mul_le_mul_right pos).mp hi)⟩

/-- Sufficient for pointwise optimality. Every real in b must rule
out moving either endpoint one representable number inward. -/
def separated (b : QInterval) (B : Bounds Word) : Bool :=
  if B.lo = B.hi then true else
    match Binary64.decode (GradientOptimal.neighbor true B.lo),
        Binary64.decode (GradientOptimal.neighbor false B.hi) with
    | some r, some s => decide (b.hi < r ∧ s < b.lo)
    | _,_ => false

theorem separated_sound {b : QInterval} {x : ℝ} (hx : b.Contains x)
    {B : Bounds Word} (hr : HardwareAddition.Contains Binary64.real B x) (hs : separated b B = true) :
    GradientOptimal.Tightest B {x} := by
  obtain ⟨l,u,hl,hu,lc,cu⟩ := hr
  apply (GradientOptimal.tightest_iff hl hu (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.mpr ⟨lc,cu⟩)).mpr
  unfold separated at hs
  split at hs
  · rename_i eq
    rw [eq,hu] at hl
    exact .inl (Option.some.inj hl.symm)
  split at hs <;> try contradiction
  rename_i r s er es
  have h := of_decide_eq_true hs
  exact .inr ⟨r,s,by simp [Binary64.real,er], by simp [Binary64.real,es],
    ⟨x,rfl,hx.2.trans_lt (Rat.cast_lt.mpr h.1)⟩,x,rfl,(Rat.cast_lt.mpr h.2).trans_le hx.1⟩

/-- Check a supplied word pair directly. The certificate producer need
not be reduced in the kernel or trusted to round correctly. -/
def verify (b : QInterval) (B : Bounds Word) : Bool :=
  match Binary64.decode B.lo, Binary64.decode B.hi with
  | some l, some u => decide (l ≤ b.lo ∧ b.hi ≤ u) && separated b B
  | _,_ => false

theorem verify_sound {b : QInterval} {x : ℝ} (hx : b.Contains x)
    {B : Bounds Word} (hv : verify b B = true) :
    GradientOptimal.Tightest B {x} := by
  unfold verify at hv
  split at hv <;> try contradiction
  rename_i l u el eu
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  apply separated_sound hx _ hv.2
  exact ⟨l,u,by simp [Binary64.real,el],by simp [Binary64.real,eu],
    (Rat.cast_le.mpr hv.1.1).trans hx.1,hx.2.trans (Rat.cast_le.mpr hv.1.2)⟩

def finish (tight : Bool) (b : QInterval) : Option (Bounds Word) := do
  let B ← outward b
  if tight && !separated b B then none else some B

theorem finish_sound {b : QInterval} {x : ℝ} (hx : b.Contains x)
    {B : Bounds Word} {tight : Bool} (hr : finish tight b = some B) :
    HardwareAddition.Contains Binary64.real B x ∧
      (tight = true → GradientOptimal.Tightest B {x}) := by
  unfold finish at hr
  cases e : outward b with
  | none => simp [e] at hr
  | some r =>
    rw [e] at hr
    change (if tight && !separated b r then none else some r) = some B at hr
    split at hr
    · contradiction
    rename_i h
    cases Option.some.inj hr
    exact ⟨outward_sound hx e,fun ht => separated_sound hx (outward_sound hx e) (by simpa [ht] using h)⟩

inductive Coord (n h : ℕ) where
  | prediction
  | direct (i : Fin n)
  | weight (j : Fin h) (i : Fin n)
  | bias (j : Fin h)
  | readout (j : Fin h)
  | offset
  deriving DecidableEq

def select {α : Type} (y : α) (g : Params α n h) : Coord n h → α
  | .prediction => y
  | .direct i => g.1 i
  | .weight j i => g.2.1 j i
  | .bias j => g.2.2.1 j
  | .readout j => g.2.2.2.1 j
  | .offset => g.2.2.2.2

/-- A failed rounding for one coordinate leaves the others available. -/
@[inline]
def table (degree bits : ℕ) (p : Params ℚ n h) (X : Fin n → QInterval) (target : ℚ)
    (tight : Bool := false) :
    Lookup (Coord n h) (Option (Bounds Word)) :=
  let r := SigmoidGradient.run degree bits p X target
  ⟨fun q => finish tight (select r.prediction r.grad q)⟩

theorem select_sound (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : IntervalDotProduct.InBox X x) (target : ℚ) (q : Coord n h) :
    let r := SigmoidGradient.run degree bits p X target
    let θ := SigmoidGradient.real p
    (select r.prediction r.grad q).Contains (select (predict θ x) (gradient θ x target) q) := by
  obtain ⟨y,w,u,b,v,c⟩ := SigmoidGradient.run_sound degree bits p hx target
  cases q with
  | prediction => exact y
  | direct i => exact w i
  | weight j i => exact u j i
  | bias j => exact b j
  | readout j => exact v j
  | offset => exact c

theorem table_sound (degree bits : ℕ) (p : Params ℚ n h) {X : Fin n → QInterval}
    {x : Fin n → ℝ} (hx : IntervalDotProduct.InBox X x) (target : ℚ) (tight : Bool := false) :
    let θ := SigmoidGradient.real p
    let g := gradient θ x target
    HasFDerivAt (loss x target) (pairing g) θ ∧
    ∀ q B, (table degree bits p X target tight).get q = some B →
      HardwareAddition.Contains Binary64.real B (select (predict θ x) g q) ∧
        (tight = true → GradientOptimal.Tightest B {select (predict θ x) g q}) := by
  exact ⟨hasFDerivAt_loss _ _ _,fun q _ hr => finish_sound (select_sound degree bits p hx target q) hr⟩

end GeneralizedIntervalArithmetic.SigmoidBinary64
