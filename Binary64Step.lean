import GradientOptimal

namespace GeneralizedIntervalArithmetic.Binary64Step
open Binary64 (Word)
open GradientOptimal (neighbor)

/-- The default is only for evaluating a proposal. The checker requires
successful finite decoding of every word used in a proof. -/
def value (w : Word) : ℚ := (Binary64.decode w).getD 0

/-- Unique nearest finite value, with the two signed zeros identified.
Midpoint ties require a separate rule and are left inconclusive. -/
def StrictNearest (x : ℝ) (w : Word) : Prop :=
  Binary64.real w = some (value w : ℝ) ∧
  ∀ v y, Binary64.real v = some y → y ≠ (value w : ℝ) →
    |x - (value w : ℝ)| < |x - y|

def check (b : QInterval) (w : Word) : Bool :=
  match Binary64.decode (neighbor false w), Binary64.decode w,
      Binary64.decode (neighbor true w) with
  | some l, some a, some u => decide (l+a < 2*b.lo ∧ 2*b.hi < a+u)
  | _,_,_ => false

theorem check_sound {b : QInterval} {x : ℝ} (hx : b.Contains x) {w : Word}
    (hc : check b w = true) : StrictNearest x w := by
  unfold check at hc
  split at hc <;> try contradiction
  rename_i l a u el ea eu
  have h := of_decide_eq_true hc
  have hw : Binary64.real w = some (a : ℝ) := by simp [Binary64.real,ea]
  have hl : Binary64.real (neighbor false w) = some (l : ℝ) := by simp [Binary64.real,el]
  have hu : Binary64.real (neighbor true w) = some (u : ℝ) := by simp [Binary64.real,eu]
  have lo : (l : ℝ) + a < 2 * b.lo := by exact_mod_cast h.1
  have hi : 2 * (b.hi : ℝ) < a + (u : ℝ) := by exact_mod_cast h.2
  unfold StrictNearest
  rw [show value w = a by simp [value,ea]]
  refine ⟨hw,?_⟩
  intro v y hv ne
  rcases lt_or_gt_of_ne ne with he | he
  · have hy : y ≤ (l : ℝ) := GradientOptimal.nearest hw hv hl he
    apply lt_of_lt_of_le _ (le_abs_self (x-y))
    rw [abs_lt]
    constructor <;> linarith [hx.1]
  · have hy : (u : ℝ) ≤ y := GradientOptimal.nearest hw hv hu he
    apply lt_of_lt_of_le _ (neg_le_abs (x-y))
    rw [abs_lt]
    constructor <;> linarith [hx.2]

/-- Candidate generator in minimum-subnormal units. Its result is
untrusted until checked, including the overflow sentinel. -/
def propose (q : ℚ) : Word :=
  (GradientInterior.nearestWord (q.num * GradientOptimal.scale) q.den).getD (2^64)

structure Trace where
  initial : Word
  gradient : Word
  scaled : Word
  updated : Word
  deriving BEq

/-- Round the batch derivative once, halve it, then subtract it from
the stored parameter. Each coordinate uses the same old network. -/
def suggest (w : Word) (g : QInterval) : Trace :=
  let d := propose g.lo
  let s := propose (value d / 2)
  ⟨w,d,s,propose (value w - value s)⟩

def verify (p : ℚ) (g : QInterval) (t : Trace) : Bool :=
  check (.point p) t.initial && check g t.gradient &&
    decide (Binary64.decode t.scaled = some (value t.gradient / 2)) &&
    check (.point (value t.initial - value t.scaled)) t.updated

def Valid (p g : ℝ) (t : Trace) : Prop :=
  StrictNearest p t.initial ∧ StrictNearest g t.gradient ∧
    Binary64.real t.scaled = some ((1/2 : ℝ) * value t.gradient) ∧
    StrictNearest ((value t.initial : ℝ) - (1/2 : ℝ) * value t.gradient) t.updated

theorem verify_sound (p : ℚ) {b : QInterval} {d : ℝ} (hd : b.Contains d) {t : Trace}
    (hv : verify p b t = true) : Valid p d t := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hp,hg⟩,hs⟩,hr⟩ := hv
  refine ⟨check_sound ⟨le_rfl,le_rfl⟩ hp,check_sound hd hg,?_,check_sound ?_ hr⟩
  · simp [Binary64.real,hs,div_eq_mul_inv,mul_comm]
  · have he : value t.scaled = value t.gradient / 2 := by simp [value,hs]
    simp [QInterval.Contains,QInterval.point,he,div_eq_mul_inv,mul_comm]

end GeneralizedIntervalArithmetic.Binary64Step
