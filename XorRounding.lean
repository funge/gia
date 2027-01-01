import XorStoredPeak

namespace GeneralizedIntervalArithmetic.XorRounding
open XorGrid (Five State words stored zip all pos)
open XorFast (Q wb adv fits updates)
open SigmoidXorStep (L read)
open SigmoidXorBatch (X Y)
open SigmoidBatch (grad)

/-- The real component of a replay state is unused for stored arithmetic. -/
def state (v : Five Binary64.Word) : State := (XorFast.init.1,v)

-- The three word vectors are inputs. The separate arithmetic run
-- connects them to the printed initial parameters.
def left := state ⟨13850243920643513527,13846506721506783938,4617655199948335264,
  13854849652336840414,4629840629040888271⟩
def turn := state ⟨13850243920643522133,13846506721506786980,4617655199948338316,
  13854849652336848978,4629840629040894721⟩
def right := state ⟨13850243920643530738,13846506721506790022,4617655199948341368,
  13854849652336857542,4629840629040901171⟩

def transition (s t : State) : Prop :=
  ∀ i : Fin 7, (updates s i).initial = words s i ∧ (updates s i).updated = words t i ∧
    Binary64Step.ValidEven (read (stored s) i)
      (read (grad .sum X Y (stored s)) i) (updates s i)

def check (s t : State) := fits s && all (zip (XorFast.valid Q) s.2 (wb s).2) &&
  decide ((adv s).2 = t.2)

-- The long replay's chk also requires tight reports of strict loss
-- decrease. Separate the arithmetic so it can cover a stationary step.
theorem sound {s t : State} (h : check s t = true) : transition s t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨f,a⟩,e⟩ := h
  obtain ⟨d,w,b,v,c⟩ := (XorFast.batch (XorFast.stored_box f)).2
  rw [XorFast.valid_eq] at a
  simp only [all,zip,Bool.and_eq_true] at a
  obtain ⟨⟨⟨⟨hd,hw⟩,hb⟩,hv⟩,hc⟩ := a
  intro i
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> rfl
  · unfold words; rw [← e]; fin_cases i <;> rfl
  · unfold updates
    rw [XorFast.trace_eq]
    fin_cases i
    · exact XorGrid.valid_sound (d 0) hd
    · exact XorGrid.valid_sound (d 1) hd
    · exact XorGrid.valid_sound (w 0) hw
    · exact XorGrid.valid_sound (w 1) hw
    · exact XorGrid.valid_sound b hb
    · exact XorGrid.valid_sound v hv
    · exact XorGrid.valid_sound c hc

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

theorem local_steps : transition left turn ∧ transition turn right :=
  ⟨sound (by decide +kernel),sound (by decide +kernel)⟩

/-- The upper corner of the coarse terminal box is itself fixed.
This witness need not be the orbit's final state. -/
def corner := state ⟨13852959658779091898,13847238814692449710,4618434353760328473,
  13857562715350484354,4631876177237173556⟩

theorem fixed_corner : transition corner corner := sound (by decide +kernel)

noncomputable def loss (s : State) := L (stored s)

private theorem lt (s t : State) (i j : ℕ)
    (hs : fits s = true) (ht : fits t = true)
    (test : (i:ℤ)*(wb s).1.2 < (j:ℤ)*(wb t).1.1) :
    (i:ℝ)*loss s < (j:ℝ)*loss t := by
  have sep : (i:ℝ)*(wb s).1.2 < (j:ℝ)*(wb t).1.1 := by exact_mod_cast test
  apply lt_of_mul_lt_mul_right _ (pos Q).le
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (XorFast.stored_loss hs).2 (Nat.cast_nonneg i)).trans_lt
    (sep.trans_le (mul_le_mul_of_nonneg_left (XorFast.stored_loss ht).1 (Nat.cast_nonneg j)))

theorem reversal :
    32654634628 * loss turn < 32654634627 * loss left ∧
    32654634628 * loss turn < 32654634629 * loss right ∧
    loss right < loss turn ∧ loss turn < loss left := by
  have a : fits left = true := by decide +kernel
  have b : fits turn = true := by decide +kernel
  have c : fits right = true := by decide +kernel
  have h := lt turn left 32654634628 32654634627 b a (by decide +kernel)
  have k := lt turn right 32654634628 32654634629 b c (by decide +kernel)
  have u := lt right turn 1 1 c b (by decide +kernel)
  have v := lt turn left 1 1 b a (by decide +kernel)
  norm_num at h k u v
  exact ⟨h,k,u,v⟩

/-- One coordinate after removing its guaranteed integer increment per step.
The two implications allow either rounding result at the switching threshold. -/
theorem switching (y : ℕ → ℝ) (a l A h w : ℝ) (sl : l ≤ 1) (sh : 0 ≤ h)
    (init : 0 ≤ y 0 ∧ y 0 ≤ w) (n : ℕ)
    (step : ∀ i ≤ n, (y (i+1) = y i ∧ a+l*i ≤ y i) ∨
      (y (i+1) = y i+1 ∧ y i ≤ A+h*i)) :
    min ((n:ℝ)+1) (a+l*n) ≤ y (n+1) ∧ y (n+1) ≤ max w (A+1+h*n) := by
  simp only [min_le_iff, le_max_iff]
  induction n with
  | zero =>
    have s := step 0 le_rfl
    norm_num at s ⊢
    rcases s with ⟨e,b⟩ | ⟨e,b⟩
    · exact ⟨Or.inr (by linarith),Or.inl (by linarith [init.2])⟩
    · exact ⟨Or.inl (by linarith [init.1]),Or.inr (by linarith)⟩
  | succ n ih =>
    obtain ⟨lower,upper⟩ := ih (fun i hi => step i (Nat.le_succ_of_le hi))
    have s := step (n+1) le_rfl
    push_cast at s ⊢
    rcases s with ⟨e,b⟩ | ⟨e,b⟩
    · refine ⟨Or.inr (by linarith),?_⟩
      rcases upper with u | u
      · left; linarith
      · right; linarith
    · refine ⟨?_,Or.inr (by linarith)⟩
      rcases lower with u | u
      · left; linarith
      · right; linarith

/-- In a deterministic orbit, a bounded integer rank increasing on every
change gives a deadline for permanent stationarity, even if some coordinates
skip many updates before moving again. -/
theorem settle {α : Type*} (s : ℕ → α) (f : α → α) (rank : α → ℕ) (B : ℕ)
    (step : ∀ n, s (n+1) = f (s n)) (cap : ∀ n, rank (s n) ≤ B)
    (rises : ∀ n, s (n+1) ≠ s n → rank (s n) < rank (s (n+1))) :
    ∃ k ≤ B, ∀ j ≥ k, s j = s k := by
  by_cases h : ∃ k ≤ B, s (k+1) = s k
  · obtain ⟨k,hk,e⟩ := h
    refine ⟨k,hk,?_⟩
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih => rw [step, ih, ← step, e]
  · push_neg at h
    have lb : ∀ k ≤ B+1, k ≤ rank (s k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact (ih (by omega)).trans_lt (rises k (h k (by omega)))
    have := lb (B+1) le_rfl
    have := cap (B+1)
    omega

end GeneralizedIntervalArithmetic.XorRounding
