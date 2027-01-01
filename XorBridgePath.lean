import XorTail
import XorBridgeStep

namespace GeneralizedIntervalArithmetic.XorBridge
open XorTail
noncomputable section

-- A path covers a trajectory up to its first crossing of the right
-- boundary. It also covers one that never crosses that boundary.
def Path (a b : Slab) := ∃ B : Frame → Prop,
  (∀ p, a.holds p → B p) ∧
  ∀ p, B p → p.next.S < p.S ∧ (B p.next ∨ b.exitBox p.next)

theorem single {a : Slab} (h : a.valid = true) : Path a a :=
  ⟨a.holds,fun _ => id,fun _ => Slab.step h⟩

theorem Path.join {a b c d : Slab} (l : Path a b) (r : Path c d) (h : b.link c = true) :
    Path a d := by
  obtain ⟨B,enter,advance⟩ := l
  obtain ⟨C,take,carry⟩ := r
  refine ⟨fun p => B p ∨ C p,fun p e => .inl (enter p e),?_⟩
  rintro p (u|u)
  · obtain ⟨s,k|k⟩ := advance p u
    · exact ⟨s,.inl (.inl k)⟩
    · exact ⟨s,.inl (.inr (take _ (Slab.transfer h k)))⟩
  · obtain ⟨s,k⟩ := carry p u
    exact ⟨s,k.imp_left Or.inr⟩

theorem Path.descends {a b : Slab} (path : Path a b)
    (start : a.holds (state 100000)) (finish : ∀ p, b.exitBox p → p.Region) :
    XorPeak.AfterReplay := by
  obtain ⟨B,enter,advance⟩ := path
  apply after_of_bridge B (enter _ start)
  intro p hp
  obtain ⟨d,q⟩ := advance _ hp
  exact .inr ⟨d,q.imp_right (finish _)⟩

def connected (a : Slab) : List Slab → Bool
  | [] => true
  | b :: rest => a.link b && connected b rest

def last (a : Slab) : List Slab → Slab
  | [] => a
  | b :: rest => last b rest

theorem segment {a : Slab} {xs : List Slab} (checked : (a :: xs).all Slab.valid = true)
    (links : connected a xs = true) : Path a (last a xs) := by
  induction xs generalizing a with
  | nil => exact single (Bool.and_eq_true_iff.mp (List.all_cons ▸ checked)).1
  | cons b xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at checked
    rw [connected,Bool.and_eq_true] at links
    exact (single checked.1).join (ih checked.2 links.2) links.1

noncomputable def blank : Slab := ⟨0,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
def first (xs : List Slab) := xs.headD blank
def finalSlab (xs : List Slab) := last (first xs) xs.tail

def linked (xs : List Slab) : Bool :=
  match xs with
  | [] => false
  | a :: rest => connected a rest

theorem block {xs : List Slab} (checked : xs.all Slab.valid = true)
    (links : linked xs = true) : Path (first xs) (finalSlab xs) := by
  cases xs with
  | nil => contradiction
  | cons _ _ => exact segment checked links

end
end GeneralizedIntervalArithmetic.XorBridge
