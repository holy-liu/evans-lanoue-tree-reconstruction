import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! A finite cut model for the late observation identity. The inputs
are leaf sets below each edge of the rooted tree, assigned to the
incident arm that contains the edge. Any nonempty sample is allowed. -/
open Finset
namespace ArmCuts
noncomputable section
variable {L E I : Type} [DecidableEq L] [DecidableEq I]
variable (edges : Finset E) (side : E → Finset L) (weight : E → ℝ)

/-- Rooted missing length. -/
def rooted (s : Finset L) : ℝ :=
  ∑ e ∈ edges, if Disjoint s (side e) then weight e else 0

/-- Missing length for the unrooted span of a nonempty set.
All leaves on one side of the cut means that edge is missing. -/
def free (s : Finset L) : ℝ :=
  ∑ e ∈ edges, if Disjoint s (side e) ∨ s ⊆ side e then weight e else 0

theorem equal_of_not_inside (s : Finset L) (h : ∀ e ∈ edges, ¬s ⊆ side e) :
    free edges side weight s = rooted edges side weight s := by
  unfold free rooted
  refine sum_congr rfl fun e he => ?_
  simp [h e he]

theorem large_sample (s : Finset L) (n : ℕ)
    (cap : ∀ e ∈ edges, 2*(side e).card ≤ n) (big : n < 2*s.card) :
    free edges side weight s = rooted edges side weight s := by
  apply equal_of_not_inside
  intro e he h
  have a := card_le_card h
  have b := cap e he
  omega

theorem same_loss (a b : Finset L) (n : ℕ)
    (cap : ∀ e ∈ edges, 2*(side e).card ≤ n)
    (ha : n < 2*a.card) (hb : n < 2*b.card) :
    free edges side weight a - free edges side weight b =
    rooted edges side weight a - rooted edges side weight b := by
  rw [large_sample edges side weight a n cap ha,
      large_sample edges side weight b n cap hb]

variable (arms : Finset I) (branch : I → Finset L) (belongs : E → I)

def block (i : I) := edges.filter (fun e => belongs e = i)

/-- Every correction localizes to one arm. All edges outside that arm
are charged their full weight in both missing lengths. -/
theorem localized (s : Finset L) (i : I)
    (sub : s ⊆ branch i)
    (lam : ∀ e ∈ edges, side e ⊆ branch (belongs e))
    (sep : ∀ a b, a ≠ b → Disjoint (branch a) (branch b)) :
    let p := block edges belongs i
    let rest := ∑ e ∈ edges.filter (fun e => ¬belongs e = i), weight e
    rooted edges side weight s = rooted p side weight s + rest ∧
    free edges side weight s = free p side weight s + rest := by
  have out : ∀ e ∈ edges.filter (fun e => ¬belongs e = i), Disjoint s (side e) := by
    intro e he
    obtain ⟨h,ne⟩ := mem_filter.mp he
    exact (sep i (belongs e) (Ne.symm ne)).mono sub (lam e h)
  dsimp only
  unfold rooted free block
  constructor
  · rw [← sum_filter_add_sum_filter_not edges (fun e => belongs e = i)]
    congr 1
    exact sum_congr rfl fun e he => if_pos (out e he)
  · rw [← sum_filter_add_sum_filter_not edges (fun e => belongs e = i)]
    congr 1
    exact sum_congr rfl fun e he => if_pos (Or.inl (out e he))

/-- A selected set cannot contribute to two arms. Applied to the
exponential length test this identity gives the additive correction
that is later multiplied by the common ordered loss record. -/
theorem correction (s : Finset L) (hs : s.Nonempty) (test : ℝ → ℝ)
    (dom : ∀ e ∈ edges, belongs e ∈ arms)
    (lam : ∀ e ∈ edges, side e ⊆ branch (belongs e))
    (sep : ∀ a b, a ≠ b → Disjoint (branch a) (branch b)) :
    test (rooted edges side weight s) - test (free edges side weight s) =
    ∑ i ∈ arms, if s ⊆ branch i then
      let p := block edges belongs i
      let r := ∑ e ∈ edges.filter (fun e => ¬belongs e = i), weight e
      test (rooted p side weight s + r) - test (free p side weight s + r)
      else 0 := by
  by_cases hit : ∃ i ∈ arms, s ⊆ branch i
  · obtain ⟨i,hi,h⟩ := hit
    have unique : ∀ j ∈ arms, j ≠ i → ¬s ⊆ branch j := by
      intro j _ ne sub
      obtain ⟨x,hx⟩ := hs
      exact disjoint_left.mp (sep j i ne) (sub hx) (h hx)
    rw [sum_eq_single_of_mem i hi (fun j hj ne => if_neg (unique j hj ne)), if_pos h]
    obtain ⟨a,b⟩ := localized edges side weight branch belongs s i h lam sep
    rw [a,b]
  · have none : ∀ i ∈ arms, ¬s ⊆ branch i :=
      fun i hi sub => hit ⟨i,hi,sub⟩
    have empty : ∀ e ∈ edges, ¬s ⊆ side e :=
      fun e he h => none (belongs e) (dom e he) (h.trans (lam e he))
    rw [equal_of_not_inside edges side weight s empty, sub_self]
    symm
    exact sum_eq_zero fun i hi => if_neg (none i hi)

end
end ArmCuts
#print axioms ArmCuts.equal_of_not_inside
#print axioms ArmCuts.large_sample
#print axioms ArmCuts.same_loss
#print axioms ArmCuts.localized
#print axioms ArmCuts.correction
