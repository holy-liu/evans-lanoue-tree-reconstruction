import GrovePoly
import GroveMap

/-! A rooted product determines its entire weighted hierarchy up to a
bijection of the leaves. This proof includes the passage from prime factors
to matching actual clusters, even for repeated identical factors. -/
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a : Finset α} {t b : Finset β} {u : Lengths α} {v : Lengths β}

theorem same_size (p : F s u=F t v) : s.card=t.card := by
  rw [← F_degree s u,p,F_degree]

private theorem find_factor {P : RootBranch.P} (p : Prime P) {D : Finset (Finset β)}
    (e : P ∣ ∏ b ∈ D,F b v) : ∃ b ∈ D, P ∣ F b v := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty] at e; exact (p.not_isUnit (isUnit_of_dvd_one e)).elim
  | @insert b D n ih =>
    rw [prod_insert n] at e
    rcases p.dvd_or_dvd e with q|q
    · exact ⟨b,mem_insert_self _ _,q⟩
    · obtain ⟨c,hc,k⟩ := ih q
      exact ⟨c,mem_insert_of_mem hc,k⟩

theorem Grove.whole (g : Grove s u) (h : Grove t v) (p : 0<u s)
    (eq : F s u=F t v) : 0<v t ∧ u s=v t ∧ child s u=child t v := by
  have dvd : F s u ∣ ∏ b ∈ arms t v, F b v := by rw [← h.expand,eq]
  obtain ⟨b,hb,d⟩ := find_factor (g.prime p) dvd
  obtain ⟨w,x,r⟩ := g.unstem (h.down (arm_sub hb)) p (arm_pos hb) d
  have k : b=t := eq_of_subset_of_card_le (arm_sub hb) (same_size (eq.symm.trans r)).le
  subst b
  exact ⟨arm_pos hb,w,x⟩

variable [Nonempty β]

theorem Grove.stitch (g : Grove s u) (h : Grove t v)
    (small : ∀ a ∈ arms s u, ∀ b ∈ arms t v, F a u=F b v → Same a u b v)
    {B : Finset (Finset α)} {D : Finset (Finset β)} (l : B ⊆ arms s u) (r : D ⊆ arms t v)
    (e : (∏ a ∈ B,F a u)=∏ b ∈ D,F b v) : Same (gather B) u (gather D) v := by
  induction B using Finset.induction_on generalizing D with
  | empty =>
    have p : F (gather D) v=1 := by rw [h.product r,← e,prod_empty]
    have z := congrArg Polynomial.natDegree p
    rw [F_degree,natDegree_one] at z
    rw [card_eq_zero.mp z,show gather (∅ : Finset (Finset α))=∅ by simp [gather]]
    exact Same.zero g.empty h.empty
  | @insert a B n ih =>
    have ha : a ∈ arms s u := l (mem_insert_self _ _)
    rw [prod_insert n] at e
    have dv : F a u ∣ ∏ b ∈ D,F b v := ⟨_,e.symm⟩
    have q := g.down (arm_sub ha)
    obtain ⟨b,hb,ab⟩ := find_factor (q.prime (arm_pos ha)) dv
    have d := (q.unstem (h.down (arm_sub (r hb))) (arm_pos ha) (arm_pos (r hb)) ab).2.2
    have pair := small a ha b (r hb) d
    rw [← mul_prod_erase D (fun i => F i v) hb,← d] at e
    have rest := ih ((subset_insert a B).trans l) ((erase_subset b D).trans r)
      (mul_left_cancel₀ (F_nz _ _) e)
    have k : insert b (D.erase b) ⊆ arms t v := by rw [insert_erase hb];exact r
    have eq : gather D=b∪gather (D.erase b) := by
      conv => lhs; rw [← insert_erase hb]
      exact biUnion_insert
    rw [show gather (insert a B)=a∪gather B from biUnion_insert,eq]
    exact Same.glue (g.peel l n) (h.peel k (notMem_erase _ _)) pair rest

theorem Grove.combine (g : Grove s u) (h : Grove t v)
    (small : ∀ a ∈ arms s u, ∀ b ∈ arms t v, F a u=F b v → Same a u b v)
    (e : F s u=F t v) : Same s u t v := by
  rw [g.expand,h.expand] at e
  have z := g.stitch h small (Finset.Subset.refl _) (Finset.Subset.refl _) e
  rwa [g.union_arms,h.union_arms] at z

theorem Grove.unique (g : Grove s u) (h : Grove t v) (e : F s u=F t v) : Same s u t v := by
  generalize n : s.card=k
  induction k using Nat.strong_induction_on generalizing s t u v with
  | h k ih =>
    have step (p : Lengths α) (q : Lengths β) (x : Grove s p) (y : Grove t q)
        (off : p s=0) (eq : F s p=F t q) : Same s p t q := by
      refine x.combine y (fun a ha b hb z => ?_) eq
      have ne : a≠s := by
        intro r
        have ap := arm_pos ha
        rw [r,off] at ap
        omega
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨arm_sub ha,ne⟩)
      exact ih a.card (lt.trans_eq n) (x.down (arm_sub ha)) (y.down (arm_sub hb)) z rfl
    by_cases pos : 0<u s
    · obtain ⟨_,eq,c⟩ := g.whole h pos e
      by_cases one : s.card=1
      · exact Same.one g.empty h.empty one ((same_size e).symm.trans one) eq
      have sn := card_pos.mpr (g.nonempty pos)
      have two : 2 ≤ s.card := by omega
      have m : 2 ≤ t.card := two.trans (same_size e).le
      exact (step _ _ (g.branching two) (h.branching m) (by simp [strip]) c).add_stem eq
    · exact step u v g h (by omega) e

end
end Splits

#print axioms Splits.same_size
#print axioms Splits.Grove.whole
#print axioms Splits.Grove.stitch
#print axioms Splits.Grove.combine
#print axioms Splits.Grove.unique

