import RootTree
import FiveLeaves
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A distinction between three spaces of count discrepancies. The signed
kernel result for complete assemblies uses only products of observed scalar
probabilities. The first implication assumes equality of the rooted products.
The interpolation lemma assumes that equality of records identifies its target.
The five-tip failure of the marginal projection is unconditional. -/
open Finset Polynomial
namespace FeasibleKernel
noncomputable section

theorem counts {I : Type} (h : ℕ) (catalogue : I → ℕ × RootTree.trees h)
    (inj : Function.Injective catalogue) {a b : Multiset I}
    (eq : RootTree.forest h (a.map catalogue) = RootTree.forest h (b.map catalogue)) :
    a=b := Multiset.map_injective inj (RootTree.rooted_unique h eq)

theorem target {I : Type} [DecidableEq I] (h : ℕ)
    (catalogue : I → ℕ × RootTree.trees h)
    (inj : Function.Injective catalogue) {a b : Multiset I}
    (eq : RootTree.forest h (a.map catalogue) = RootTree.forest h (b.map catalogue))
    (s : Finset I) (G : I → RootBranch.P) :
    ∑ i ∈ s, ((a.count i:RootBranch.P) - b.count i)*G i = 0 := by
  rw [counts h catalogue inj eq]
  simp

variable {K I J : Type} [Field K]

/-- Centering a product of selected probability coordinates only uses the same
product observations on subcollections of those coordinates. Repetitions are allowed. -/
theorem translated (s : Finset I) (a : I → K) (A : Finset J)
    (p : I → J → K) (u : J → K)
    (raw : ∀ t ⊆ A, ∑ i ∈ s, a i * ∏ j ∈ t, p i j = 0) :
    ∑ i ∈ s, a i * ∏ j ∈ A, (p i j-u j) = 0 := by
  classical
  induction A using Finset.induction_on generalizing a with
  | empty => exact raw ∅ Subset.rfl
  | @insert j A jn ih =>
    have h1 := ih a (fun t ht => raw t (ht.trans (subset_insert _ _)))
    have h2 := ih (fun i => a i * p i j) (by
      intro t ht
      have n : j ∉ t := fun m => jn (ht m)
      have v := raw (insert j t) (insert_subset_insert j ht)
      simpa only [prod_insert n, mul_assoc] using v)
    calc
      _ = (∑ i ∈ s, (a i * p i j) * ∏ k ∈ A, (p i k - u k))
            - u j * (∑ i ∈ s, a i * ∏ k ∈ A, (p i k-u k)) := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro i _
        rw [prod_insert jn]
        ring
      _ = 0 := by rw [h1,h2]; ring

/-- If distinct feasible assemblies have distinct complete records, then
observations through degree card(s)-1 have trivial signed kernel. -/
theorem signed (s : Finset I) (a : I → K) (p : I → J → K)
    (sep : Set.InjOn p (s : Set I))
    (raw : ∀ (t : Finset I) (_ : t.card < s.card) (f : I → J),
      ∑ i ∈ s, a i * ∏ j ∈ t, p i (f j) = 0)
    [Nonempty J] : ∀ i ∈ s, a i=0 := by
  classical
  intro i hi
  let A := s.erase i
  have hs : ∀ j ∈ A, ∃ c, p i c ≠ p j c := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    by_contra! e
    exact ne (sep hj hi (funext e).symm)
  have all : ∀ j, ∃ c, j ∈ A → p i c ≠ p j c := by
    intro j
    by_cases h : j ∈ A
    · obtain ⟨c,hc⟩ := hs j h
      exact ⟨c,fun _ => hc⟩
    · exact ⟨Classical.arbitrary _,fun m => (h m).elim⟩
  choose f hf using all
  have e := translated s a A (fun i j => p i (f j)) (fun j => p j (f j))
    (fun t ht => raw t ((card_le_card ht).trans_lt (card_erase_lt_of_mem hi)) f)
  rw [sum_eq_single_of_mem i hi] at e
  · exact (mul_eq_zero.mp e).resolve_right (prod_ne_zero_iff.mpr
      fun j hj => sub_ne_zero.mpr (hf j hj))
  · intro j hj ne
    have m : j ∈ A := mem_erase.mpr ⟨ne,hj⟩
    rw [prod_eq_zero m (by simp),mul_zero]

theorem signed_target (s : Finset I) (a : I → K) (p : I → J → K)
    (sep : Set.InjOn p (s : Set I))
    (raw : ∀ (t : Finset I) (_ : t.card < s.card) (f : I → J),
      ∑ i ∈ s, a i * ∏ j ∈ t, p i (f j) = 0)
    [Nonempty J] (G : I → K) : ∑ i ∈ s, a i * G i = 0 :=
  sum_eq_zero fun i hi => by rw [signed s a p sep raw i hi,zero_mul]

open FiveLeaves

def depthOne (t : FiveLeaves.Tree) : Nat :=
  (leaves.filter fun v => ((t.map fun e => if e.2.contains v then e.1 else 0).sum == 1)).length

theorem difference : depthOne left = 1 ∧ depthOne right = 0 := by
  decide +kernel

theorem projection :
    (∀ k, k ≤ 5 → List.Perm (row left k) (row right k)) ∧
      depthOne left ≠ depthOne right ∧ count left ≠ count right := by
  obtain ⟨l,r⟩ := difference
  obtain ⟨_,u,v⟩ := unequal_joint
  exact ⟨equal_marginals,by omega,by omega⟩

end
end FeasibleKernel
#print axioms FeasibleKernel.counts
#print axioms FeasibleKernel.target
#print axioms FeasibleKernel.translated
#print axioms FeasibleKernel.signed
#print axioms FeasibleKernel.signed_target
#print axioms FeasibleKernel.difference
#print axioms FeasibleKernel.projection

