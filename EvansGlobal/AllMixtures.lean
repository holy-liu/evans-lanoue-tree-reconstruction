import RecordGrid

/-! A signed-kernel bound independent of the size of the candidate
list. There are also exact entrywise separation and rounding criteria. -/
open JointKernel Finset CenterCounts
namespace ELModel
noncomputable section

section Mixtures
variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (ℓ : ∀ i, Sym2 (V i) → ℝ)

theorem uniform_kernel {n : ℕ} (h : 2≤n) (s : Finset I) (a : I → ℝ)
    (g : ∀ i ∈ s, IsReducedTree (G i) (ℓ i))
    (size : ∀ i ∈ s,Fintype.card (Leaf (G i))=n)
    (raw : Observes s a (probabilities G ℓ)
      (min (n.factorial/2) ((scores s (probabilities G ℓ)).card-1)))
    (target : (ArmType → ℕ) → ℝ) :
    ∑ i ∈ s, a i * target (armCount (G i) (ℓ i)) = 0 := by
  refine signed_kernel G ℓ s a g (smaller_bound (PermutationLaw.denom_pos h) ?_ raw) target
  intro i hi
  have e := probability_grid (g i hi)
  rw [size i hi] at e
  exact e

theorem universal_fibers {n : ℕ} (h : 2≤n) (s : Finset I) (a : I → ℝ)
    (g : ∀ i ∈ s, IsReducedTree (G i) (ℓ i))
    (size : ∀ i ∈ s,Fintype.card (Leaf (G i))=n)
    (raw : Observes s a (probabilities G ℓ) (n.factorial/2)) :
    ∀ q ∈ scores s (probabilities G ℓ), total s a (probabilities G ℓ) q=0 := by
  apply grid_zero (PermutationLaw.denom_pos h) _ raw
  intro i hi
  have e := probability_grid (g i hi)
  rw [size i hi] at e
  exact e
end Mixtures

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}

theorem entry_separation (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (size : Fintype.card (Leaf G)=Fintype.card (Leaf H))
    (ne : lengthLaw G ℓ ≠ lengthLaw H m) :
    ∃ r, 1 ≤ ((lengthLaw G ℓ r).toReal-(lengthLaw H m r).toReal) *
        (((Fintype.card (Leaf G)).factorial/2:ℕ):ℝ) := by
  obtain ⟨P⟩ := probability_grid g
  have e := probability_grid h
  rw [← size] at e
  obtain ⟨Q⟩ := e
  obtain ⟨r,_,lt⟩ := P.deficit Q (PermutationLaw.denom_pos g.2.1) (by
    intro z
    apply ne
    apply PMF.ext
    exact fun w => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ w)
      (PMF.apply_ne_top _ w)).mp (congrFun z w).symm)
  refine ⟨r,?_⟩
  rw [sub_mul,P.scale,Q.scale]
  have b : (Q.count r:ℝ)+1 ≤ P.count r := by exact_mod_cast lt
  linarith

theorem rounded (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (size : Fintype.card (Leaf G)=Fintype.card (Leaf H))
    (close : ∀ r, ((lengthLaw G ℓ r).toReal-(lengthLaw H m r).toReal) *
        (((Fintype.card (Leaf G)).factorial/2:ℕ):ℝ) < 1) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, m (Sym2.map φ e) = ℓ e := by
  apply reconstruction G ℓ H m g h
  by_contra ne
  obtain ⟨r,b⟩ := entry_separation g h size ne
  exact (close r).not_ge b

end
end ELModel

#print axioms ELModel.uniform_kernel
#print axioms ELModel.universal_fibers
#print axioms ELModel.entry_separation
#print axioms ELModel.rounded

