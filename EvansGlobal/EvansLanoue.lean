import Reconstruction

/-! Exact definitions and statement of the OpenMath archive question
attributed to @cenyejinxi. The proof applies the real weighted graph
theorem by definitional equality. -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths

variable {V : Type*}

/-- The leaves of `G`: its vertices of degree one. -/
abbrev Leaf [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {v : V // G.degree v = 1}

/-- `G` with edge lengths `ℓ` is a finite tree with at least two leaves, positive edge lengths
and no vertex of degree two. -/
def IsReducedTree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :
    Prop :=
  G.IsTree ∧ 2 ≤ Fintype.card (Leaf G) ∧ (∀ v, G.degree v ≠ 2) ∧ ∀ e ∈ G.edgeSet, 0 < ℓ e

/-- The smallest subtree of `G` containing `A`: the infimum of all connected subgraphs of `G`
whose vertex set contains `A`. -/
def smallestSubtree (G : SimpleGraph V) (A : Set V) : G.Subgraph :=
  sInf {H : G.Subgraph | A ⊆ H.verts ∧ H.Connected}

/-- The total length of the smallest subtree of `G` containing `A`. -/
noncomputable def spanLength (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (A : Set V) : ℝ :=
  ∑ᶠ e ∈ (smallestSubtree G A).edgeSet, ℓ e

/-- The record `[W_2, …, W_n]` of the order `σ 0, …, σ (n - 1)` of the `n` leaves, where
`W_k` is the total length of the smallest subtree containing the first `k` leaves. -/
noncomputable def record [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (σ : Fin (Fintype.card (Leaf G)) ≃ Leaf G) : List ℝ :=
  (List.range' 2 (Fintype.card (Leaf G) - 1)).map fun k =>
    spanLength G ℓ ((fun i => (σ i : V)) '' {i | (i : ℕ) < k})

/-- The joint law `L_T` of `(W_2, …, W_n)` when the leaves are listed in a uniformly random
order. -/
noncomputable def lengthLaw [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) : PMF (List ℝ) :=
  haveI : Nonempty (Fin (Fintype.card (Leaf G)) ≃ Leaf G) :=
    ⟨(Fintype.equivFin (Leaf G)).symm⟩
  (PMF.uniformOfFintype (Fin (Fintype.card (Leaf G)) ≃ Leaf G)).map (record G ℓ)

/-- Evans and Lanoue, Question 1.1 (Question 1.2 of arXiv:2612.02091), affirmative form:
two reduced trees with positive edge lengths and the same joint law of `(W_2, …, W_n)` are
isomorphic by an isomorphism preserving edge lengths. -/
theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
      IsReducedTree G ℓ → IsReducedTree G' ℓ' → lengthLaw G ℓ = lengthLaw G' ℓ' →
        ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e := by
  intro V _ _ G _ ℓ V' _ _ H _ ℓ' g h observed
  exact ELModel.reconstruction G ℓ H ℓ' g h observed

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

#print axioms OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main

