import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Linarith
import PermutationLaw

/-! Graph definitions from the OpenMath archive question
https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths
(credit @cenyejinxi). Only the definitions are reproduced, with a separate
namespace. All lemmas below them are proved in this development. -/
namespace ELModel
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


end ELModel

open SimpleGraph Finset PermutationLaw FirstCut
namespace ELModel
noncomputable section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)

def vertices (s : Finset (Leaf G)) := (fun x : Leaf G => (x : V)) '' (s : Set (Leaf G))

def metric (s : Finset (Leaf G)) : ℝ := spanLength G ℓ (vertices G s)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem single (A : Set V) (v : V) (hv : ∀ x ∈ A, x = v) :
    (smallestSubtree G A).edgeSet = ∅ := by
  have h : smallestSubtree G A ≤ G.singletonSubgraph v :=
    sInf_le (show A ⊆ (G.singletonSubgraph v).verts ∧ (G.singletonSubgraph v).Connected from
      ⟨fun x hx => hv x hx,Subgraph.singletonSubgraph_connected⟩)
  have e := Subgraph.edgeSet_mono h
  rw [edgeSet_singletonSubgraph] at e
  exact Set.eq_empty_of_subset_empty e

omit [DecidableEq V] in
theorem small (h : G.IsTree) : Tiny (metric G ℓ) := by
  intro s hs
  obtain ⟨v,hv⟩ : ∃ v : V, ∀ x ∈ vertices G s, x = v := by
    rcases s.eq_empty_or_nonempty with e|⟨a,ha⟩
    · obtain ⟨x⟩ := h.connected.nonempty
      exact ⟨x,by simp [vertices,e]⟩
    · refine ⟨a.val,?_⟩
      rintro x ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (Finset.card_le_one.mp hs _ hy _ ha)
  unfold metric spanLength
  rw [single G _ v hv,finsum_mem_empty]

theorem first (σ : Ordering (Leaf G)) (k : ℕ) :
    vertices G ((seq σ).take k).toFinset =
      (fun i => (σ i : V)) '' {i | (i : ℕ) < k} := by
  ext x
  simp only [vertices,Set.mem_image,Finset.mem_coe,List.mem_toFinset,Set.mem_ofPred_eq,seq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hy
    have hi' := hi
    rw [List.length_take,List.length_ofFn] at hi'
    rw [List.getElem_take,List.getElem_ofFn] at ei
    exact ⟨⟨i,lt_of_lt_of_le hi' (min_le_right _ _)⟩,
      lt_of_lt_of_le hi' (min_le_left _ _),congrArg Subtype.val ei⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨σ i,List.mem_iff_getElem.mpr ⟨i.val,?_,?_⟩,rfl⟩
    · rw [List.length_take,List.length_ofFn]
      exact lt_min hi i.isLt
    · rw [List.getElem_take,List.getElem_ofFn]

theorem record_eq : data (metric G ℓ)=record G ℓ := by
  funext σ
  unfold data listForm record
  apply List.map_congr_left
  intro k _
  rw [trace,metric,first]

theorem law_eq : distribution (metric G ℓ)=lengthLaw G ℓ := by
  unfold distribution lengthLaw
  rw [record_eq]

theorem extract (H : SimpleGraph V') [DecidableRel H.Adj] (v : Sym2 V' → ℝ)
    (g : IsReducedTree G ℓ) (h : IsReducedTree H v)
    (p : lengthLaw G ℓ=lengthLaw H v) :
    Fintype.card (Leaf G)=Fintype.card (Leaf H) ∧
    raw univ (metric G ℓ)=raw univ (metric H v) := by
  apply comparison (small G ℓ g.1) (small H v h.1) g.2.1 h.2.1
  rwa [law_eq,law_eq]

end
end ELModel
#print axioms ELModel.single
#print axioms ELModel.small
#print axioms ELModel.first
#print axioms ELModel.record_eq
#print axioms ELModel.law_eq
#print axioms ELModel.extract

