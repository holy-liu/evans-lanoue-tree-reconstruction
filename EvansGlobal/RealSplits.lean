import Reconstruction

/-! The complete probability law determines all real split weights
under a single bijection of the leaves. We keep the real lengths in
the output, including lengths that occur repeatedly. -/
open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {u : Sym2 V → ℕ} {v : Sym2 W → ℕ} {A : Finset (Leaf G)}

def splitReal (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (A : Finset (Leaf G)) : ℝ :=
  ∑ i ∈ both G univ,if leavesIn G i=A then ℓ i.1 else 0

theorem splitReal_exact (g : IsReducedTree G (castLen u)) (ℓ : Sym2 V → ℝ)
    {i : Sym2 V × Bool} (x : i ∈ both G univ) :
    splitReal G ℓ (leavesIn G i)=ℓ i.1 := by
  rw [splitReal,sum_eq_single_of_mem i x,if_pos rfl]
  intro j hj y
  exact if_neg fun h => y (index_unique g hj x h)

theorem splitReal_zero (g : IsReducedTree G (castLen u)) (ℓ : Sym2 V → ℝ)
    (x : splitWeights G u A=0) : splitReal G ℓ A=0 := by
  apply sum_eq_zero
  intro i hi
  apply if_neg
  intro e
  rw [← e,weight_exact g hi] at x
  exact ((as_system g).pos i hi).ne' x

theorem corresponding (g : IsReducedTree G (castLen u)) (h : IsReducedTree H (castLen v))
    (cert : ∀ e ∈ G.edgeSet, ∀ b ∈ H.edgeSet,castLen u e=castLen v b ↔ ℓ e=m b)
    {B : Finset (Leaf H)} (eq : splitWeights G u A=splitWeights H v B) :
    splitReal G ℓ A=splitReal H m B := by
  by_cases z : splitWeights G u A=0
  · rw [splitReal_zero g ℓ z,splitReal_zero h m (eq.symm.trans z)]
  have p := Nat.pos_of_ne_zero z
  have q := p.trans_eq eq
  obtain ⟨_,i,hi,x⟩ := ((as_system g).active _ _).mp p
  obtain ⟨_,j,hj,y⟩ := ((as_system h).active _ _).mp q
  rw [inter_univ] at x y
  rw [← x,← y,splitReal_exact g _ hi,splitReal_exact h _ hj]
  rw [← x,← y,weight_exact g hi,weight_exact h hj] at eq
  exact (cert _ (actual _ (mem_product.mp hi).1) _ (actual _ (mem_product.mp hj).1)).mp
    (by simp [castLen,eq])

theorem split_alignment (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (observed : lengthLaw G ℓ=lengthLaw H m) :
    ∃ σ : Leaf G ≃ Leaf H, ∀ A,splitReal G ℓ A=splitReal H m (A.map σ.toEmbedding) := by
  obtain ⟨u,v,_,_,x,y,e,cert,_⟩ := transport _ _ _ _ g h observed
  obtain ⟨n,r⟩ := extract _ _ _ _ x y e
  have : Nonempty (Leaf G) := Fintype.card_pos_iff.mp ((by decide : 0<2).trans_le g.2.1)
  have : Nonempty (Leaf H) := Fintype.card_pos_iff.mp ((by decide : 0<2).trans_le h.2.1)
  have p := Splits.reconstruct _ g.2.1 (graph_good x) (graph_good y)
    card_univ (card_univ.trans n.symm) (by unfold Splits.law;rw [real_spans,real_spans];exact r)
  obtain ⟨σ,z⟩ := p.equiv
  exact ⟨σ,fun A => corresponding x y cert (z A)⟩

end
end ELModel

#print axioms ELModel.splitReal_exact
#print axioms ELModel.splitReal_zero
#print axioms ELModel.corresponding
#print axioms ELModel.split_alignment

