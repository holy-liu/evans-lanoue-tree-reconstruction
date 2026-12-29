import ArmLengths

/-! The centered support of every actual tree is a rooted hierarchy.
A balanced split contributes both complementary sides. -/
open CenterCounts

open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {u : Sym2 V → ℕ} {v : Sym2 W → ℕ} {A : Finset (Leaf G)}

def centered (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :=
  toward (splitReal G ℓ)

theorem split_nonneg (g : IsReducedTree G ℓ) (A : Finset (Leaf G)) :
    0 ≤ splitReal G ℓ A := by
  refine sum_nonneg fun i hi => ?_
  exact ite_nonneg (g.2.2.2 _ (actual _ (mem_product.mp hi).1)).le le_rfl

theorem split_active (g : IsReducedTree G ℓ) :
    0<splitReal G ℓ A ↔ ∃ i ∈ both G univ,leavesIn G i=A := by
  constructor
  · intro p
    by_contra! ne
    exact p.ne' (sum_eq_zero (fun i hi => if_neg (ne i hi)))
  · rintro ⟨i,hi,h⟩
    apply sum_pos' (fun j hj => ite_nonneg
      (g.2.2.2 _ (actual _ (mem_product.mp hj).1)).le le_rfl)
    exact ⟨i,hi,by rw [if_pos h];exact g.2.2.2 _ (actual _ (mem_product.mp hi).1)⟩

theorem center_active (g : IsReducedTree G ℓ) :
    0<live (centered G ℓ) A ↔ (2*A.card ≤ Fintype.card (Leaf G)) ∧
      ∃ i ∈ both G univ,leavesIn G i=A := by
  rw [live_iff,centered,toward,← split_active g]
  rcases lt_trichotomy (2*A.card) (Fintype.card (Leaf G)) with p|p|p
  · simp [p,p.le]
  · simp [p]
  · simp [p.not_ge,p.ne',p.not_gt]

theorem center_grove (g : IsReducedTree G ℓ) : Grove univ (live (centered G ℓ)) := by
  refine ⟨Nat.eq_zero_of_not_pos ?_,?_,?_⟩
  · intro p
    obtain ⟨_,i,hi,e⟩ := (center_active g).mp p
    have a := (index_proper g.1 hi).1
    simp [e] at a
  · intro x _
    obtain ⟨a,ax,p⟩ := leaf_ray g.1 x
    obtain ⟨i,hi,_,eq⟩ := zone_of_side g.1 ((mem_edgeSet _).mpr ax) (towards g.1 ax)
    refine (center_active g).mpr ⟨by simpa using g.2.1,i,hi,?_⟩
    ext y
    rw [mem_leavesIn,eq,p,Set.mem_singleton_iff,mem_singleton]
    exact Subtype.val_injective.eq_iff
  · intro A _ pa B _ pb
    obtain ⟨a,i,hi,rfl⟩ := (center_active g).mp pa
    obtain ⟨b,j,hj,rfl⟩ := (center_active g).mp pb
    rcases compatible G g.1 univ i hi j hj with d|d|d|d
    · exact .inl d
    · exact .inr (.inl d)
    · exact .inr (.inr d)
    · have z := card_le_card d
      rw [card_univ] at z
      have k := card_union_add_card_inter (leavesIn G i) (leavesIn G j)
      exact .inr (.inr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))))

end
end ELModel

#print axioms ELModel.split_nonneg
#print axioms ELModel.split_active
#print axioms ELModel.center_active
#print axioms ELModel.center_grove

