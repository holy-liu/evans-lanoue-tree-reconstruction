import IntegerCase
import SplitIso
import Restriction

/-! Graph-to-split reduction. Each step uses the original record law and
every edge has exactly one index for each of its two leaf sets. -/
open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℕ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℕ}
variable {e : Sym2 V} {U : Set V} {i : Sym2 V × Bool}

def spans (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) (a : Finset (Leaf G)) :=
  ∑ e ∈ edges G a, ℓ e

def splitWeights (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :=
  sumAt (both G univ) (leavesIn G) (fun i => ℓ i.1) univ

omit [DecidableEq V] in
theorem real_spans (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    Splits.val (spans G ℓ) = metric G (castLen ℓ) := by
  funext s
  rw [metric_eq]
  simp only [Splits.val,spans,castLen,Nat.cast_sum]

omit [DecidableEq V] in
theorem all_edges (g : G.IsTree) (he : e ∈ G.edgeSet) : e ∈ edges G univ := by
  have p := side_base G g he
  obtain ⟨x,hx⟩ := p.leaf g he
  obtain ⟨y,hy⟩ := p.compl.leaf g he
  rw [mem_edges,p.criterion g he]
  exact ⟨⟨x.val,⟨x,mem_univ _,rfl⟩,hx⟩,⟨y.val,⟨y,mem_univ _,rfl⟩,hy⟩⟩

omit [DecidableEq V] in
theorem zone_of_side (g : G.IsTree) (he : e ∈ G.edgeSet) (p : Side G e U) :
    ∃ i ∈ both G univ, i.1=e ∧ zone G i=U := by
  obtain ⟨a,b,ab,rfl,rfl⟩ := p.orient g he
  by_cases z : b ∈ base G s(a,b)
  · exact ⟨(_,true),mem_product.mpr ⟨all_edges g he,mem_univ _⟩,rfl,(side_base G g he).as_ray z⟩
  · exact ⟨(_,false),mem_product.mpr ⟨all_edges g he,mem_univ _⟩,rfl,
      (side_base G g he).compl.as_ray z⟩

omit [DecidableEq V] in
theorem index_proper (g : G.IsTree) (hi : i ∈ both G univ) :
    Proper univ (leavesIn G i) := by
  have he := actual G (mem_product.mp hi).1
  have p := zone_ok G g hi
  obtain ⟨x,hx⟩ := p.leaf g he
  obtain ⟨y,hy⟩ := p.compl.leaf g he
  exact ⟨⟨x,(mem_leavesIn G i x).mpr hx⟩,subset_univ _,
    fun z => hy ((mem_leavesIn G i y).mp (z (mem_univ _)))⟩

omit [DecidableEq V] in
theorem reverse_zone (G : SimpleGraph V) [DecidableRel G.Adj] (i : Sym2 V × Bool) :
    zone G (i.1,!i.2) = (zone G i)ᶜ := by
  rcases i with ⟨e,_|_⟩ <;> simp [zone]

theorem as_system (g : IsReducedTree G (castLen ℓ)) :
    System univ (spans G ℓ) (both G univ) (leavesIn G) (fun i => ℓ i.1) := by
  refine ⟨fun _ hi => index_proper g.1 hi,?_,⟨fun i => (i.1,!i.2),?_⟩,
    compatible G g.1 univ,?_,?_,?_⟩
  · intro i hi
    exact Nat.cast_pos (α:=ℝ) |>.mp (g.2.2.2 _ (actual G (mem_product.mp hi).1))
  · intro i hi
    refine ⟨mem_product.mpr ⟨(mem_product.mp hi).1,mem_univ _⟩,by simp,?_,rfl⟩
    ext l
    simp [mem_leavesIn,reverse_zone]
  · intro _ x _
    obtain ⟨a,ax,p⟩ := leaf_ray g.1 x
    obtain ⟨i,hi,_,eq⟩ := zone_of_side g.1 ((mem_edgeSet _).mpr ax) (towards g.1 ax)
    refine ⟨i,hi,?_⟩
    ext y
    rw [mem_leavesIn,eq,p,Set.mem_singleton_iff,mem_singleton]
    exact Subtype.val_injective.eq_iff
  · intro a _ ha
    have eq : Splits.val (spans G ℓ) a=0 := by
      rw [real_spans]; exact small _ _ g.1 a ha
    exact Nat.cast_eq_zero.mp eq
  · rw [real_spans]
    exact fits G (castLen ℓ) g.1 _

theorem graph_good (g : IsReducedTree G (castLen ℓ)) :
    Good univ (spans G ℓ) (splitWeights G ℓ) :=
  (as_system g).restrict_good (Finset.Subset.refl _)

omit [DecidableEq V] in
theorem index_unique (g : IsReducedTree G (castLen ℓ))
    (hi : i ∈ both G univ) {j : Sym2 V × Bool} (hj : j ∈ both G univ)
    (eq : leavesIn G i=leavesIn G j) : i=j := by
  have a := actual G (mem_product.mp hi).1
  have b := actual G (mem_product.mp hj).1
  have p := zone_ok G g.1 hi
  have q := zone_ok G g.1 hj
  obtain ⟨z,k⟩ := Side.visible g a b p q (fun l => by rw [← mem_leavesIn,← mem_leavesIn,eq])
  rcases i with ⟨i,c⟩
  rcases j with ⟨j,d⟩
  change i=j at k
  subst j
  have n : base G i ≠ (base G i)ᶜ := by
    obtain ⟨l,hl⟩ := (side_base G g.1 a).leaf g.1 a
    exact fun h => (show l.val ∈ (base G i)ᶜ by rw [← h];exact hl) hl
  cases c <;> cases d
  · rfl
  · exact (n z.symm).elim
  · exact (n z).elim
  · rfl

theorem weight_exact (g : IsReducedTree G (castLen ℓ)) (hi : i ∈ both G univ) :
    splitWeights G ℓ (leavesIn G i)=ℓ i.1 := by
  rw [splitWeights,sumAt,if_pos (index_proper g.1 hi),sum_eq_single_of_mem i hi]
  · simp
  · intro j hj ji
    rw [inter_univ,if_neg fun eq => ji (index_unique g hj hi eq)]

theorem covers_of_weights (g : IsReducedTree G (castLen ℓ)) (h : IsReducedTree H (castLen m))
    (σ : Leaf G ≃ Leaf H)
    (eq : ∀ A, splitWeights G ℓ A=splitWeights H m (A.map σ.toEmbedding)) :
    Covers σ (castLen ℓ) (castLen m) := by
  intro e he U p
  obtain ⟨i,hi,rfl,rfl⟩ := zone_of_side g.1 he p
  have z := eq (leavesIn G i)
  rw [weight_exact g hi] at z
  have pos : 0<splitWeights H m ((leavesIn G i).map σ.toEmbedding) := by
    rw [← z]; exact (as_system g).pos i hi
  obtain ⟨_,j,hj,ej⟩ := ((as_system h).active _ _).mp pos
  rw [inter_univ] at ej
  rw [← ej,weight_exact h hj] at z
  refine ⟨j.1,actual H (mem_product.mp hj).1,zone H j,zone_ok H h.1 hj,?_,?_⟩
  · intro l
    rw [← mem_leavesIn,← mem_leavesIn,ej]
    simp
  · show (m j.1:ℝ)=(ℓ i.1:ℝ)
    rw [z]

theorem rigid_of_weights (g : IsReducedTree G (castLen ℓ)) (h : IsReducedTree H (castLen m))
    (σ : Leaf G ≃ Leaf H)
    (eq : ∀ A, splitWeights G ℓ A=splitWeights H m (A.map σ.toEmbedding)) :
    rigid G (castLen ℓ) H (castLen m) := by
  have b : Covers σ.symm (castLen m) (castLen ℓ) := by
    apply covers_of_weights h g
    intro A
    rw [eq]
    congr 1
    ext x
    simp
  obtain ⟨φ,t,_⟩ := isometry g h (covers_of_weights g h σ eq) b
  exact ⟨φ,t⟩

end
end ELModel

#print axioms ELModel.real_spans
#print axioms ELModel.all_edges
#print axioms ELModel.zone_of_side
#print axioms ELModel.index_proper
#print axioms ELModel.reverse_zone
#print axioms ELModel.as_system
#print axioms ELModel.graph_good
#print axioms ELModel.index_unique
#print axioms ELModel.weight_exact
#print axioms ELModel.covers_of_weights
#print axioms ELModel.rigid_of_weights

