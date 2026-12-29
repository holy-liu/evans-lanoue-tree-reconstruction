import TreeEdges
import DepthCut

/-! Apply ordinary and depth-marked selection to actual graph laws.
Edges on a suppressed path are counted separately, including in restrictions. -/

open SimpleGraph Finset FirstCut GainChain
namespace ELModel
noncomputable section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
open scoped Classical

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem subtree_mono {A B : Set V} (s : A ⊆ B) :
    smallestSubtree G A ≤ smallestSubtree G B := by
  refine le_sInf fun H h => ?_
  exact sInf_le (show A ⊆ H.verts ∧ H.Connected from ⟨s.trans h.1,h.2⟩)

def edges (s : Finset (Leaf G)) : Finset (Sym2 V) :=
  (Set.toFinite (smallestSubtree G (vertices G s)).edgeSet).toFinset

omit [DecidableEq V] in
theorem mem_edges (s : Finset (Leaf G)) (e : Sym2 V) :
    e ∈ edges G s ↔ e ∈ (smallestSubtree G (vertices G s)).edgeSet :=
  Set.Finite.mem_toFinset _

omit [DecidableEq V] in
theorem sub_edges {a s : Finset (Leaf G)} (sub : a ⊆ s) : edges G a ⊆ edges G s := by
  intro e he
  rw [mem_edges] at he ⊢
  exact Subgraph.edgeSet_mono (subtree_mono G (Set.image_mono (show
    (a : Set (Leaf G)) ⊆ s from sub))) he

omit [DecidableEq V] in
theorem actual {s : Finset (Leaf G)} {e : Sym2 V} (he : e ∈ edges G s) :
    e ∈ G.edgeSet := Subgraph.edgeSet_subset _ ((mem_edges G s e).mp he)

omit [DecidableEq V] in
theorem metric_eq (s : Finset (Leaf G)) : metric G ℓ s=∑ e ∈ edges G s, ℓ e :=
  finsum_mem_eq_finite_toFinset_sum _ _

def base (e : Sym2 V) := if p : ∃ U, Side G e U then Classical.choose p else ∅

def zone (i : Sym2 V × Bool) : Set V := if i.2 then base G i.1 else (base G i.1)ᶜ

def leavesIn (i : Sym2 V × Bool) : Finset (Leaf G) :=
  univ.filter fun x => x.val ∈ zone G i

def both (s : Finset (Leaf G)) := edges G s ×ˢ (univ : Finset Bool)
def weight (i : Sym2 V × Bool) := ℓ i.1

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem side_base (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Side G e (base G e) := by
  have p := sides_exist h he
  rw [base,dif_pos p]
  exact Classical.choose_spec p

omit [DecidableEq V] in
theorem zone_ok (h : G.IsTree) {s : Finset (Leaf G)} {i : Sym2 V × Bool}
    (hi : i ∈ both G s) : Side G i.1 (zone G i) := by
  have a := side_base G h (actual G (mem_product.mp hi).1)
  unfold zone
  split
  · exact a
  · exact a.compl

omit [DecidableEq V] in
theorem mem_leavesIn (i : Sym2 V × Bool) (x : Leaf G) : x ∈ leavesIn G i ↔ x.val ∈ zone G i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem compatible (h : G.IsTree) (s : Finset (Leaf G)) :
    Compatible s (both G s) (leavesIn G) := by
  intro i hi j hj
  by_contra! a
  obtain ⟨p,q,r,t⟩ := a
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp p
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp q
  obtain ⟨v,hv,kv⟩ := Finset.not_disjoint_iff.mp r
  obtain ⟨w,_,nw⟩ := Finset.not_subset.mp t
  rw [mem_union] at nw
  simp only [mem_leavesIn] at hx nx hy ny hv kv nw
  exact (zone_ok G h hi).no_four (zone_ok G h hj)
    ⟨⟨v.val,hv,kv⟩,⟨x.val,hx,nx⟩⟩ ⟨⟨y.val,ny,hy⟩,⟨w.val,fun b => nw (.inl b),fun b => nw (.inr b)⟩⟩

omit [DecidableEq V] in
theorem hit (i : Sym2 V × Bool) (a : Finset (Leaf G)) :
    (∃ x ∈ vertices G a, x ∈ zone G i) ↔ ¬ Disjoint a (leavesIn G i) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,hx⟩
    exact ⟨y,hy,(mem_leavesIn _ _ _).mpr hx⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x.val,⟨x,hx,rfl⟩,(mem_leavesIn _ _ _).mp h⟩

omit [DecidableEq V] in
theorem crosses (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (a : Finset (Leaf G)) :
    e ∈ edges G a ↔ ¬ Disjoint a (leavesIn G (e,true)) ∧
                        ¬ Disjoint a (leavesIn G (e,false)) := by
  rw [mem_edges,(side_base G h he).criterion h he,← hit,← hit]
  rfl

theorem missing (h : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {a : Finset (Leaf G)} (an : a.Nonempty) :
    ℓ e - (if e ∈ edges G a then ℓ e else 0) =
      ∑ b : Bool, if Disjoint a (leavesIn G (e,b)) then weight ℓ (e,b) else 0 := by
  obtain ⟨x,hx⟩ := an
  have u : ¬ Disjoint a (leavesIn G (e,true)) ∨ ¬ Disjoint a (leavesIn G (e,false)) := by
    rw [not_disjoint_iff,not_disjoint_iff]
    by_cases m : x.val ∈ base G e
    · exact .inl ⟨x,hx,(mem_leavesIn _ _ _).mpr m⟩
    · exact .inr ⟨x,hx,(mem_leavesIn _ _ _).mpr m⟩
  rw [Fintype.sum_bool]
  simp only [weight]
  by_cases p : Disjoint a (leavesIn G (e,true))
  · have q := u.resolve_left (not_not.mpr p)
    simp [crosses G h he,p,q]
  · by_cases q : Disjoint a (leavesIn G (e,false)) <;> simp [crosses G h he,p,q]

theorem fits (h : G.IsTree) (s : Finset (Leaf G)) :
    Fits s (metric G ℓ) (metric G ℓ s) (both G s) (leavesIn G) (weight ℓ) := by
  intro a sub an
  have t : (∑ e ∈ edges G s, if e ∈ edges G a then ℓ e else 0)=metric G ℓ a := by
    rw [sum_ite_mem,inter_eq_right.mpr (sub_edges G sub),metric_eq]
  rw [← t,metric_eq,← sum_sub_distrib,both,sum_product]
  exact sum_congr rfl fun i hi => missing G ℓ h (actual G hi) an

def sideLaw (j : ℕ) := sideMix univ (metric G ℓ) (both G univ) (leavesIn G) (weight ℓ) j

def depthLaw (j : ℕ) :=
  DepthCut.selected univ (metric G ℓ) (both G univ) (leavesIn G) (weight ℓ) j

theorem observations (H : SimpleGraph V') [DecidableRel H.Adj] (v : Sym2 V' → ℝ)
    (g : IsReducedTree G ℓ) (h : IsReducedTree H v)
    (p : lengthLaw G ℓ=lengthLaw H v) :
    Fintype.card (Leaf G)=Fintype.card (Leaf H) ∧
    (∀ j, 0 < j → j ≤ Fintype.card (Leaf G) → sideLaw G ℓ j=sideLaw H v j) ∧
    (∀ j, 0 < j → j+2 ≤ Fintype.card (Leaf G) → depthLaw G ℓ j=depthLaw H v j) := by
  obtain ⟨n,r⟩ := extract G ℓ H v g h p
  have k : (univ : Finset (Leaf G)).card=(univ : Finset (Leaf H)).card := by
    simpa using n
  exact ⟨n,
    fun j hj a => FirstCut.transfer (fits G ℓ g.1 _) (fits H v h.1 _) k r j hj (by simpa using a),
    fun j hj a => DepthCut.transfer (fits G ℓ g.1 _) (fits H v h.1 _)
      (compatible G g.1 _) (compatible H h.1 _) k r j hj (by simpa using a)⟩

end
end ELModel

#print axioms ELModel.subtree_mono
#print axioms ELModel.mem_edges
#print axioms ELModel.sub_edges
#print axioms ELModel.actual
#print axioms ELModel.metric_eq
#print axioms ELModel.side_base
#print axioms ELModel.zone_ok
#print axioms ELModel.mem_leavesIn
#print axioms ELModel.compatible
#print axioms ELModel.hit
#print axioms ELModel.crosses
#print axioms ELModel.missing
#print axioms ELModel.fits
#print axioms ELModel.observations

