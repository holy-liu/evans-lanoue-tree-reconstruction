import TreeEdges
import Mathlib.Data.Set.Card

/-! Directions at a vertex of a tree and their leaf witnesses. -/
open SimpleGraph Finset
namespace ELModel
noncomputable section
variable {V : Type} {G : SimpleGraph V} {a b c x y : V} {e : Sym2 V} {U : Set V}

def ray (G : SimpleGraph V) (a b : V) : Set V :=
  {x | (G.deleteEdges {s(a,b)}).Reachable x b}

theorem tip (G : SimpleGraph V) (a b : V) : b ∈ ray G a b := Reachable.refl _

theorem Side.as_ray (p : Side G s(a,b) U) (hb : b ∈ U) : U=ray G a b := by
  ext x
  exact (show x ∈ U ↔ (x ∈ U ↔ b ∈ U) by simp [hb]).trans (p x b)

theorem towards (h : G.IsTree) (ab : G.Adj a b) : Side G s(a,b) (ray G a b) := by
  obtain ⟨U,p⟩ := sides_exist h ((mem_edgeSet _).mpr ab)
  by_cases hv : b ∈ U
  · rw [← p.as_ray hv]
    exact p
  · rw [← p.compl.as_ray hv]
    exact p.compl

theorem behind (h : G.IsTree) (ab : G.Adj a b) : a ∉ ray G a b := by
  intro m
  exact (towards h ab).separates h ab ⟨fun _ => tip _ _ _,fun _ => m⟩

theorem opposite (h : G.IsTree) (ab : G.Adj a b) : ray G b a = (ray G a b)ᶜ := by
  have k : Side G s(b,a) (ray G a b)ᶜ := by
    rw [Sym2.eq_swap];exact (towards h ab).compl
  exact (k.as_ray (behind h ab)).symm

theorem Side.constant_on (p : Side G e U) (xy : G.Adj x y) (ne : s(x,y) ≠ e) :
    x ∈ U ↔ y ∈ U := by
  exact (p x y).mpr (Adj.reachable (deleteEdges_adj.mpr ⟨xy,fun q =>
    ne (Set.mem_singleton_iff.mp q)⟩))

theorem Side.unique_edge (p : Side G s(a,b) U) (q : Side G e U)
    (h : G.IsTree) (ab : G.Adj a b) : s(a,b)=e :=
  Classical.byContradiction fun z => p.separates h ab (q.constant_on ab z)

theorem Side.orient (p : Side G e U) (h : G.IsTree) (he : e ∈ G.edgeSet) :
    ∃ a b, G.Adj a b ∧ e=s(a,b) ∧ U=ray G a b := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab := (mem_edgeSet _).mp he
    by_cases hv : b ∈ U
    · exact ⟨a,b,ab,rfl,p.as_ray hv⟩
    · have hu : a ∈ U := by
        by_contra z
        exact p.separates h ab (by simp [hv,z])
      have r : Side G s(b,a) U := by rw [Sym2.eq_swap];exact p
      exact ⟨b,a,ab.symm,Sym2.eq_swap,r.as_ray hu⟩

private theorem first_aux (h : G.IsTree) (p : G.Walk x a) (xa : x ≠ a) :
    ∃ b, G.Adj a b ∧ x ∈ ray G a b := by
  induction p with
  | nil => exact (xa rfl).elim
  | @cons i j k ij p ih =>
    by_cases jk : j=k
    · subst j
      exact ⟨i,ij.symm,tip _ _ _⟩
    obtain ⟨b,kb,jb⟩ := ih jk
    have ne : s(i,j) ≠ s(k,b) := by
      rw [Ne,Sym2.eq_iff]
      exact fun z => z.elim (fun u => xa u.1) (fun u => jk u.2)
    exact ⟨b,kb,((towards h kb).constant_on ij ne).mpr jb⟩

theorem first_direction (h : G.IsTree) (xa : x ≠ a) :
    ∃ b, G.Adj a b ∧ x ∈ ray G a b := by
  obtain ⟨p⟩ := h.connected.preconnected x a
  exact first_aux h p xa

theorem Side.inside (p : Side G e U) (h : G.IsTree) (ab : G.Adj a b)
    (ha : a ∉ U) (hx : x ∈ U) (xb : x ∈ ray G a b) : U ⊆ ray G a b := by
  intro y hy
  by_contra z
  have m := (towards h ab).forces (p.connected ⟨x,hx⟩) ⟨⟨x,hx,xb⟩,⟨y,hy,z⟩⟩
  exact ha (Subgraph.mem_edgeSet.mp m).fst_mem

theorem separate (h : G.IsTree) (ab : G.Adj a b) (ac : G.Adj a c) (bc : b≠c) :
    Disjoint (ray G a b) (ray G a c) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have sub := (towards h ab).inside h ac (behind h ab) hx hy
  have ne : s(a,b) ≠ s(a,c) := by
    rw [Ne,Sym2.eq_iff]
    exact fun z => z.elim (fun u => bc u.2) (fun u => ac.ne u.1)
  exact behind h ac (((towards h ac).constant_on ab ne).mpr (sub (tip _ _ _)))

theorem narrower (h : G.IsTree) (ab : G.Adj a b) (bc : G.Adj b c) (ac : a≠c) :
    ray G b c ⊂ ray G a b := by
  have s := separate h ab.symm bc ac
  rw [opposite h ab] at s
  refine ⟨fun x hx => ?_,fun m => behind h bc (m (tip G a b))⟩
  by_contra z
  exact Set.disjoint_left.mp s z hx


variable [Fintype V]

theorem min_ray (P : Set V → Prop) (ab : G.Adj a b) (p : P (ray G a b)) :
    ∃ i j, G.Adj i j ∧ P (ray G i j) ∧
    ∀ x y, G.Adj x y → P (ray G x y) → ¬ray G x y ⊂ ray G i j := by
  classical
  let f (q : V × V) := (ray G q.1 q.2).ncard
  let S := univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ P (ray G q.1 q.2)
  obtain ⟨⟨i,j⟩,m,k⟩ := S.exists_min_image f ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ab,p⟩⟩
  obtain ⟨_,ij,d⟩ := mem_filter.mp m
  exact ⟨i,j,ij,d,fun x y xy u t =>
    (k (x,y) (mem_filter.mpr ⟨mem_univ _,xy,u⟩)).not_gt (Set.ncard_lt_ncard t)⟩

variable [DecidableRel G.Adj]

theorem ray_leaf (h : G.IsTree) (ab : G.Adj a b) : ∃ x : Leaf G, x.val ∈ ray G a b := by
  obtain ⟨i,j,ij,sub,k⟩ := min_ray (fun U => U ⊆ ray G a b) ab (Set.Subset.refl _)
  have d : G.degree j=1 := by
    refine degree_eq_one_iff_existsUnique_adj.mpr ⟨i,ij.symm,?_⟩
    intro y jy
    by_contra yi
    have s := narrower h ij jy (Ne.symm yi)
    exact k j y jy (s.1.trans sub) s
  exact ⟨⟨j,d⟩,sub (tip G i j)⟩

theorem Side.leaf (p : Side G e U) (h : G.IsTree) (he : e ∈ G.edgeSet) :
    ∃ x : Leaf G, x.val ∈ U := by
  obtain ⟨a,b,ab,_,rfl⟩ := p.orient h he
  exact ray_leaf h ab

theorem leaf_ray (h : G.IsTree) (l : Leaf G) :
    ∃ a, G.Adj a l.val ∧ ray G a l.val = {l.val} := by
  obtain ⟨a,la,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp l.property
  refine ⟨a,la.symm,?_⟩
  ext x
  constructor
  · intro m
    by_contra xl
    obtain ⟨b,lb,xb⟩ := first_direction h (show x ≠ l.val from xl)
    rw [uniq b lb,opposite h la.symm] at xb
    exact xb m
  · intro e
    rw [Set.mem_singleton_iff.mp e]
    exact tip _ _ _

theorem three_rays {ℓ : Sym2 V → ℝ} (g : IsReducedTree G ℓ)
    (v : V) (nv : G.degree v ≠ 1) :
    ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a≠b ∧ a≠c ∧ b≠c := by
  have pos : 0<G.degree v := by
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (Leaf G) by
      have := g.2.1; omega)
    have wv : w.val ≠ v := by
      intro e
      exact nv (e ▸ w.property)
    obtain ⟨a,va,_⟩ := first_direction g.1 wv
    exact (degree_pos_iff_exists_adj _ _).mpr ⟨a,va⟩
  have d : 2 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    have := g.2.2.1 v
    omega
  simpa only [mem_neighborFinset] using Finset.two_lt_card_iff.mp d

end
end ELModel

#print axioms ELModel.tip
#print axioms ELModel.Side.as_ray
#print axioms ELModel.towards
#print axioms ELModel.behind
#print axioms ELModel.opposite
#print axioms ELModel.Side.constant_on
#print axioms ELModel.Side.unique_edge
#print axioms ELModel.Side.orient
#print axioms ELModel.first_direction
#print axioms ELModel.Side.inside
#print axioms ELModel.separate
#print axioms ELModel.narrower
#print axioms ELModel.min_ray
#print axioms ELModel.ray_leaf
#print axioms ELModel.Side.leaf
#print axioms ELModel.leaf_ray
#print axioms ELModel.three_rays

