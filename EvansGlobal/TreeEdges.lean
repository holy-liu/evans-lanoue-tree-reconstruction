import ELModel

/-! Intrinsic splits of a tree. The criterion for an edge to belong to
the infimum of connected subgraphs is proved here, including empty sets. -/
open SimpleGraph
namespace ELModel
noncomputable section

variable {V : Type} {G : SimpleGraph V} {e f : Sym2 V} {U R : Set V}

def Side (G : SimpleGraph V) (e : Sym2 V) (U : Set V) : Prop :=
  ∀ x y, (x ∈ U ↔ y ∈ U) ↔ (G.deleteEdges {e}).Reachable x y

theorem Side.compl (h : Side G e U) : Side G e Uᶜ := by
  intro x y
  rw [Set.mem_compl_iff,Set.mem_compl_iff,not_iff_not,h]

private theorem cover_aux {u v x y : V} (p : G.Walk x y)
    (h : (G.deleteEdges {s(u,v)}).Reachable y u ∨
      (G.deleteEdges {s(u,v)}).Reachable y v) :
    (G.deleteEdges {s(u,v)}).Reachable x u ∨
    (G.deleteEdges {s(u,v)}).Reachable x v := by
  induction p with
  | nil => exact h
  | @cons i j k a p ih =>
    by_cases m : s(i,j)=s(u,v)
    · rcases Sym2.eq_iff.mp m with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact .inl (.refl _)
      · exact .inr (.refl _)
    · have b : (G.deleteEdges {s(u,v)}).Adj i j :=
        deleteEdges_adj.mpr ⟨a,fun q => m (Set.mem_singleton_iff.mp q)⟩
      exact (ih h).imp (fun z => b.reachable.trans z) (fun z => b.reachable.trans z)

theorem sides_exist (h : G.IsTree) (m : e ∈ G.edgeSet) :
    ∃ U, Side G e U := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    let D := G.deleteEdges {s(u,v)}
    have cover (x : V) : D.Reachable x u ∨ D.Reachable x v := by
      obtain ⟨p⟩ := h.connected.preconnected x u
      exact cover_aux p (.inl (.refl _))
    refine ⟨{x | D.Reachable x u},?_⟩
    intro x y
    change (D.Reachable x u ↔ D.Reachable y u) ↔ D.Reachable x y
    constructor
    · intro a
      rcases cover x with b|b
      · exact b.trans (a.mp b).symm
      · rcases cover y with c|c
        · exact (a.mpr c).trans c.symm
        · exact b.trans c.symm
    · intro a
      exact ⟨a.symm.trans,a.trans⟩

theorem Side.separates {u v : V} (h : G.IsTree) (a : G.Adj u v)
    (p : Side G s(u,v) U) : ¬ (u ∈ U ↔ v ∈ U) := by
  rw [p]
  exact isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp h.isAcyclic
    ((mem_edgeSet _).mpr a))

def slab (G : SimpleGraph V) (U : Set V) : G.Subgraph := (⊤ : G.Subgraph).induce U

theorem Side.connected (p : Side G e U) (n : U.Nonempty) :
    (slab G U).Connected := by
  obtain ⟨v,hv⟩ := n
  let D := G.deleteEdges {e}
  let c := D.connectedComponentMk v
  have h : U = c.supp := by
    ext x
    rw [ConnectedComponent.mem_supp_iff]
    change x ∈ U ↔ D.connectedComponentMk x=D.connectedComponentMk v
    rw [ConnectedComponent.eq]
    exact (show x ∈ U ↔ (x ∈ U ↔ v ∈ U) by simp [hv]).trans (p x v)
  rw [h,slab,← connected_induce_iff]
  apply Connected.mono _ c.connected_toSimpleGraph
  intro x y a
  exact deleteEdges_le {e} a

theorem Side.avoids (h : G.IsTree) (m : e ∈ G.edgeSet) (p : Side G e U) :
    e ∉ (slab G U).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro a
    have b := Subgraph.mem_edgeSet.mp a
    exact p.separates h ((mem_edgeSet _).mp m) ⟨fun _ => b.snd_mem,fun _ => b.fst_mem⟩

theorem reach_inside {H : G.Subgraph} (h : H.Connected) (b : e ∉ H.edgeSet)
    {x y : V} (hx : x ∈ H.verts) (hy : y ∈ H.verts) :
    (G.deleteEdges {e}).Reachable x y := by
  let φ : H.coe →g G.deleteEdges {e} :=
    { toFun := Subtype.val
      map_rel' := by
        intro i j a
        refine deleteEdges_adj.mpr ⟨H.adj_sub a,?_⟩
        intro w
        have eq : s(i.val,j.val) = e := Set.mem_singleton_iff.mp w
        exact b (eq ▸ (Subgraph.mem_edgeSet.mpr (show H.Adj i.val j.val from a))) }
  exact (h.coe.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map φ

def Cross (A U : Set V) := (∃ x ∈ A, x ∈ U) ∧ ∃ y ∈ A, y ∉ U

theorem Side.forces (p : Side G e U) {H : G.Subgraph} (a : H.Connected)
    (c : Cross H.verts U) : e ∈ H.edgeSet := by
  obtain ⟨⟨x,hx,xu⟩,⟨y,hy,yu⟩⟩ := c
  by_contra b
  exact yu (((p x y).mpr (reach_inside a b hx hy)).mp xu)

theorem Side.criterion (h : G.IsTree) (m : e ∈ G.edgeSet) (p : Side G e U)
    (A : Set V) : e ∈ (smallestSubtree G A).edgeSet ↔ Cross A U := by
  constructor
  · intro a
    have q : A.Nonempty := by
      by_contra z
      obtain ⟨v⟩ := h.connected.nonempty
      rw [single G A v (fun x hx => (z ⟨x,hx⟩).elim)] at a
      exact a
    have no (R : Set V) (r : Side G e R) (sub : A ⊆ R) : False := by
      have k : smallestSubtree G A ≤ slab G R :=
        sInf_le (show A ⊆ (slab G R).verts ∧ (slab G R).Connected from
          ⟨sub, r.connected (q.mono sub)⟩)
      exact r.avoids h m (Subgraph.edgeSet_mono k a)
    constructor
    · by_contra z
      exact no Uᶜ p.compl (fun x hx u => z ⟨x,hx,u⟩)
    · by_contra z
      exact no U p (fun x hx => Classical.byContradiction fun u => z ⟨x,hx,u⟩)
  · rintro ⟨⟨x,hx,xu⟩,⟨y,hy,yu⟩⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [smallestSubtree,Subgraph.mem_edgeSet,Subgraph.sInf_adj]
      refine ⟨?_,(mem_edgeSet _).mp m⟩
      rintro H ⟨sub,conn⟩
      exact Subgraph.mem_edgeSet.mp (p.forces conn ⟨⟨x,sub hx,xu⟩,⟨y,sub hy,yu⟩⟩)

theorem Side.no_four (p : Side G e U) (r : Side G f R) (a : Cross U R)
    (b : Cross Uᶜ R) : False := by
  have k := r.forces (p.connected ⟨a.1.choose,a.1.choose_spec.1⟩) a
  have l := r.forces (p.compl.connected ⟨b.1.choose,b.1.choose_spec.1⟩) b
  induction f using Sym2.inductionOn with
  | _ i j =>
    have q : i ∈ U := (Subgraph.mem_edgeSet.mp k).fst_mem
    have w : i ∈ Uᶜ := (Subgraph.mem_edgeSet.mp l).fst_mem
    exact w q

end
end ELModel

#print axioms ELModel.Side.compl
#print axioms ELModel.sides_exist
#print axioms ELModel.Side.separates
#print axioms ELModel.Side.connected
#print axioms ELModel.Side.avoids
#print axioms ELModel.reach_inside
#print axioms ELModel.Side.forces
#print axioms ELModel.Side.criterion
#print axioms ELModel.Side.no_four

