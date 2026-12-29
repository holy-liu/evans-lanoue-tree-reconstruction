import Directions
import Mathlib.Tactic.Tauto

/-! Median representations by three leaves. All votes are over real graph
sides, so no pairwise distance reconstruction theorem is assumed. -/
open SimpleGraph
namespace ELModel
noncomputable section
variable {V : Type} {G : SimpleGraph V} {v a b c x y z : V} {e : Sym2 V} {U R : Set V}

def most (x y z : V) (U : Set V) :=
  (x ∈ U ∧ y ∈ U) ∨ (x ∈ U ∧ z ∈ U) ∨ (y ∈ U ∧ z ∈ U)

theorem most.mono (m : most x y z U) (s : U ⊆ R) : most x y z R :=
  m.imp (And.imp (@s _) (@s _)) (Or.imp (And.imp (@s _) (@s _)) (And.imp (@s _) (@s _)))

theorem most.compl : most x y z Uᶜ ↔ ¬most x y z U := by
  simp only [most,Set.mem_compl_iff]
  tauto

def Median (G : SimpleGraph V) (x y z v : V) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U → (v ∈ U ↔ most x y z U)

theorem of_center (h : G.IsTree)
    (m : ∀ b, G.Adj v b → ¬most x y z (ray G v b)) :
    Median G x y z v := by
  have hit {e : Sym2 V} (U : Set V) (p : Side G e U) (u : most x y z U) : v ∈ U := by
    by_contra w
    obtain ⟨t,ht⟩ : U.Nonempty := u.elim (fun a => ⟨x,a.1⟩)
      (fun a => a.elim (fun q => ⟨x,q.1⟩) (fun q => ⟨y,q.1⟩))
    obtain ⟨b,vb,tb⟩ := first_direction h (show t≠v by intro f;exact w (f ▸ ht))
    exact m b vb (u.mono (p.inside h vb w ht tb))
  intro d _ U p
  exact ⟨fun hv => Classical.byContradiction fun q => hit _ p.compl (most.compl.mpr q) hv,
    hit U p⟩

theorem eq_of_signs (h : G.IsTree)
    (same : ∀ e ∈ G.edgeSet, ∀ U, Side G e U → (a ∈ U ↔ b ∈ U)) : a=b := by
  by_contra ne
  obtain ⟨i,bi,ai⟩ := first_direction h ne
  exact behind h bi ((same _ ((mem_edgeSet _).mpr bi) _ (towards h bi)).mp ai)

theorem Median.unique (h : G.IsTree) (p : Median G x y z a) (q : Median G x y z b) : a=b :=
  eq_of_signs h fun e he U s => (p e he U s).trans (q e he U s).symm

variable [Fintype V]

theorem median_exists (h : G.IsTree) (x y z : V) : ∃ v, Median G x y z v := by
  by_cases r : ∃ a b, G.Adj a b ∧ most x y z (ray G a b)
  · obtain ⟨a,b,ab,m⟩ := r
    obtain ⟨i,j,ij,ijm,k⟩ := min_ray (most x y z) ab m
    refine ⟨j,of_center h ?_⟩
    intro t jt u
    by_cases it : i=t
    · subst t
      rw [opposite h ij,most.compl] at u
      exact u ijm
    exact k _ _ jt u (narrower h ij jt it)
  · obtain ⟨v⟩ := h.connected.nonempty
    exact ⟨v,of_center h (fun t vt m => r ⟨v,t,vt,m⟩)⟩

variable [DecidableRel G.Adj]

theorem located {ℓ : Sym2 V → ℝ} (g : IsReducedTree G ℓ) (v : V) :
    ∃ x y z : Leaf G, Median G x.val y.val z.val v := by
  by_cases hv : G.degree v=1
  · refine ⟨⟨v,hv⟩,⟨v,hv⟩,⟨v,hv⟩,?_⟩
    intro e _ U _
    simp [most]
  · obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := three_rays g v hv
    obtain ⟨x,hx⟩ := ray_leaf g.1 va
    obtain ⟨y,hy⟩ := ray_leaf g.1 vb
    obtain ⟨z,hz⟩ := ray_leaf g.1 vc
    refine ⟨x,y,z,of_center g.1 ?_⟩
    intro t vt m
    have k {i l : V} (vi : G.Adj v i) (li : l ∈ ray G v i) (lt0 : l ∈ ray G v t) : i=t := by
      by_contra it
      exact Set.disjoint_left.mp (separate g.1 vi vt it) li lt0
    rcases m with u|u|u
    · exact ab ((k va hx u.1).trans (k vb hy u.2).symm)
    · exact ac ((k va hx u.1).trans (k vc hz u.2).symm)
    · exact bc ((k vb hy u.1).trans (k vc hz u.2).symm)

theorem Side.visible {ℓ : Sym2 V → ℝ} {f : Sym2 V} (g : IsReducedTree G ℓ)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (p : Side G e U) (q : Side G f R)
    (same : ∀ l : Leaf G, l.val ∈ U ↔ l.val ∈ R) : U=R ∧ e=f := by
  have ur : U=R := by
    ext v
    obtain ⟨x,y,z,m⟩ := located g v
    rw [m e he U p,m f hf R q,most,most,same x,same y,same z]
  subst R
  obtain ⟨i,j,ij,rfl,_⟩ := p.orient g.1 he
  exact ⟨rfl,p.unique_edge q g.1 ij⟩

end
end ELModel

#print axioms ELModel.most.mono
#print axioms ELModel.most.compl
#print axioms ELModel.of_center
#print axioms ELModel.eq_of_signs
#print axioms ELModel.Median.unique
#print axioms ELModel.median_exists
#print axioms ELModel.located
#print axioms ELModel.Side.visible

