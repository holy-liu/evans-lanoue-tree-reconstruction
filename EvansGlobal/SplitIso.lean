import VertexVotes

/-! A bijection of leaves preserving oriented weighted splits extends to a
weighted graph isomorphism of reduced trees. No vertex labels are required. -/
open SimpleGraph
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {σ : Leaf G ≃ Leaf H}

def Charts (σ : Leaf G ≃ Leaf H) (U : Set V) (R : Set W) : Prop :=
  ∀ l : Leaf G, l.val ∈ U ↔ (σ l).val ∈ R

theorem Charts.flip {U : Set V} {R : Set W} (p : Charts σ U R) : Charts σ.symm R U := by
  intro l
  simpa using (p (σ.symm l)).symm

def Covers (σ : Leaf G ≃ Leaf H) (ℓ : Sym2 V → ℝ) (m : Sym2 W → ℝ) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U →
    ∃ f ∈ H.edgeSet, ∃ R, Side H f R ∧ Charts σ U R ∧ m f=ℓ e

def Matches (σ : Leaf G ≃ Leaf H) (v : V) (w : W) :=
  ∀ e ∈ G.edgeSet, ∀ U, Side G e U →
    ∀ f ∈ H.edgeSet, ∀ R, Side H f R → Charts σ U R → (v ∈ U ↔ w ∈ R)

theorem Matches.flip {v : V} {w : W} (p : Matches σ v w) : Matches σ.symm w v :=
  fun f hf R q e he U s a => (p e he U s f hf R q a.flip).symm

theorem matched (g : IsReducedTree G ℓ) (h : H.IsTree) (σ : Leaf G ≃ Leaf H) (v : V) :
    ∃ w, Matches σ v w := by
  obtain ⟨x,y,z,a⟩ := located g v
  obtain ⟨w,b⟩ := median_exists h (σ x).val (σ y).val (σ z).val
  refine ⟨w,?_⟩
  intro e he U p f hf R q s
  rw [a e he U p,b f hf R q,most,most,s x,s y,s z]

theorem Matches.unique {u v : V} {w : W} (h : G.IsTree) (cov : Covers σ ℓ m)
    (a : Matches σ u w) (b : Matches σ v w) : u=v := by
  refine eq_of_signs h ?_
  intro e he U p
  obtain ⟨f,hf,R,q,s,_⟩ := cov e he U p
  exact (a e he U p f hf R q s).trans (b e he U p f hf R q s).symm

theorem extend_leaves (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) :
    ∃ φ : V ≃ W, ∀ v, Matches σ v (φ v) := by
  choose f a using matched g h.1 σ
  choose k b using matched h g.1 σ.symm
  let φ : V ≃ W := ⟨f,k,fun v => (b (f v)).flip.unique g.1 ab (a v),
    fun w => (a (k w)).flip.unique h.1 ba (b w)⟩
  exact ⟨φ,a⟩

theorem across {x y : V} {u v : W} {f : Sym2 W} {R : Set W}
    (k : Covers σ.symm m ℓ) (hx : Matches σ x u) (hy : Matches σ y v)
    (a : G.Adj x y) (hf : f ∈ H.edgeSet) (q : Side H f R) (nu : u ∉ R) (rv : v ∈ R) :
    Charts σ (ray G x y) R ∧ m f=ℓ s(x,y) := by
  obtain ⟨e,he,U,p,c,d⟩ := k f hf R q
  have ny := (hy e he U p f hf R q c.flip).mpr rv
  have nx : x ∉ U := fun t => nu ((hx e he U p f hf R q c.flip).mp t)
  have ef : s(x,y)=e := by
    by_contra z
    exact nx ((p.constant_on a z).mpr ny)
  subst e
  rw [← p.as_ray ny]
  exact ⟨c.flip,d.symm⟩

theorem adjacent {x y : V} {u v : W} (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) (a : Matches σ x u) (b : Matches σ y v)
    (xy : G.Adj x y) : H.Adj u v ∧ m s(u,v)=ℓ s(x,y) := by
  have uv : u ≠ v := by
    intro t
    subst v
    exact xy.ne (a.unique g.1 ab b)
  obtain ⟨i,ui,vi⟩ := first_direction h.1 (Ne.symm uv)
  obtain ⟨j,vj,uj⟩ := first_direction h.1 uv
  have p := towards h.1 ui
  have q := towards h.1 vj
  have f := (mem_edgeSet _).mpr ui
  have d := (mem_edgeSet _).mpr vj
  obtain ⟨c,w⟩ := across ba a b xy f p (behind h.1 ui) vi
  obtain ⟨r,_⟩ := across ba a b xy d q.compl (fun n => n uj) (behind h.1 vj)
  have e := (Side.visible h f d p q.compl (fun l => (c.flip l).trans (r.flip l).symm)).2
  rcases Sym2.eq_iff.mp e with t|t
  · exact (uv t.1).elim
  · rw [t.2] at ui w
    exact ⟨ui,w⟩

theorem isometry (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (ab : Covers σ ℓ m) (ba : Covers σ.symm m ℓ) :
    ∃ φ : G ≃g H, (∀ e ∈ G.edgeSet, m (Sym2.map φ e)=ℓ e) ∧
      ∀ l : Leaf G, φ l.val=(σ l).val := by
  obtain ⟨f,t⟩ := extend_leaves g h ab ba
  let φ : G ≃g H := ⟨f,fun {x y} => ⟨
    fun a => (adjacent h g ba ab (t x).flip (t y).flip a).1,
    fun a => (adjacent g h ab ba (t x) (t y) a).1⟩⟩
  refine ⟨φ,?_,?_⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y => exact (adjacent g h ab ba (t x) (t y) ((mem_edgeSet _).mp he)).2
  · intro l
    have sy : Matches σ l.val (σ l).val := fun _ _ _ _ _ _ _ _ c => c l
    exact (t l.val).flip.unique h.1 ba sy.flip

end
end ELModel

#print axioms ELModel.Charts.flip
#print axioms ELModel.Matches.flip
#print axioms ELModel.matched
#print axioms ELModel.Matches.unique
#print axioms ELModel.extend_leaves
#print axioms ELModel.across
#print axioms ELModel.adjacent
#print axioms ELModel.isometry

