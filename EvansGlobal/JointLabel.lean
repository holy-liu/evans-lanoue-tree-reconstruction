import MixProduct
import Middle

/-! The second-degree coefficient labels the residual depth profiles,
even when their rooted polynomials are initially known only as a pair. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open RootBranch Polynomial

theorem Major.partition_depth (x : Major s A B C W u h m b) :
    Splits.D A u=profile (A\C) u+X^(u C)*Splits.D C u := by
  have g := x.join.left.toGrove
  have j : Splits.D A u= (∑ i ∈ C,(X:K)^value A u {i})+∑ i ∈ A\C,(X:K)^value A u {i} := by
    rw [← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset x.subA]
    rfl
  rw [j,add_comm,Splits.D,profile,profile,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [x.within x.mem (singleton_subset_iff.mpr hi)]
  refine sum_congr rfl fun i hi => ?_
  have l := (g.beside (x.arm x.mem)).add g.empty (singleton_subset_iff.mpr hi) (empty_subset _)
  rw [union_empty,union_sdiff_of_subset x.subA,root_empty,add_zero,
      root_congr (s:=C) (fun _ sub => unstrip (x.big_proper x.mem) sub),
      root_stem x.st (singleton_subset_iff.mpr hi) (singleton_nonempty _)] at l
  rw [value,l,pow_add]

def ResidualPair (A B C D : Finset α) (u : Lengths α) (A' B' C' D' : Finset β) (v : Lengths β) :=
  (F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
    (F (A\C) u=F (B'\D') v ∧ F (B\D) u=F (A'\C') v)

structure Doubles (s A B C D : Finset α) (W u : Lengths α)
    (t A' B' C' D' : Finset β) (V v : Lengths β) (h m b : ℕ) : Prop where
  k : Paired s A B W u t A' B' V v h m b
  x : Major s A B C W u h m b
  y : Major s B A D W u h m b
  a : Major t A' B' C' V v h m b
  d : Major t B' A' D' V v h m b
  st : u C=u D
  eq : u C=v C'
  eq' : u D=v D'
  pair : ResidualPair A B C D u A' B' C' D' v

variable (k : Doubles s A B C D W u t A' B' C' D' V v h m b)

include k

theorem Doubles.flip : Doubles s B A D C W u t B' A' D' C' V v h m b := by
  refine ⟨k.k.flip,k.y,k.x,k.d,k.a,k.st.symm,k.eq',k.eq,?_⟩
  exact Or.imp And.symm And.symm k.pair

theorem Doubles.total :
    F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v := by
  rcases k.pair with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  · rw [l,r,add_comm]

theorem Doubles.ordinary [Nonempty β] :
    gen (A\C) W+gen (B\D) W=gen (A'\C') V+gen (B'\D') V := by
  have i := k.x.residual k.x.mem
  have j := k.y.residual k.y.mem
  have f := k.a.residual k.a.mem
  have g := k.d.residual k.d.mem
  rcases k.pair with ⟨l,r⟩|⟨l,r⟩
  · rw [i.from_root f l,j.from_root g r]
  · rw [i.from_root g l,j.from_root f r,add_comm]

theorem Doubles.cross_sum [Nonempty β] :
    crossing A B C u+crossing B A D u=crossing A' B' C' v+crossing B' A' D' v := by
  have r := k.x.gen_out k.y k.a k.d k.k.same
  rw [← k.eq,← k.eq',← k.st,← mul_add,← mul_add] at r
  have l := mul_left_cancel₀ (show (u C:P)≠0 by exact_mod_cast k.x.st.ne') r
  rw [k.x.exterior,k.y.exterior,k.a.exterior,k.d.exterior,
    ← gen_eq (k.x.size.trans k.a.size.symm) k.k.left,
    ← gen_eq (k.y.size.trans k.d.size.symm) k.k.right,
    k.x.central,k.a.central,← k.x.end_length k.a.toHalves k.k.same] at l
  apply mul_left_cancel₀ (Z_ne (u A))
  unfold crossing
  linear_combination l - k.ordinary

theorem Doubles.res_depth [Nonempty β] : profile (A\C) u=profile (A'\C') v := by
  have l := congrArg (fun P => row P 1) k.total
  simp only [row_add,row_F] at l
  have r := congrArg (fun P => row P 2) k.cross_sum
  simp only [row_add,crossing,child,row_nonempty2] at r
  have g := k.k.dx
  have d1 := k.k.dy
  unfold Splits.D at g d1
  rw [← g,← d1] at r
  exact (JointProduct.label _ _ _ _ _ _ k.k.ne l r).1

theorem Doubles.cut_depth [Nonempty β] : Splits.D C u=Splits.D C' v := by
  have l := k.k.dx
  rw [k.x.partition_depth,k.a.partition_depth,k.res_depth,k.eq] at l
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel l)


end
end Splits

#print axioms Splits.Major.partition_depth
#print axioms Splits.Doubles.flip
#print axioms Splits.Doubles.total
#print axioms Splits.Doubles.ordinary
#print axioms Splits.Doubles.cross_sum
#print axioms Splits.Doubles.res_depth
#print axioms Splits.Doubles.cut_depth

