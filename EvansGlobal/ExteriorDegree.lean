import Bridge
import JointPositions

/-! A degree test for labelled exteriors. Given the ordinary law of the
opposite half, coefficients above h already identify the entire rooted
polynomial of the small side. No ordering of its leaves is required. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open Polynomial RootBranch

theorem part_degree (n : A.Nonempty) (u : Lengths α) :
    (F A u-1).natDegree=A.card := by
  rw [natDegree_sub_eq_left_of_natDegree_lt,F_degree]
  rw [natDegree_one,F_degree]
  exact card_pos.mpr n

theorem degree_Z_mul (e : ℕ) (L : P) : (Z e*L).natDegree=L.natDegree := by
  exact natDegree_C_mul (p:=L) (zp_ne e)

theorem Halves.child_short (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (eq : nu A W=nu A' V) : (child A u-child A' v).natDegree≤m := by
  have r := p.join.left.short p.bound
  have d := q.join.left.short q.bound
  rw [gen_eq (p.size.trans q.size.symm) eq] at r
  rw [show child A u-child A' v=(F A (strip A u)-gen A' V)-(F A' (strip A' v)-gen A' V)
    by unfold child;ring]
  exact (natDegree_sub_le _ _).trans (max_le r d)

theorem Major.res_from_exterior (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (out : gen (s\C) W=gen (t\C') V) : F (A\C) u=F (A'\C') v := by
  rw [x.exterior,a.exterior,← gen_eq (x.flip.size.trans a.flip.size.symm) right,
    ← x.end_length a.toHalves same] at out
  have r : Z (u A)*((F (A\C) u-F (A'\C') v)*(child B u-1))=
      gen (A'\C') V-gen (A\C) W+
        Z (u A)*((F (A'\C') v-1)*(child B' v-child B u)) := by
    linear_combination out
  have n := (x.tree.proper x.flip.edge.1).1
  have bnd : (Z (u A)*((F (A\C) u-F (A'\C') v)*(child B u-1))).natDegree≤h := by
    rw [r]
    apply natDegree_add_le _ _ |>.trans
    apply max_le
    · apply natDegree_sub_le _ _ |>.trans
      rw [gen_exact,gen_exact,x.res_size x.mem,a.res_size a.mem,max_self]
      exact x.bt.le
    · rw [degree_Z_mul]
      apply natDegree_mul_le.trans
      rw [part_degree (a.res_nonempty a.mem),a.res_size a.mem,← x.gap,add_comm b]
      exact Nat.add_le_add_right (a.flip.child_short x.flip right.symm) b
  apply sub_eq_zero.mp
  by_contra k
  rw [degree_Z_mul,child,natDegree_mul k (nonunit n _),part_degree n,x.flip.size] at bnd
  have j := eq_C_of_natDegree_eq_zero (p:=F (A\C) u-F (A'\C') v) (by omega)
  have z : (F (A\C) u-F (A'\C') v).eval 1=0 := by
    rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]
  rw [j,eval_C] at z
  exact k (by rw [j,z,map_zero])

theorem Major.labelled [Nonempty β] (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (out : nu (s\C) W=nu (t\C') V) : Same s u t v := by
  have j := gen_eq (x.out_size.trans a.out_size.symm) out
  exact x.same_exterior a same right (x.res_from_exterior a same right j) j


end
end Splits

#print axioms Splits.part_degree
#print axioms Splits.degree_Z_mul
#print axioms Splits.Halves.child_short
#print axioms Splits.Major.res_from_exterior
#print axioms Splits.Major.labelled

