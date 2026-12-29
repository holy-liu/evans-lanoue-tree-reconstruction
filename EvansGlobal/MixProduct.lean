import Bridge
import Recognition

/-! Global products and weighted exterior sums for the final assignment. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open Polynomial RootBranch

def crossing (A B C : Finset α) (u : Lengths α) := (F (A\C) u-1)*(child B u-1)

theorem Major.gen_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) :
    (u C:P)*gen (s\C) W+(u D:P)*gen (s\D) W=
      (v C':P)*gen (t\C') V+(v D':P)*gen (t\D') V := by
  apply probes
  intro j
  have e := congrFun (x.mix_eq a.toHalves same) (genTest (h+b) j)
  rw [x.double_out y,a.double_out d] at e
  rw [map_add,map_add,probe_smul,probe_smul,probe_smul,probe_smul,
    ← gen_obs,← gen_obs,← gen_obs,← gen_obs,x.out_size,y.out_size,a.out_size,d.out_size]
  exact e

theorem Major.sum_cross [Nonempty β] (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (l : u C=v C') (r : u D=v D') (p : F (A\C) u=F (A'\C') v) (q : F (B\D) u=F (B'\D') v) :
    ((u C:P)*(F (A\C) u-1))*(child B u-1)+((u D:P)*(F (B\D) u-1))*(child A u-1)=
    ((u C:P)*(F (A\C) u-1))*(child B' v-1)+((u D:P)*(F (B\D) u-1))*(child A' v-1) := by
  have z := x.gen_out y a d same
  have i := (x.residual x.mem).from_root (a.residual a.mem) p
  have j := (y.residual y.mem).from_root (d.residual d.mem) q
  rw [x.exterior,y.exterior,a.exterior,d.exterior,← i,← j,← p,← q,
      ← gen_eq (x.size.trans a.size.symm) left,← gen_eq (y.size.trans d.size.symm) right,
      ← l,← r,x.central,a.central,← x.end_length a.toHalves same] at z
  apply mul_left_cancel₀ (Z_ne (u A))
  linear_combination z

theorem mass_score (x : Major s A B C W u h m b)
    {R : Finset β} (n : R.card=h) (v : Lengths β) :
    (((u C:P)*(F (A\C) u-1))*(child R v-1)).map constantCoeff =
      ((u C:ℚ[X])*(X^b-1))*(X^h-1) := by
  simp only [child,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_natCast,F_spec,x.res_size x.mem,n]

theorem diff_score (x : Major s A B C W u h m b) (_y : Major s B A D W u h m b)
    (z : u C≠u D) :
    ((u C:ℚ[X])*(X^b-1))*(X^h-1)≠((u D:ℚ[X])*(X^b-1))*(X^h-1) := by
  intro e
  have l := congrArg (fun P : ℚ[X] => P.eval 0) e
  have n := x.pos
  have i := n.trans x.bt
  simp [zero_pow n.ne',zero_pow i.ne'] at l
  exact z l

theorem Major.distinct [Nonempty β] (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (l : u C=v C') (r : u D=v D') (p : F (A\C) u=F (A'\C') v) (q : F (B\D) u=F (B'\D') v)
    (z : u C≠u D) : Same s u t v := by
  have w := x.sum_cross y a d same left right l r p q
  have p1 := mul_ne_zero (show (u C:P)≠0 by exact_mod_cast x.st.ne') (nonunit (x.res_nonempty x.mem) u)
  have p2 := mul_ne_zero (show (u D:P)≠0 by exact_mod_cast y.st.ne') (nonunit (y.res_nonempty y.mem) u)
  have e := JointProduct.scored (fun P : P => P.map constantCoeff) _ _ _ _ _ _ p1 p2
    (x.product a.toHalves same) w (by
      rw [mass_score x y.size,mass_score y a.size]
      exact diff_score x y z)
  exact x.by_one a.toHalves same (sub_left_inj.mp e.1)


end
end Splits

#print axioms Splits.Major.gen_out
#print axioms Splits.Major.sum_cross
#print axioms Splits.mass_score
#print axioms Splits.diff_score
#print axioms Splits.Major.distinct

