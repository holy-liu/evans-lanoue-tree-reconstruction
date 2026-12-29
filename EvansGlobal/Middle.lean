import Bridge
import SecondCut

/-! A second cut recovers the law joining the two residual forests
even if every total, stem and unrooted half record coincides. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


theorem Major.double_cut (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (st : u C=u D) (g : Record → ℝ) :
    mix s W u (h+b) (cutTest (h+b) (b+b) (fun _ => g))-(u C:ℝ)*mix s W u (b+b) g=
      2*(u C:ℝ)^2*nu ((A\C)∪(B\D)) W g := by
  have k := x.pos
  have l := x.high
  have i := x.gap
  have z := (x.tree.on_subset (show s\C ⊆ s from sdiff_subset)).select (b+b) (by omega)
    (by rw [x.out_size];omega) g
  have r := (y.tree.on_subset (show s\D ⊆ s from sdiff_subset)).select (b+b) (by omega)
    (by rw [y.out_size];omega) g
  rw [x.out_size,x.second y] at z
  rw [y.out_size,y.second x,union_comm (B\D)] at r
  rw [x.double_out y,z,r,x.small_mix (by omega) (by omega),st]
  ring

theorem Major.mid_law (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D') :
    nu ((A\C)∪(B\D)) W=nu ((A'\C')∪(B'\D')) V := by
  have k := x.pos
  have l := x.bt
  have n := x.same_n a.toHalves
  funext g
  have c : (0:ℝ)<u C := by exact_mod_cast x.st
  apply mul_left_cancel₀ (show 2*(u C:ℝ)^2 ≠ 0 by positivity)
  rw [← x.double_cut y st,x.mix_eq a.toHalves same,
    x.tree.transfer a.tree n same (b+b) (by omega) (by rw [x.full];omega),eq,
    a.double_cut d (by omega)]

theorem Good.induced (p : Good s W u) (z : 0<u A) (k : Proper B C)
    (h : A∩B=C) : 0<restrict s u B C := by
  rw [restrict,sumAt,if_pos k]
  have a := p.active A |>.mpr z
  have v := single_le_sum (f:=fun i => if id i∩B=C then u i else 0)
    (fun i (_ : i∈cuts s u) => Nat.zero_le _) a
  rw [id_eq,if_pos h] at v
  exact z.trans_le v

theorem Major.mid_compl (x : Major s A B C W u h m b) (_y : Major s B A D W u h m b) :
    ((A\C)∪(B\D))\(A\C)=B\D := by
  have d : Disjoint (A\C) (B\D) := x.dis.mono sdiff_subset sdiff_subset
  ext i
  have z : i∈B\D → i∉A\C := fun g => disjoint_left.mp d.symm g
  simp only [mem_sdiff (s:=(A\C)∪(B\D)),mem_union]
  tauto

theorem Major.bal_mid (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    Balanced ((A\C)∪(B\D)) (restrict s u ((A\C)∪(B\D))) (A\C) := by
  have i := x.res_size x.mem
  have j := x.mid_size y
  have n := x.pos
  refine ⟨x.tree.induced x.edge.1 ⟨x.res_nonempty x.mem,subset_union_left,
    fun h' => by have := card_le_card h';omega⟩ ?_,by omega⟩
  rw [inter_union_distrib_left,inter_eq_right.mpr sdiff_subset,
      disjoint_iff_inter_eq_empty.mp (x.dis.mono_right sdiff_subset),union_empty]

theorem Major.res_pair (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D')
    (sum : F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v) :
    (F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
      (F (A\C) u=F (B'\D') v ∧ F (B\D) u=F (A'\C') v) := by
  have l := x.mid_law y a d same st eq eq'
  have m := (x.mid_size y).trans (a.mid_size d).symm
  have e := (x.tree.on_subset (x.mid_sub y)).edge_law (a.tree.on_subset (a.mid_sub d)) m l
    (x.bal_mid y) (a.bal_mid d)
  rw [x.mid_compl y,a.mid_compl d] at e
  have q := gen_pair b (x.res_size x.mem) (y.res_size y.mem) (a.res_size a.mem) (d.res_size d.mem) e
  have t := gen_eq m l
  rw [x.internal y,a.internal d,q,x.end_length a.toHalves same] at t
  have prod := mul_left_cancel₀ (Z_ne (v A')) (add_left_cancel t)
  apply BalancedDepth.pair _ _ _ _ sum
  linear_combination prod + sum


end
end Splits

#print axioms Splits.Major.double_cut
#print axioms Splits.Major.mid_law
#print axioms Splits.Good.induced
#print axioms Splits.Major.mid_compl
#print axioms Splits.Major.bal_mid
#print axioms Splits.Major.res_pair

