import Paired
import Positions

/-! A largest arm is unique on its own side if it has more than half
of that side's leaves. We track the joint distribution of each
complement and the exact mass of the cut. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


structure Major (s A B C : Finset α) (W u : Lengths α) (h m b : ℕ) : Prop
    extends Halves s A B W u h m b where
  high : b<m
  mem : C ∈ big A u m

theorem Major.st (x : Major s A B C W u h m b) : 0<u C := (mem_big.mp x.mem).2.1
theorem Major.cs (x : Major s A B C W u h m b) : C.card=m := (mem_big.mp x.mem).2.2
theorem Major.subA (x : Major s A B C W u h m b) : C ⊆ A := (mem_big.mp x.mem).1
theorem Major.cs_sub (x : Major s A B C W u h m b) : C ⊆ s := x.subA.trans x.sub

theorem Major.unique (x : Major s A B C W u h m b) : big A u m={C} := by
  ext T
  rw [mem_singleton]
  refine ⟨fun l => ?_,fun k => by rw [k];exact x.mem⟩
  by_contra n
  have d := x.join.left.toGrove.disj (x.arm l) (x.arm x.mem) n
  have i := card_le_card (union_subset (mem_big.mp l).1 x.subA)
  rw [card_union_of_disjoint d,x.cs,(mem_big.mp l).2.2,x.size] at i
  have := x.gap
  have := x.high
  omega

theorem Major.out_size (x : Major s A B C W u h m b) : (s\C).card=h+b := by
  rw [card_sdiff_of_subset x.cs_sub,x.cs,x.full]
  have := x.gap
  omega

theorem Major.own (x : Major s A B C W u h m b) (e : ℕ) (z : ℝ) (j : LossProbe) :
    signal A u m e (spot z j)=EdgeLoss.jump e (u C) (massRoot (A\C) u) z * instances (A\C) u j := by
  rw [signal,x.unique,sum_singleton,pulse_spot]

theorem Major.weight (x : Major s A B C W u h m b) :
    instances (A\C) u (unitTest b)=1 := instances_mass (x.res_size x.mem) x.pos _

theorem Major.presence (x : Major s A B C W u h m b) :
    0<signal A u m (u A) (spot (massRoot (A\C) u) (unitTest b)) := by
  have a : (0:ℝ)<u A := by exact_mod_cast x.edge.1
  have c : (0:ℝ)<u C := by exact_mod_cast x.st
  rw [x.own,x.weight,mul_one,EdgeLoss.start a c]
  exact add_pos a c

theorem Major.both (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    big s u m={C,D} := by
  rw [x.split_big,x.unique,y.unique,singleton_union]

theorem Major.diff (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) : C≠D := by
  intro n
  exact disjoint_left.mp x.dis_big x.mem (n.symm ▸ y.mem)

theorem Halves.out_mix (p : Halves s A B W u h m b) (g : Record → ℝ) :
    mix s W u (h+b) g=∑ T ∈ big s u m,(u T:ℝ)*nu (s\T) W g := by
  have := p.gap
  have := p.full
  rw [mix,p.tree.opposite_sum (m:=m) (by omega) (by omega)
    _ (by intro T _ _ z;simp [z])]
  exact sum_congr rfl fun _ hT => by rw [p.tree.complement (mem_big.mp hT).1]

theorem Major.double_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (g : Record → ℝ) :
    mix s W u (h+b) g=(u C:ℝ)*nu (s\C) W g+(u D:ℝ)*nu (s\D) W g := by
  rw [x.out_mix,x.both y,sum_pair (x.diff y)]

theorem Major.only_out (x : Major s A B C W u h m b) (z : big B u m=∅) (g : Record → ℝ) :
    mix s W u (h+b) g=(u C:ℝ)*nu (s\C) W g := by
  rw [x.out_mix,x.split_big,x.unique,z,union_empty,sum_singleton]

theorem Halves.mix_eq (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) : mix s W u (h+b)=mix t V v (h+b) := by
  have := p.bt
  exact p.tree.transfer q.tree (p.same_n q) same _ (by omega) (by rw [p.full];omega)

theorem Good.restored (p : Good s W u) (k : Proper s C) (sub : D ⊆ C) :
    W ((s\C)∪D)=W (s\C)+root C u D := by
  have a := p.deletion k.2
  have b := p.deletion (b:=C\D) ⟨sdiff_subset.trans k.sub,fun z => k.2.2 (z.trans sdiff_subset)⟩
  have z : s\(C\D)=(s\C)∪D := by
    ext i
    have r : i∈D → i∈s := fun h => k.sub (sub h)
    simp only [mem_sdiff,mem_union]
    tauto
  rw [z] at b
  have g := root_plus C u D
  rw [gap_eq] at g
  omega


end
end Splits

#print axioms Splits.Major.st
#print axioms Splits.Major.cs
#print axioms Splits.Major.subA
#print axioms Splits.Major.cs_sub
#print axioms Splits.Major.unique
#print axioms Splits.Major.out_size
#print axioms Splits.Major.own
#print axioms Splits.Major.weight
#print axioms Splits.Major.presence
#print axioms Splits.Major.both
#print axioms Splits.Major.diff
#print axioms Splits.Halves.out_mix
#print axioms Splits.Major.double_out
#print axioms Splits.Major.only_out
#print axioms Splits.Halves.mix_eq
#print axioms Splits.Good.restored

