import DepthBound

/-! A union of arms of the same size. Any number can be retained,
including two arms where the common vertex lies on a balanced edge. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

structure Crown (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop extends Plot s W d m where
  pos : 0<m
  full : base s d m=∅

structure Homogeneous (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a : ℕ) : Prop extends UniformEnds s W d t V r m l a where
  emptyBase : base s d m=∅

theorem Crown.size (p : Crown s W d m) : s.card=(big s d m).card*m := by
  have c := p.base_total
  rw [p.full,card_empty,zero_add] at c
  exact c

theorem Crown.total_set (p : Crown s W d m) : gather (big s d m)=s := by
  exact eq_of_subset_of_card_le (gather_sub p.to_arms)
    ((p.size.trans (p.picked_card (Finset.Subset.refl _)).symm).le)

theorem Crown.arms_eq (p : Crown s W d m) : arms s d=big s d m := by
  have g := p.grove.subforest p.to_arms
  rw [p.total_set] at g
  exact g

theorem Crown.portion (p : Crown s W d m) (sub : I ⊆ big s d m) :
    Crown (retain s d m I) W d m :=
  ⟨p.keep_plot I,p.pos,(p.keep_base sub).trans p.full⟩

theorem Crown.retain_eq (p : Crown s W d m) (sub : I ⊆ big s d m) :
    retain s d m I=gather I := by
  have h := (p.portion sub).total_set
  rw [p.keep_big sub] at h
  exact h.symm

theorem Crown.leftover (p : Crown s W d m) (sub : J ⊆ big s d m) :
    Crown (rest s J) W d m := by
  have h := p.portion (show big s d m\J ⊆ big s d m from sdiff_subset)
  rw [retain,Finset.sdiff_sdiff_eq_self sub] at h
  exact h

theorem Crown.lower_rest (p : Crown s W d m) (h : Ceiling s d M) (sub : J ⊆ big s d m) :
    Ceiling (rest s J) d M := by
  rw [p.remainder (sub.trans p.to_arms)]
  exact p.lower h sdiff_subset

theorem Crown.below (p : Crown s W d m) (h : Ceiling s d M) (sub : I ⊆ big s d m) :
    Ceiling (retain s d m I) d M := by
  rw [p.retain_eq sub];exact p.lower h (sub.trans p.to_arms)

theorem Crown.ordinary (p : Crown s W d m) :
    gen s W=F s d-(∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  have h := p.full_gen
  rw [p.full] at h
  simpa [F,gen,p.lay.zero,root_empty] using h

theorem Crown.product (p : Crown s W d m) :
    F s d=∏ A ∈ big s d m,F A d := by
  rw [p.full_factor,p.full,F_empty,one_mul]

theorem Homogeneous.x (k : Homogeneous s W d t V r m l a) : Crown s W d m :=
  ⟨k.p.toPlot,k.p.pos,k.emptyBase⟩

theorem Homogeneous.y (k : Homogeneous s W d t V r m l a) : Crown t V r m := by
  refine ⟨k.q.toPlot,k.q.pos,card_eq_zero.mp ?_⟩
  rw [← k.base_same,k.emptyBase,card_empty]

theorem Homogeneous.three (k : Homogeneous s W d t V r m l a) :
    3≤(big s d m).card := by
  have e := k.p.many
  rw [k.x.size,← two_mul] at e
  exact Nat.lt_of_mul_lt_mul_right e

theorem Homogeneous.turn (k : Homogeneous s W d t V r m l a) :
    Homogeneous t V r s W d m l a := ⟨⟨k.toEvenEnds.flip,k.right_flat,k.left_flat⟩,k.y.full⟩

theorem Homogeneous.by_sum (k : Homogeneous s W d t V r m l a)
    (h : (∑ A ∈ big s d m,F A d)=∑ A ∈ big t r m,F A r) :
    F s d=F t r := by
  have e := gen_eq k.size k.equal
  rw [k.x.ordinary,k.y.ordinary,k.all_gen,h] at e
  exact sub_left_inj.mp (add_right_cancel e)

end
end Splits

#print axioms Splits.Crown.size
#print axioms Splits.Crown.total_set
#print axioms Splits.Crown.arms_eq
#print axioms Splits.Crown.portion
#print axioms Splits.Crown.retain_eq
#print axioms Splits.Crown.leftover
#print axioms Splits.Crown.lower_rest
#print axioms Splits.Crown.below
#print axioms Splits.Crown.ordinary
#print axioms Splits.Crown.product
#print axioms Splits.Homogeneous.x
#print axioms Splits.Homogeneous.y
#print axioms Splits.Homogeneous.three
#print axioms Splits.Homogeneous.turn
#print axioms Splits.Homogeneous.by_sum

