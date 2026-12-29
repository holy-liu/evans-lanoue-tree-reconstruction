import Crown

/-! Alternating removal cancels the entire additive correction on
each arm. The transform uses the ordinary polynomials, including the
one-arm and empty terms. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

omit [DecidableEq α] in
theorem alternating_zero {R : Type} [CommRing R] (s : Finset α) (h : s.Nonempty) :
    (∑ A ∈ s.powerset,(-1:R)^A.card)=0 := by
  classical
  have k := Finset.prod_add (fun _ : α => (-1:R)) (fun _ => 1) s
  simpa [zero_pow (card_pos.mpr h).ne'] using k.symm

theorem forget_one {R : Type} [CommRing R] (s : Finset α) (le : 2≤s.card) (f : α → R) :
    (∑ A ∈ s.powerset,(-1:R)^A.card*∑ i ∈ s\A,f i)=0 := by
  have k := fun j => reorder_erase s s j (fun i A => (-1:R)^A.card*f i)
  rw [← UniformOrders.collect]
  simp only [mul_sum]
  simp_rw [← k]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have e : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi];omega)
  have m (j : ℕ) (hj : (s.erase i).card<j) : (s.erase i).powersetCard j=∅ :=
    powersetCard_eq_empty.mpr hj
  rw [sum_range_succ,m s.card (by rw [card_erase_of_mem hi];omega),sum_empty,add_zero]
  have n : s.card=(s.erase i).card+1 := by rw [card_erase_of_mem hi];omega
  conv => lhs;arg 1;rw [n]
  rw [UniformOrders.collect,← sum_mul,alternating_zero _ e,zero_mul]

theorem shifted_expand (d : Lengths α) (I : Finset (Finset α)) :
    shifted d I=∑ J ∈ I.powerset,(-1:P)^J.card*∏ A ∈ I\J,F A d := by
  have e := Finset.prod_add (fun _ => (-1:P)) (fun A => F A d) I
  simp only [prod_const,neg_add_eq_sub] at e
  exact e

def removalSum (s : Finset α) (W d : Lengths α) (m j : ℕ) :=
  ∑ J ∈ (big s d m).powersetCard j,gen (rest s J) W

theorem Crown.alternating (p : Crown s W d m) (le : 2≤(big s d m).card) :
    shifted d (big s d m)=∑ j ∈ range ((big s d m).card+1),(-1:P)^j*removalSum s W d m j := by
  rw [shifted_expand]
  have e (J : Finset (Finset α)) (sub : J ⊆ big s d m) :
      (∏ A ∈ big s d m\J,F A d)=gen (rest s J) W+∑ A ∈ big s d m\J,correction A W d := by
    have g := p.leftover sub
    have h := g.lay.aggregate
    rw [g.arms_eq,p.remaining sub,g.product,p.remaining sub] at h
    exact h
  rw [sum_congr rfl (fun J h => congrArg ((-1:P)^J.card * ·) (e J (mem_powerset.mp h)))]
  simp only [mul_add,sum_add_distrib]
  rw [forget_one _ le,add_zero,← UniformOrders.collect]
  refine sum_congr rfl fun j _ => ?_
  rw [removalSum,mul_sum]
  exact sum_congr rfl fun J h => by rw [(mem_powersetCard.mp h).2]

end
end Splits

#print axioms Splits.alternating_zero
#print axioms Splits.forget_one
#print axioms Splits.shifted_expand
#print axioms Splits.Crown.alternating

