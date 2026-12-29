import Eliminate

/-! Isolating the two corrections in the sequential-cut identity. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {f : LossTest}

omit [DecidableEq α] in
theorem sum_big {R : Type} [AddCommMonoid R] (s : Finset α) (u : Lengths α) (j : ℕ)
    (f : Finset α → R) (z : ∀ C ⊆ s,C.card=j → u C=0 → f C=0) :
    (∑ C ∈ s.powersetCard j,f C)=∑ C ∈ big s u j,f C := by
  symm
  refine sum_subset (fun C hC => ?_) ?_
  · obtain ⟨sub,_,sz⟩ := mem_big.mp hC
    exact mem_powersetCard.mpr ⟨sub,sz⟩
  · intro C hC off
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hC
    exact z C sub sz (Nat.eq_zero_of_not_pos fun k => off (mem_big.mpr ⟨sub,k,sz⟩))

theorem Good.opposite_sum {R : Type} [AddCommMonoid R] (p : Good s W u)
    {j : ℕ} (eq : s.card-m=j) (le : m ≤ s.card)
    (f : Finset α → R) (z : ∀ C ⊆ s,C.card=j → u C=0 → f C=0) :
    (∑ C ∈ s.powersetCard j,f C)=∑ C ∈ big s u m,f (s\C) := by
  subst j
  rw [complements s m le]
  apply sum_big
  intro C a k w
  apply z _ sdiff_subset
  · rw [card_sdiff_of_subset a,k]
  · rw [p.complement a,w]

def charge (D : Finset α) (u : Lengths α) (e : ℕ) (f : LossTest) :=
  packet D u 0 f-packet D u e f

def pulse (D : Finset α) (u : Lengths α) (e a : ℕ) (f : LossTest) :=
  (e:ℝ)*charge D u a f+(a:ℝ)*charge D u e f

def signal (A : Finset α) (u : Lengths α) (m e : ℕ) (f : LossTest) :=
  ∑ C ∈ big A u m,pulse (A\C) u e (u C) f

theorem Halves.center_sum (p : Halves s A B W u h m b) (z : OpenTest f) :
    (∑ D ∈ A.powersetCard b,lossMark s D W f)-
      nu A W (deleteTest h b f (fun _ => 1)) =
        ∑ C ∈ big A u m,charge (A\C) u (u C) f := by
  have l := delete_observed A W (b:=b) (by rw [p.size];exact p.bt.le) f (fun _ => 1)
  rw [p.size] at l
  simp only [nu_mass,mul_one] at l
  rw [l,← sum_sub_distrib]
  have k : A.card-m=b := by rw [p.size,← p.gap];omega
  rw [← k,complements A m (p.less.le.trans_eq p.size.symm)]
  rw [sum_big A u m _ (by
    intro C sub eq zero
    have r : (A\C).card=b := by rw [card_sdiff_of_subset sub,eq,k]
    have n : A\(A\C) ∉ big A u m := by
      rw [Finset.sdiff_sdiff_eq_self sub,mem_big,zero]
      simp
    exact sub_eq_zero.mpr (p.normal_center sdiff_subset r n _))]
  exact sum_congr rfl fun _ x => by rw [p.full_mark x z,p.center_mark x z];rfl

def outer (s C : Finset α) (W : Lengths α) (b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  (∑ D ∈ (s\C).powersetCard b,lossMark s D W f*nu ((s\C)\D) W g)-
    nu (s\C) W (deleteTest (s\C).card b f g)

theorem Halves.outer_sum (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) (g : Record → ℝ) :
    outer s C W b f g=charge (A\C) u (u A) f*nu B W g := by
  have k : A\C ∈ (s\C).powersetCard b := mem_powersetCard.mpr
    ⟨by rw [p.outside x];exact subset_union_left,p.res_size x⟩
  have l := (card_le_card (mem_powersetCard.mp k).1)
  rw [p.res_size x] at l
  rw [outer,delete_observed _ _ l,← sum_sub_distrib,sum_eq_single_of_mem _ k]
  · rw [p.full_mark x z,p.outer_mark x z,p.remove_rest x,← sub_mul];rfl
  · intro D hD n
    obtain ⟨a,c⟩ := mem_powersetCard.mp hD
    rw [p.normal_outer x a c n,sub_self]


end
end Splits

#print axioms Splits.sum_big
#print axioms Splits.Good.opposite_sum
#print axioms Splits.Halves.center_sum
#print axioms Splits.Halves.outer_sum

