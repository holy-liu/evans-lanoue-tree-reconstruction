import Plot

/-! Incidence of consecutive subset sizes, with a distinguished element.
The weighted form divides out the order of successive removals. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

theorem incident {R : Type} [AddCommMonoid R] (s : Finset α) (j : ℕ)
    (f : Finset α → α → R) :
    (∑ A ∈ s.powersetCard j, ∑ i ∈ s\A,f A i)=
      ∑ B ∈ s.powersetCard (j+1), ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ hA
    obtain ⟨a,h⟩ := mem_sigma.mp hA
    obtain ⟨sA,k⟩ := mem_powersetCard.mp a
    obtain ⟨l,n⟩ := mem_sdiff.mp h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset l sA,
      by simp only [card_insert_of_notMem n,k]⟩,mem_insert_self _ _⟩
  · rintro ⟨A,i⟩ hA
    obtain ⟨a,h⟩ := mem_sigma.mp hA
    obtain ⟨sA,k⟩ := mem_powersetCard.mp a
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sA,
      by rw [card_erase_of_mem h,k,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨sA h,notMem_erase _ _⟩⟩
  · rintro ⟨A,i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨A,i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨A,i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

theorem insert_count {R : Type} [CommSemiring R] (s : Finset α) (j : ℕ)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard j, ∑ i ∈ s\A,f (insert i A))=
      (↑(j+1:ℕ):R)*∑ B ∈ s.powersetCard (j+1), f B := by
  rw [incident s j (fun A i => f (insert i A)),mul_sum]
  refine sum_congr rfl fun B hb => ?_
  trans ∑ _ ∈ B, f B
  · exact sum_congr rfl fun i hi => by rw [insert_erase hi]
  · rw [sum_const,(mem_powersetCard.mp hb).2,nsmul_eq_mul]

theorem rest_insert (s C : Finset α) (J : Finset (Finset α)) :
    rest s (insert C J)=rest s J\C := by
  rw [rest,gather,biUnion_insert,rest,gather,id_eq]
  ext i
  simp only [mem_sdiff,mem_union]
  tauto

@[simp] theorem rest_empty (s : Finset α) : rest s ∅=s := by
  simp [rest,gather]

theorem rest_sub (s : Finset α) (J : Finset (Finset α)) : rest s J ⊆ s := sdiff_subset

theorem rest_union (s : Finset α) (I J : Finset (Finset α)) :
    rest s (I∪J)=rest (rest s I) J := by
  rw [rest,gather,union_biUnion,rest,rest,gather,gather]
  ext i
  simp only [mem_sdiff,mem_union]
  tauto

theorem rest_change (s : Finset α) (J : Finset (Finset α)) (h : C ∈ J) (sub : C ⊆ s)
    (dis : ∀ D ∈ J, C≠D → Disjoint C D) :
    rest s (J.erase C)=C∪rest s J := by
  have z : C ⊆ rest s (J.erase C) := by
    intro i hi
    refine mem_sdiff.mpr ⟨sub hi,fun k => ?_⟩
    obtain ⟨D,hd,l⟩ := in_gather.mp k
    obtain ⟨n,t⟩ := mem_erase.mp hd
    exact disjoint_left.mp (dis _ t n.symm) hi l
  have e := rest_insert s C (J.erase C)
  rw [insert_erase h] at e
  rw [e,union_sdiff_of_subset z]


end
end Splits

#print axioms Splits.incident
#print axioms Splits.insert_count
#print axioms Splits.rest_insert
#print axioms Splits.rest_empty
#print axioms Splits.rest_sub
#print axioms Splits.rest_union
#print axioms Splits.rest_change

