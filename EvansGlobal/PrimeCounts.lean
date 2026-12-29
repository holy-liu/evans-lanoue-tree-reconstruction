import Rigidity
import AllOther

/-! The specialization and leading coefficient of a physical arm
are fixed by its size and total length. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}


theorem arm_simple (pos : 0<m) (x : A ∈ big s d m) : SimpleAt (armPart d A) m := by
  have c := (mem_big.mp x).2.2
  refine ⟨pos,?_,?_⟩
  · rw [armPart,natDegree_sub_eq_left_of_natDegree_lt,F_degree,c]
    rw [natDegree_one,F_degree,c];exact pos
  · rw [armPart,spec,Polynomial.map_sub,F_spec,c,Polynomial.map_one]

theorem full_term (A : Finset α) (d : Lengths α) :
    (F A d).coeff A.card=(term (massRoot A d) A.card).coeff A.card := by
  rw [F,gen,finsetSum_coeff,sum_eq_single_of_mem A (mem_powerset.mpr (Finset.Subset.refl _))]
  · rfl
  · intro T hT x
    apply coeff_eq_zero_of_natDegree_lt
    rw [term_degree]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT,x⟩)

theorem arm_lead (pos : 0<m) (x : A ∈ big s d m) :
    (armPart d A).leadingCoeff=(term (massRoot A d) m).coeff m-(1:P).coeff m := by
  have c := (mem_big.mp x).2.2
  rw [leadingCoeff,(arm_simple pos x).deg,armPart,coeff_sub,← c,full_term]

theorem EvenEnds.equal_lead (k : EvenEnds s W d t V r m l) (x : A ∈ big s d m)
    (y : A' ∈ big t r m) :
    (armPart d A).leadingCoeff=(armPart r A').leadingCoeff := by
  rw [arm_lead k.p.pos x,arm_lead k.p.pos y,k.p.top_mass x,k.q.top_mass y,k.left _ x,k.right _ y]

theorem one_in_product {q : P} {g : Finset α → P} (h : A ∈ I) (pr : Prime q)
    (x : q ∣ g A) (once : ¬q*q ∣ g A)
    (other : ∀ B ∈ I,B≠A → ¬q ∣ g B) : ¬q*q ∣ ∏ B ∈ I,g B := by
  rw [← mul_prod_erase I g h]
  obtain ⟨R,e⟩ := x
  rw [e,mul_assoc,mul_dvd_mul_iff_left pr.ne_zero]
  intro z
  rcases pr.dvd_or_dvd z with w|w
  · exact once (by rw [e];exact mul_dvd_mul_left _ w)
  obtain ⟨B,b,v⟩ := (pr.dvd_finsetProd_iff _).mp w
  exact other _ (mem_erase.mp b).2 (mem_erase.mp b).1 v

theorem two_in_product {q : P} {g : Finset α → P} (h : A ∈ I)
    (le : 3≤I.card) (other : ∀ B ∈ I,B≠A → q ∣ g B) : q*q ∣ ∏ B ∈ I,g B := by
  have c : 1<(I.erase A).card := by rw [card_erase_of_mem h];omega
  obtain ⟨B,b,C,z,ne⟩ := one_lt_card.mp c
  have w := (mem_erase.mp b).2
  have v := (mem_erase.mp z).2
  rw [← mul_prod_erase I g w]
  exact mul_dvd_mul (other B w (mem_erase.mp b).1)
    ((other C v (mem_erase.mp z).1).trans
      (dvd_prod_of_mem g (mem_erase.mpr ⟨ne.symm,v⟩)))

end
end Splits

#print axioms Splits.arm_simple
#print axioms Splits.full_term
#print axioms Splits.arm_lead
#print axioms Splits.EvenEnds.equal_lead
#print axioms Splits.one_in_product
#print axioms Splits.two_in_product

