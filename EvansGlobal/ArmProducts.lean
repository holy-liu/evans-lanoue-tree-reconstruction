import ArmDefect

/-! Product and linear correction grouped by actual rooted type.
A catalogue may contain any number of unused types. -/

open Finset Splits
namespace CenterCounts
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

open scoped Classical
variable [Fintype α]

def catalogue (w : Weights α) := (arms univ (live w)).image (code w)

theorem arms_eq (w : Weights α) (c : ArmType) :
    armsOf w c=(arms univ (live w)).filter fun D => code w D=c := by
  ext D
  simp only [armsOf_iff,Arm,mem_filter,mem_arms,live_iff,subset_univ,true_and,true_implies]

theorem mem_cat (w : Weights α) (c : ArmType) :
    c ∈ catalogue w ↔ 0<(armsOf w c).card := by
  simp [catalogue,arms_eq,card_pos,Finset.Nonempty]

theorem grouped_defect (g : Grove univ (live w)) (f : ℕ → ℝ → R) {L : Finset ArmType}
    (sub : catalogue w ⊆ L) :
    table true w univ f-table false w univ f =
      ∑ c ∈ L,(armsOf w c).card • target f c := by
  have ok : ∀ D ∈ arms univ (live w),code w D ∈ L := fun D d => sub (mem_image_of_mem _ d)
  rw [defect_sum g,← sum_fiberwise_of_maps_to ok]
  refine sum_congr rfl fun c _ => ?_
  rw [arms_eq,← sum_const]
  refine sum_congr rfl fun D d => ?_
  rw [← (mem_filter.mp d).2,target,code_eval,code_eval]

theorem grouped_product (g : Grove univ (live w)) {f : ℕ → ℝ → R} (hf : Character f)
    {L : Finset ArmType} (sub : catalogue w ⊆ L) :
    table true w univ f=∏ c ∈ L, typeTable true f c ^ (armsOf w c).card := by
  have ok : ∀ D ∈ arms univ (live w),code w D ∈ L := fun D d => sub (mem_image_of_mem _ d)
  rw [global_product g hf,← prod_fiberwise_of_maps_to ok]
  refine prod_congr rfl fun c _ => ?_
  rw [arms_eq,← prod_const]
  refine prod_congr rfl fun D d => ?_
  rw [← (mem_filter.mp d).2,code_eval]

theorem product_constraint (g : Grove univ (live w)) {f : ℕ → ℝ → R} (hf : Character f)
    {L : Finset ArmType} (sub : catalogue w ⊆ L) :
    (∏ c ∈ L, typeTable true f c ^ (armsOf w c).card) =
      table false w univ f+∑ c ∈ L,(armsOf w c).card • target f c := by
  rw [← grouped_product g hf sub,← grouped_defect g f sub,add_sub_cancel]

end
end CenterCounts

#print axioms CenterCounts.arms_eq
#print axioms CenterCounts.mem_cat
#print axioms CenterCounts.grouped_defect
#print axioms CenterCounts.grouped_product
#print axioms CenterCounts.product_constraint

