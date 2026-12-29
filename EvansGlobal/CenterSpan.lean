import CenterGrove

/-! Each true edge contributes its whole real weight precisely when the
selection meets both sides. On a balanced edge the halves add back to one. -/
open Finset
namespace CenterCounts
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]

def share (D : Finset α) : ℝ :=
  if 2*D.card < Fintype.card α then 1 else if 2*D.card=Fintype.card α then 1/2 else 0

omit [DecidableEq α] in
theorem share_mul (w : Weights α) (D : Finset α) :
    toward w D=share D*w D := by
  unfold toward share
  split
  · rw [one_mul]
  split
  · ring
  · rw [zero_mul]

theorem share_add (D : Finset α) : share D + share (univ \ D)=1 := by
  unfold share
  rw [card_sdiff_of_subset (subset_univ D),card_univ]
  have le := card_le_univ D
  split_ifs <;> try omega
  all_goals norm_num

def rate (S D : Finset α) : ℝ := if Disjoint S D ∨ S ⊆ D then 0 else share D

theorem vs_other (S D : Finset α) : S ⊆ D ↔ Disjoint S (univ \ D) := by
  simp only [Finset.subset_iff,disjoint_left,mem_sdiff,mem_univ,true_and,not_not]

theorem both_rates (S D : Finset α) :
    rate S D + rate S (univ \ D) =
      if ¬Disjoint S D ∧ ¬Disjoint S (univ \ D) then 1 else 0 := by
  have h : S ⊆ univ \ D ↔ Disjoint S D := by
    simp only [Finset.subset_iff,disjoint_left,mem_sdiff,mem_univ,true_and]
  simp only [rate,h,vs_other S D]
  by_cases a : Disjoint S D
  · simp [a]
  by_cases b : Disjoint S (univ \ D)
  · simp [b]
  simp only [a,b,or_self,if_false,not_false_eq_true,and_self,if_true,share_add]

theorem span_cost (w : Weights α) (nn : ∀ D, 0 ≤ w D) (S : Finset α) :
    span false (toward w) univ S =
      ∑ D ∈ (univ : Finset α).powerset,rate S D*w D := by
  rw [span,Splits.cuts,sum_filter]
  refine sum_congr rfl fun D _ => ?_
  have h : 0 ≤ toward w D := by
    rw [share_mul]
    apply mul_nonneg _ (nn D)
    unfold share
    split_ifs <;> norm_num
  have k : cost false (toward w) S D=rate S D*w D := by
    simp only [cost,rate,true_and,ite_mul,zero_mul,share_mul]
  simp only [live_iff,← k]
  split
  · rfl
  · next ne => simp [cost,le_antisymm (not_lt.mp ne) h]

end
end CenterCounts
open CenterCounts

open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {u : Sym2 V → ℕ} {v : Sym2 W → ℕ} {A : Finset (Leaf G)}

theorem complement_zone (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    leavesIn G (e,false)=univ \ leavesIn G (e,true) := by
  ext x
  simp [mem_leavesIn,zone]

theorem center_span (g : IsReducedTree G ℓ) (S : Finset (Leaf G)) :
    CenterCounts.span false (centered G ℓ) univ S=metric G ℓ S := by
  rw [centered,span_cost _ (split_nonneg g)]
  unfold splitReal
  simp_rw [mul_sum]
  rw [sum_comm]
  have one (i : Sym2 V × Bool) :
      (∑ D ∈ (univ : Finset (Leaf G)).powerset,rate S D *
        (if leavesIn G i=D then ℓ i.1 else 0))=rate S (leavesIn G i)*ℓ i.1 := by
    rw [sum_eq_single_of_mem (leavesIn G i) (mem_powerset.mpr (subset_univ _)),if_pos rfl]
    intro D _ ne
    rw [if_neg (Ne.symm ne),mul_zero]
  simp_rw [one]
  have t : (∑ e ∈ edges G univ, if e ∈ edges G S then ℓ e else 0)=metric G ℓ S := by
    rw [sum_ite_mem,inter_eq_right.mpr (sub_edges G (subset_univ S)),metric_eq]
  rw [← t,both,sum_product]
  refine sum_congr rfl fun e he => ?_
  rw [Fintype.sum_bool]
  change rate S (leavesIn G (e,true))*ℓ e+rate S (leavesIn G (e,false))*ℓ e=_
  rw [← add_mul]
  simp only [crosses G g.1 (actual _ he),complement_zone,both_rates,ite_mul,one_mul,zero_mul]

end
end ELModel

#print axioms CenterCounts.share_mul
#print axioms CenterCounts.share_add
#print axioms CenterCounts.vs_other
#print axioms CenterCounts.both_rates
#print axioms CenterCounts.span_cost

#print axioms ELModel.complement_zone
#print axioms ELModel.center_span

