import ArmVariable

/-! Coefficients of the derivative-weighted observation and their
uniform degree bounds in the subset variable. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch


theorem Plot.one_cut (p : Plot s W d m) (hc : C ∈ big s d m) :
    Plot (s\C) W d m ∧ big (s\C) d m=(big s d m).erase C := by
  have u : {C} ⊆ big s d m := singleton_subset_iff.mpr hc
  have a := p.on_rest u
  have b := p.remaining u
  rw [show rest s {C}=s\C by simp [rest,gather]] at a b
  rw [sdiff_singleton_eq_erase] at b
  exact ⟨a,b⟩

theorem reorder_erase {R : Type} [AddCommMonoid R] (s t : Finset α) (j : ℕ)
    (g : α → Finset α → R) :
    (∑ i ∈ t, ∑ J ∈ (s.erase i).powersetCard j,g i J)=
    ∑ J ∈ s.powersetCard j, ∑ i ∈ t\J,g i J := by
  have e (i : α) : (s.erase i).powersetCard j=(s.powersetCard j).filter (fun J => i∉J) := by
    ext J
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨sub,k⟩
      exact ⟨⟨sub.trans (erase_subset _ _),k⟩,fun z => notMem_erase _ _ (sub z)⟩
    · rintro ⟨⟨sub,k⟩,n⟩
      exact ⟨fun a ha => mem_erase.mpr ⟨fun z => n (z ▸ ha),sub ha⟩,k⟩
  simp_rw [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter]
  congr 1
  ext
  simp [mem_sdiff]

theorem Plot.response_coeff (p : Plot s W d m) (a j : ℕ) :
    (responsePoly s d m a).coeff j=markedAt s d m a j := by
  rw [responsePoly,finsetSum_coeff]
  trans ∑ C ∈ byStem s d m a,∑ J ∈ ((big s d m).erase C).powersetCard j,
    (d C:P)*((cost d J:P)*F (rest (s\C) J) d)
  · refine sum_congr rfl fun C hC => ?_
    obtain ⟨g,e⟩ := p.one_cut ((byStem_sub _ _ _ _) hC)
    rw [coeff_C_mul,← e,g.sweep_coeff g.to_arms,rootedAt,mul_sum]
  rw [reorder_erase,markedAt]
  refine sum_congr rfl fun J hJ => ?_
  rw [extraCut,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  have l : rest (s\C) J=rest s J\C := by
    ext
    simp only [rest,mem_sdiff]
    tauto
  rw [l,mul_left_comm]

theorem Plot.sweep_size (p : Plot s W d m) (j : ℕ) :
    ((sweep s d (big s d m)).coeff j).natDegree≤s.card-j*m := by
  rw [p.sweep_coeff p.to_arms]
  exact p.bound_removed (Finset.Subset.refl _) _

theorem Plot.response_size (p : Plot s W d m) (a j : ℕ) :
    ((responsePoly s d m a).coeff j).natDegree≤s.card-j*m := by
  rw [responsePoly,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro C hC
  obtain ⟨g,e⟩ := p.one_cut ((byStem_sub _ _ _ _) hC)
  rw [coeff_C_mul,← e]
  exact (short_product _ _).trans ((g.sweep_size j).trans
    (Nat.sub_le_sub_right (card_le_card sdiff_subset) _))

theorem EvenEnds.response_short {l : ℕ} (k : EvenEnds s W d t V r m l) (a j : ℕ) :
    ((responsePoly s d m a-responsePoly t r m a).coeff j).natDegree≤m := by
  rw [coeff_sub]
  by_cases z : m+j*m<s.card
  · rw [k.p.response_coeff,k.q.response_coeff]
    exact k.marked_short a j z
  · have := k.size
    exact (natDegree_sub_le _ _).trans (max_le ((k.p.response_size a j).trans (by omega))
      ((k.q.response_size a j).trans (by omega)))

theorem Comparison.sweep_short (k : Comparison s W d t V r m) (j : ℕ) :
    ((sweep s d (big s d m)-sweep t r (big t r m)).coeff j).natDegree≤m := by
  rw [coeff_sub,k.p.sweep_coeff k.p.to_arms,k.q.sweep_coeff k.q.to_arms]
  exact k.p.short_all k.q.toPlot k.p.pos k.size k.equal j


end
end Splits

#print axioms Splits.Plot.one_cut
#print axioms Splits.reorder_erase
#print axioms Splits.Plot.response_coeff
#print axioms Splits.Plot.sweep_size
#print axioms Splits.Plot.response_size
#print axioms Splits.EvenEnds.response_short
#print axioms Splits.Comparison.sweep_short

