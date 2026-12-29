import Splits
import Mathlib.Tactic.Abel

/-! Weighted restrictions and suppression, with the same span function.
All coefficients are ordinary positive integers on the active directions. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


omit [DecidableEq α] in
theorem sum_cuts (t : Finset α) (u : Lengths α) (F : Finset α → ℝ) :
    (∑ A ∈ cuts t u,(u A:ℝ)*F A) = ∑ A ∈ t.powerset,(u A:ℝ)*F A := by
  refine sum_subset (filter_subset _ _) ?_
  intro A hA ha
  have k : u A=0 := by
    by_contra z; exact ha (mem_filter.mpr ⟨hA,Nat.pos_of_ne_zero z⟩)
  simp [k]

theorem grouped (I : Finset ι) (C : ι → Finset α) (w : ι → ℕ) (t : Finset α)
    (F : Finset α → ℝ) :
    (∑ A ∈ cuts t (sumAt I C w t),(sumAt I C w t A:ℝ)*F A) =
      ∑ i ∈ I, if Proper t (C i ∩ t) then (w i:ℝ)*F (C i ∩ t) else 0 := by
  rw [sum_cuts]
  have eq (A : Finset α) :
      (sumAt I C w t A:ℝ)*F A =
        ∑ i ∈ I, if C i ∩ t=A then
          (if Proper t A then (w i:ℝ)*F A else 0) else 0 := by
    by_cases h : Proper t A
    · simp only [sumAt,if_pos h,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul,ite_mul,zero_mul]
    · simp [sumAt,h]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_eq,if_pos (mem_powerset.mpr inter_subset_right)]

theorem one_missing {A : Finset α} (w : ℝ) (at' : a ⊆ t) (an : a.Nonempty) :
    (if Disjoint a A then w else 0) - (if Disjoint t A then w else 0) =
    if Proper t (A ∩ t) then w*(if Disjoint a (A ∩ t) then 1 else 0) else 0 := by
  have s : Disjoint a (A ∩ t) ↔ Disjoint a A :=
    ⟨fun h => disjoint_left.mpr fun _ hx ha => disjoint_left.mp h hx (mem_inter.mpr ⟨ha,at' hx⟩),
     fun h => h.mono_right inter_subset_left⟩
  simp only [s]
  by_cases p : Disjoint t A
  · have e : ¬Proper t (A ∩ t) := by
      rintro ⟨⟨x,hx⟩,_⟩
      exact disjoint_left.mp p (mem_inter.mp hx).2 (mem_inter.mp hx).1
    simp [p,p.mono_left at',e]
  by_cases q : Disjoint a A
  · have e : Proper t (A ∩ t) := by
      obtain ⟨x,hx,hA⟩ := not_disjoint_iff.mp p
      obtain ⟨y,hy⟩ := an
      exact ⟨⟨x,mem_inter.mpr ⟨hA,hx⟩⟩,inter_subset_right,
        fun z => disjoint_left.mp q hy (mem_inter.mp (z (at' hy))).1⟩
    simp [p,q,e]
  simp [p,q]

theorem System.restrict_fit (d : System s W I C w) (st : t ⊆ s) :
    Fits t (val W) (val W t) (cuts t (sumAt I C w t)) id (val (sumAt I C w t)) := by
  intro a at' an
  have h := grouped I C w t (fun A => if Disjoint a A then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  simp only [id_eq,val]
  rw [h]
  change val W t - val W a = _
  rw [show val W t - val W a = (val W s-val W a)-(val W s-val W t) by abel,
      d.fit a (at'.trans st) an,d.fit t st (an.mono at'),← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simpa only [mul_ite,mul_one,mul_zero] using one_missing (A:=C i) (w i:ℝ) at' an

theorem System.restrict_good (d : System s W I C w) (st : t ⊆ s) :
    Good t W (sumAt I C w t) := by
  let v := sumAt I C w t
  have pr (A) (h : A ∈ cuts t v) := ((d.active t A).mp (mem_filter.mp h).2).1
  refine ⟨⟨fun A h => pr A h,fun _ h => (mem_filter.mp h).2,
    ⟨fun A => t\A,?_⟩,d.laminar st,?_,fun a ha => d.small a (ha.trans st),
    d.restrict_fit st⟩,fun A h => ((d.active t A).mp h).1.sub⟩
  · intro A hA
    have p := pr A hA
    have q := d.symm st p
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by rw [q];exact (mem_filter.mp hA).2⟩,
      Finset.sdiff_sdiff_eq_self p.sub,rfl,q⟩
  · intro n x hx
    obtain ⟨i,hi,e⟩ := d.tips (n.trans (card_le_card st)) x (st hx)
    have p : Proper t {x} := ⟨singleton_nonempty _,⟨singleton_subset_iff.mpr hx,
        fun q => by have z := card_le_card q; rw [card_singleton] at z; omega⟩⟩
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr p.sub,
      (d.active t _).mpr ⟨p,i,hi,by rw [e,inter_eq_left.mpr p.sub]⟩⟩,rfl⟩

theorem Good.on_subset (d : Good s W u) (st : t ⊆ s) :
    Good t W (restrict s u t) := d.toSystem.restrict_good st


end
end Splits

#print axioms Splits.sum_cuts
#print axioms Splits.grouped
#print axioms Splits.one_missing
#print axioms Splits.System.restrict_fit
#print axioms Splits.System.restrict_good
#print axioms Splits.Good.on_subset

