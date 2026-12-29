import FirstCut
import Mathlib.Data.Finset.Max

/-! A nonlinear alternating selector for compatible edge splits. For fixed
surviving leaves t, mark a leaf v in the complement. An auxiliary leaf a
lies in no proper eligible side through v. Toggling a changes the gain at v
only if there are no other leaves present outside t. -/

open Finset FirstCut
namespace GainChain
noncomputable section
variable {α ι : Type} [DecidableEq α]

def Compatible (s : Finset α) (I : Finset ι) (C : ι → Finset α) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j) ∨ s ⊆ C i ∪ C j

def gain (W : Finset α → ℝ) (t : Finset α) (v : α) (A : Finset α) : ℝ :=
  W (insert v (t ∪ A)) - W (t ∪ A)

theorem spare {s t : Finset α} {I : Finset ι} {C : ι → Finset α}
    (lam : Compatible s I C) (st : t ⊆ s) (tn : t.Nonempty)
    (big : 2 ≤ (s \ t).card) {v : α} (hv : v ∈ s \ t) :
    ∃ a ∈ (s \ t).erase v, ∀ i ∈ I,
     v ∈ C i → Disjoint t (C i) → a ∈ C i → s \ t ⊆ C i := by
  let J := I.filter (fun i => v ∈ C i ∧ Disjoint t (C i) ∧ ¬s \ t ⊆ C i)
  by_cases h : J.Nonempty
  · obtain ⟨j,hj,maxi⟩ := J.exists_max_image (fun i => (C i).card) h
    obtain ⟨jI,vj,dj,nj⟩ := mem_filter.mp hj
    obtain ⟨a,ha,aj⟩ := not_subset.mp nj
    have av : a≠v := by rintro rfl; exact aj vj
    refine ⟨a,mem_erase.mpr ⟨av,ha⟩,?_⟩
    intro i hi vi di ai
    by_contra n
    have c : (C i).card ≤ (C j).card := maxi i (mem_filter.mpr ⟨hi,vi,di,n⟩)
    rcases lam i hi j jI with p|p|p|p
    · exact aj (p ai)
    · exact aj ((eq_of_subset_of_card_le p c).symm ▸ ai)
    · exact disjoint_left.mp p vi vj
    · obtain ⟨w,wt⟩ := tn
      rcases mem_union.mp (p (st wt)) with m|m
      · exact disjoint_left.mp di wt m
      · exact disjoint_left.mp dj wt m
  · have n : ((s \ t).erase v).Nonempty := by
      rw [← card_pos,card_erase_of_mem hv]
      omega
    obtain ⟨a,ha⟩ := n
    refine ⟨a,ha,?_⟩
    intro i hi vi di _
    by_contra p
    exact h ⟨i,mem_filter.mpr ⟨hi,vi,di,p⟩⟩

theorem gain_sum {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {v : α} (vs : v∈s) {A : Finset α} (asub : A ⊆ s) :
    gain W t v A =
      ∑ i ∈ I, if v ∈ C i ∧ Disjoint t (C i) ∧ Disjoint A (C i) then w i else 0 := by
  have g := union_subset st asub
  have gn : (t ∪ A).Nonempty := tn.mono subset_union_left
  have p := fit _ g gn
  have q := fit _ (insert_subset vs g) (gn.mono (subset_insert _ _))
  unfold gain
  rw [show W (insert v (t ∪ A)) - W (t ∪ A) =
      (W s - W (t ∪ A)) - (W s - W (insert v (t ∪ A))) by ring,
    p,q,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases v1 : v ∈ C i <;> by_cases d : Disjoint t (C i) <;>
    by_cases m : Disjoint A (C i) <;> simp [disjoint_insert_left,disjoint_union_left,v1,d,m]

theorem gain_step {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {v a : α} (hv : v∈s \ t) (ha : a∈s \ t)
    (free : ∀ i ∈ I, v ∈ C i → Disjoint t (C i) → a ∈ C i → s \ t ⊆ C i)
    {A : Finset α} (asub : A ⊆ s \ t) :
    gain W t v A - gain W t v (insert a A) =
       if A=∅ then boundary s t I C w else 0 := by
  have vs := (mem_sdiff.mp hv).1
  have sub := asub.trans sdiff_subset
  rw [gain_sum fit st tn vs sub,gain_sum fit st tn vs (insert_subset (mem_sdiff.mp ha).1 sub),
    ← sum_sub_distrib]
  have rep : (if A=∅ then boundary s t I C w else 0) =
      ∑ i ∈ I, if A=∅ ∧ C i ∩ s=s \ t then w i else 0 := by
    by_cases emp : A=∅ <;> simp [boundary,emp]
  rw [rep]
  refine sum_congr rfl fun i hi => ?_
  have whole : C i ∩ s=s \ t ↔ v∈C i ∧ Disjoint t (C i) ∧ a ∈ C i := by
    constructor
    · intro h
      have h1 := hv
      have h2 := ha
      rw [← h] at h1 h2
      refine ⟨(mem_inter.mp h1).1,disjoint_left.mpr ?_,(mem_inter.mp h2).1⟩
      intro x xt xc
      have hm : x ∈ C i ∩ s := mem_inter.mpr ⟨xc,st xt⟩
      rw [h] at hm
      exact (mem_sdiff.mp hm).2 xt
    · rintro ⟨m,d,n⟩
      apply Subset.antisymm
      · intro x hx
        have h := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨h.2,fun xt => disjoint_left.mp d xt h.1⟩
      · intro x hx
        exact mem_inter.mpr ⟨free i hi m d n hx,(mem_sdiff.mp hx).1⟩
  simp only [whole,disjoint_insert_left]
  by_cases p : v ∈ C i ∧ Disjoint t (C i) ∧ a ∈ C i
  · have z : Disjoint A (C i) ↔ A=∅ := by
      constructor
      · intro d
        apply eq_empty_of_forall_notMem
        intro x hx
        exact disjoint_left.mp d hx (free i hi p.1 p.2.1 p.2.2 (asub hx))
      · rintro rfl; exact disjoint_empty_left _
    simp [z,p.1,p.2.1,p.2.2]
  · by_cases m : v ∈ C i
    · by_cases d : Disjoint t (C i)
      · have na : a ∉ C i := fun n => p ⟨m,d,n⟩
        simp [na]
      · simp [d]
    · simp [m]

theorem toggle_sum (r : Finset α) (a : α) (an : a ∉ r) (f : Finset α → ℝ)
    (pair : ∀ A ⊆ r, A≠∅ → f (insert a A)=f A) :
    (∑ A ∈ (insert a r).powerset, (-1:ℝ)^A.card * f A) =
        f ∅ - f {a} := by
  have apart : Disjoint r.powerset (r.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact an ((mem_powerset.mp hu) (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (r.powerset : Set (Finset α)) := by
    intro t ht u hu h
    have hta : a ∉ t := fun he => an ((mem_powerset.mp ht) he)
    have hua : a ∉ u := fun he => an ((mem_powerset.mp hu) he)
    simpa [hta,hua] using congrArg (fun q : Finset α => q.erase a) h
  rw [powerset_insert,sum_union apart,sum_image inj,← sum_add_distrib,
      sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp; ring
  · intro t ht ne
    have sub := mem_powerset.mp ht
    have hta : a ∉ t := fun he => an (sub he)
    rw [pair t sub ne,card_insert_of_notMem hta,pow_succ]
    ring

theorem contrast {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (st : t ⊆ s) (tn : t.Nonempty)
    (big : 2 ≤ (s \ t).card) {v : α} (hv : v ∈ s \ t) (f : ℝ → ℝ) :
    (∑ A ∈ ((s \ t).erase v).powerset,
        (-1:ℝ)^A.card * f (gain W t v A)) =
       f (W (insert v t)-W t) - f (W (insert v t)-W t-boundary s t I C w) := by
  obtain ⟨a,ha,h⟩ := spare lam st tn big hv
  let r := ((s \ t).erase v).erase a
  have e : (s \ t).erase v = insert a r := (insert_erase ha).symm
  have a1 := (mem_erase.mp ha).2
  have h0 := gain_step fit st tn hv a1 h (empty_subset _)
  have hh : gain W t v {a} = gain W t v ∅ - boundary s t I C w := by
    rw [if_pos rfl] at h0
    simp [← h0]
  have p : ∀ A ⊆ r, A ≠ ∅ → f (gain W t v (insert a A)) = f (gain W t v A) := by
    intro A sub ne
    have u := gain_step fit st tn hv a1 h (sub.trans
       ((erase_subset _ _).trans (erase_subset _ _)))
    rw [if_neg ne] at u
    exact congrArg f (sub_eq_zero.mp u).symm
  rw [e,toggle_sum r a (notMem_erase _ _) (fun A => f (gain W t v A)) p]
  rw [hh]
  simp [gain]

end
end GainChain
#print axioms GainChain.spare
#print axioms GainChain.gain_sum
#print axioms GainChain.gain_step
#print axioms GainChain.toggle_sum
#print axioms GainChain.contrast

