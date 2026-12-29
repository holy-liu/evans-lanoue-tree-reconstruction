import Ordinary

/-! On a branch, or on a union of full branches, the weighted hierarchy
induces the same ordinary spans. A crossing sample spans the root. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


variable {d : Lengths α}

theorem root_sum (s : Finset α) (d : Lengths α) (a : Finset α) :
    root s d a=∑ B ∈ s.powerset, if Disjoint a B then 0 else d B := by
  refine sum_subset (filter_subset _ _) ?_
  intro B hB n
  have z : d B=0 := by
    by_contra h
    exact n (mem_filter.mpr ⟨hB,Nat.pos_of_ne_zero h⟩)
  simp [z]

theorem root_plus (s : Finset α) (d : Lengths α) (a : Finset α) :
    root s d a+gap s d a=total s d := by
  rw [root_sum,gap,total,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  split <;> simp

theorem root_loss (s : Finset α) (d : Lengths α) (h : d ∅=0) (sub : a ⊆ s) :
    root s d (s\a)+total a d=root s d s := by
  have p := root_plus s d (s\a)
  have t := root_plus s d s
  rw [gap_eq,Finset.sdiff_sdiff_eq_self sub] at p
  have z : gap s d s=0 := by simp [gap_eq,total,h]
  rw [z,add_zero] at t
  exact p.trans t.symm

theorem Layout.down (p : Layout s W d) (st : t ⊆ s)
    (rule : ∀ B ⊆ s, 0<d B → B ⊆ t ∨ t ⊆ B ∨ Disjoint t B) : Layout t W d := by
  refine ⟨p.toGrove.down st,?_⟩
  intro A ha
  rw [p.eq _ (ha.trans st)]
  symm
  refine sum_subset (powerset_mono.mpr st) ?_
  intro B hB m
  by_cases z : 0<d B
  · rcases rule B (mem_powerset.mp hB) z with i|i|i
    · exact (m (mem_powerset.mpr i)).elim
    · exact if_pos (.inr (ha.trans i))
    · exact if_pos (.inl (i.mono_left ha))
  · have h : d B=0 := by omega
    simp [h]

theorem Layout.below (p : Layout s W d) (st : t ⊆ s) (wt : 0<d t) : Layout t W d := by
  apply p.down st
  intro B hB x
  exact (p.nest B hB x t st wt).imp_right (Or.imp_right (fun v => v.symm))

theorem Layout.on_arms (p : Layout s W d) {B : Finset (Finset α)}
    (sub : B ⊆ arms s d) : Layout (gather B) W d := by
  apply p.down (gather_sub sub)
  intro A sub' z
  by_cases n : Disjoint A (gather B)
  · exact .inr (.inr n.symm)
  · exact .inl ((p.toGrove.gather_eq sub z sub').mpr n)

theorem Layout.apart (p : Layout s W d) (e : s=a∪b) (k : Apart a b d) :
    Layout a W d ∧ Layout b W d := by
  subst s
  constructor
  · apply p.down subset_union_left
    intro A hA x
    rcases k.2 _ hA x with q|q
    · exact .inl q
    · exact .inr (.inr (k.1.mono_right q))
  · apply p.down subset_union_right
    intro A hA x
    rcases k.2 _ hA x with q|q
    · exact .inr (.inr (k.1.symm.mono_right q))
    · exact .inl q

theorem plain_trim (s : Finset α) (d : Lengths α) (sub : a ⊆ s) :
    plain s (strip s d) a=plain s d a := by
  refine sum_congr rfl fun A hA => ?_
  by_cases k : A=s
  · simp [k,sub]
  simp [strip,k]

theorem Layout.trim (p : Layout s W d) (two : 2 ≤ s.card) : Layout s W (strip s d) :=
  ⟨p.toGrove.branching two,fun _ ha => (p.eq _ ha).trans (plain_trim _ _ ha).symm⟩

theorem Layout.congr (p : Layout s W u) (q : ∀ A ⊆ s,u A=d A) : Layout s W d := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← q _ (empty_subset _),p.empty]
  · exact fun x hx => by rw [← q _ (singleton_subset_iff.mpr hx)];exact p.tips x hx
  · intro A hA
    rw [← q _ hA]
    intro x B hB
    rw [← q _ hB]
    exact p.nest _ hA x _ hB
  · intro A hA
    rw [p.eq _ hA]
    refine sum_congr rfl fun B hb => ?_
    rw [q _ (mem_powerset.mp hb)]

theorem Layout.gap (p : Layout s W d) (sub : a ⊆ s) : W a ≤ root s d a := by
  rw [p.eq _ sub,root_sum]
  refine sum_le_sum fun B _ => ?_
  by_cases c : Disjoint a B <;> simp [c]
  split <;> omega

theorem Layout.through (p : Layout s W d) (sub : a ⊆ s)
    (hit : ∀ B ∈ arms s d, ¬a ⊆ B) : W a=root s d a := by
  rw [p.eq _ sub,root_sum]
  refine sum_congr rfl fun B hB => ?_
  by_cases z : 0<d B
  · obtain ⟨b,hb,bt⟩ := above (mem_powerset.mp hB) z
    have k : ¬a ⊆ B := fun x => hit b hb (x.trans bt)
    simp [k]
  · have k : d B=0 := by omega
    simp [k]

theorem Layout.large (p : Layout s W d) (sub : a ⊆ s)
    (hit : ∀ B ∈ arms s d, B.card<a.card) : W a=root s d a :=
  p.through sub fun _ hB z => (hit _ hB).not_ge (card_le_card z)

theorem Layout.full (p : Layout s W d) (z : d s=0) : W s=root s d s := by
  refine p.through (Finset.Subset.refl _) fun b hb sb => ?_
  have e := arm_pos hb
  rw [Finset.Subset.antisymm (arm_sub hb) sb,z] at e
  omega

theorem Layout.cross (p : Layout s W d) (eq : s=a∪b) (k : Apart a b d)
    {x y : Finset α} (ax : x ⊆ a) (by' : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty) :
    W (x∪y)=root a d x+root b d y := by
  subst s
  rw [← k.add p.empty ax by']
  apply p.through (union_subset_union ax by')
  intro B hB sub
  obtain ⟨i,hi⟩ := nx
  obtain ⟨j,hj⟩ := ny
  rcases k.2 _ (arm_sub hB) (arm_pos hB) with z|z
  · exact disjoint_left.mp k.1 (z (sub (mem_union_right _ hj))) (by' hj)
  · exact disjoint_left.mp k.1 (ax hi) (z (sub (mem_union_left _ hi)))

end
end Splits

#print axioms Splits.root_sum
#print axioms Splits.root_plus
#print axioms Splits.root_loss
#print axioms Splits.Layout.down
#print axioms Splits.Layout.below
#print axioms Splits.Layout.on_arms
#print axioms Splits.Layout.apart
#print axioms Splits.plain_trim
#print axioms Splits.Layout.trim
#print axioms Splits.Layout.congr
#print axioms Splits.Layout.gap
#print axioms Splits.Layout.through
#print axioms Splits.Layout.large
#print axioms Splits.Layout.full
#print axioms Splits.Layout.cross

