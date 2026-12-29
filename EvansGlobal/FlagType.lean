import FlagChange

/-! Lift each rooted transform and each change term to a leaf-unlabelled
table. Group the products by their multiplicities. -/

open Finset Splits CenterCounts
namespace JointFlags
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

open scoped Classical

def onType (c : ArmType) (fs : List (Test R)) : R :=
  if q : c.Nonempty then rooted (Classical.choose q).2 univ fs else 0

def changeType (c : ArmType) (ps : List (Test R)) (f : Test R) (fs : List (Test R)) : R :=
  if q : c.Nonempty then singleChange (Classical.choose q).2 univ ps f fs else 0

theorem on_code (w : Weights α) (A : Finset α) (fs : List (Test R)) :
    onType (code w A) fs=rooted w A fs := by
  have p := code_nonempty w A
  obtain ⟨e,h,x⟩ := Classical.choose_spec p
  rw [onType,dif_pos p]
  have k := run_map (K:=fun _ => (1:R)) (L:=fun _ => 1) e (span_map e x true univ)
    (fun _ => rfl) fs univ
  rw [h] at k
  exact k

theorem change_code (w : Weights α) (A : Finset α) (ps : List (Test R)) (f : Test R)
    (fs : List (Test R)) : changeType (code w A) ps f fs=singleChange w A ps f fs := by
  have p := code_nonempty w A
  obtain ⟨e,h,x⟩ := Classical.choose_spec p
  rw [changeType,dif_pos p]
  have sun (b : Bool) (T) : span b (Classical.choose p).2 univ T=span b w A (T.map e) := by
    rw [span_map e x,h]
  refine (run_map (K:=loss (Classical.choose p).2 univ ps f) (L:=loss w A ps f)
    e (sun true) ?_ fs univ).trans ?_
  · intro D
    rw [loss_at,loss_at]
    refine sum_bij (fun S _ => S.map e) ?_ (fun _ _ _ _ eq => map_injective e eq) ?_ ?_
    · intro S s
      exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp s))
    · intro S s
      obtain ⟨T,t,rfl⟩ := subset_map_iff.mp (mem_powerset.mp s)
      exact ⟨T,mem_powerset.mpr t,rfl⟩
    · intro S _
      have a : past (Classical.choose p).2 univ ps S=past w A ps (S.map e) :=
        run_map (K:=fun _ => (1:R)) (L:=fun _ => 1) e (sun false) (fun _ => rfl) ps S
      rw [a,diff,diff,card_map,sun,sun]
  · rw [h]
    rfl

def mult (N : ArmType → ℕ) (L : Finset ArmType) (fs : List (Test R)) : R :=
  ∏ c ∈ L,onType c fs ^ N c

def other (N : ArmType → ℕ) (c d : ArmType) := N d - if d=c then 1 else 0

def marked (N : ArmType → ℕ) (L : Finset ArmType)
    (ps : List (Test R)) (f : Test R) (fs : List (Test R)) : R :=
  ∑ c ∈ L,N c • (changeType c ps f fs*mult (other N c) L fs)

def errorSum (N : ArmType → ℕ) (L : Finset ArmType)
    (ps : List (Test R)) : List (Test R) → R
  | [] => 0
  | f::fs => marked N L ps f fs+errorSum N L (ps++[f]) fs

def predicted (N : ArmType → ℕ) (L : Finset ArmType) (fs : List (Test R)) :=
  mult N L fs-errorSum N L [] fs

variable [Fintype α]

def counts (w : Weights α) (c : ArmType) := (armsOf w c).card

theorem single_product {L : Finset ArmType} (h : catalogue w ⊆ L)
    (fs : List (Test R)) (D : Finset (Finset α)) (sub : D ⊆ arms univ (live w))
    (N : ArmType → ℕ) (q : ∀ c,(D.filter (fun B => code w B=c)).card=N c) :
    (∏ B ∈ D,rooted w B fs)=mult N L fs := by
  have ok : ∀ B ∈ D,code w B ∈ L := fun B b => h (mem_image_of_mem _ (sub b))
  rw [mult,← prod_fiberwise_of_maps_to ok]
  refine prod_congr rfl fun c _ => ?_
  rw [← q,← prod_const]
  exact prod_congr rfl fun B b => by rw [← (mem_filter.mp b).2,on_code]

theorem base_mult (g : Grove univ (live w)) {L : Finset ArmType} (h : catalogue w ⊆ L)
    {fs : List (Test R)} (hf : GoodTests fs) :
    rooted w univ fs=mult (counts w) L fs := by
  rw [rooted_full g hf]
  exact single_product h fs _ (Finset.Subset.refl _) _ (fun c => by rw [counts,arms_eq])

theorem other_product {L : Finset ArmType} (h : catalogue w ⊆ L)
    (fs : List (Test R)) (b : B ∈ arms univ (live w)) :
    (∏ D ∈ (arms univ (live w)).erase B,rooted w D fs)=mult (other (counts w) (code w B)) L fs := by
  refine single_product h fs _ (erase_subset _ _) _ fun c => ?_
  rw [other,counts,arms_eq,filter_erase]
  by_cases e : c=code w B
  · rw [if_pos e,card_erase_of_mem (mem_filter.mpr ⟨b,e.symm⟩)]
  · rw [if_neg e,erase_eq_of_notMem (by simp [Ne.symm e]),Nat.sub_zero]

theorem by_type (g : Grove univ (live w)) {L : Finset ArmType} (h : catalogue w ⊆ L)
    (ps : List (Test R)) (f : Test R) {fs : List (Test R)} (hf : GoodTests fs) :
    singleChange w univ ps f fs=marked (counts w) L ps f fs := by
  have ok : ∀ B ∈ arms univ (live w),code w B ∈ L := fun B b => h (mem_image_of_mem _ b)
  rw [change_sum g ps f hf,← sum_fiberwise_of_maps_to ok,marked]
  refine sum_congr rfl fun c _ => ?_
  rw [counts,arms_eq,← sum_const]
  refine sum_congr rfl fun B b => ?_
  obtain ⟨u,e⟩ := mem_filter.mp b
  rw [← e,change_code,other_product h fs u]

end
end JointFlags

#print axioms JointFlags.on_code
#print axioms JointFlags.change_code
#print axioms JointFlags.single_product
#print axioms JointFlags.base_mult
#print axioms JointFlags.other_product
#print axioms JointFlags.by_type

