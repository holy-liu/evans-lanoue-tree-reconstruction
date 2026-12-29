import ArmProducts

/-! A finite flag is a weakly increasing sequence of leaf sets. The
operator accumulates multiplicative tests on successive subsets. K
records the sum over the already processed part of a flag. -/

open Finset Splits CenterCounts
namespace JointFlags
noncomputable section

variable {α β : Type} 
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

abbrev Test (R : Type) := ℕ → ℝ → R
abbrev State (α R : Type) := Finset α → R

def step (V : Weights α) (f : Test R) (K : State α R) : State α R :=
  fun T => ∑ S ∈ T.powerset, K S * f S.card (V S)

def run (V : Weights α) (K : State α R) (fs : List (Test R)) : State α R :=
  fs.foldl (fun L f => step V f L) K

def flags (V : Weights α) (A : Finset α) (fs : List (Test R)) : R :=
  run V (fun _ => 1) fs A

theorem run_nil (V : Weights α) (K : State α R) : run V K []=K := rfl

theorem run_cons (V : Weights α) (K : State α R) (f : Test R) (fs : List (Test R)) :
    run V K (f::fs)=run V (step V f K) fs := rfl

theorem run_append (V : Weights α) (K : State α R) (fs gs : List (Test R)) :
    run V K (fs++gs)=run V (run V K fs) gs := by simp only [run,List.foldl_append]

theorem run_mono {V W : Weights α} {K L : State α R} (fs : List (Test R))
    (e : ∀ S ⊆ A,V S=W S) (h : ∀ S ⊆ A,K S=L S) : run V K fs A=run W L fs A := by
  induction fs generalizing K L with
  | nil => exact h _ (Finset.Subset.refl _)
  | cons f fs ih =>
    rw [run_cons,run_cons]
    apply ih
    intro T t
    refine sum_congr rfl fun S s => ?_
    rw [e S ((mem_powerset.mp s).trans t),h S ((mem_powerset.mp s).trans t)]

theorem run_sub (V : Weights α) (K L : State α R) (fs : List (Test R)) :
    run V K fs-run V L fs=run V (K-L) fs := by
  induction fs generalizing K L with
  | nil => rfl
  | cons f fs ih =>
    rw [run_cons,run_cons,ih,run_cons]
    have x : step V f K-step V f L=step V f (K-L) := by
      funext S
      simp only [step,Pi.sub_apply,← sum_sub_distrib,sub_mul]
    rw [x]

theorem run_sum {ι : Type} (I : Finset ι) (V : Weights α) (K : ι → State α R)
    (fs : List (Test R)) : run V (∑ i ∈ I,K i) fs=∑ i ∈ I,run V (K i) fs := by
  induction fs generalizing K with
  | nil => rfl
  | cons f fs ih =>
    have x : step V f (∑ i ∈ I,K i)=∑ i ∈ I,step V f (K i) := by
      funext S
      simp only [step,Finset.sum_apply,sum_mul]
      rw [sum_comm]
    simp only [run_cons,x,ih]

theorem run_map {V : Weights α} {W : Weights β}
    (e : α ↪ β) (h : ∀ D,V D=W (D.map e))
    {K : State α R} {L : State β R} (p : ∀ D,K D=L (D.map e))
    (fs : List (Test R)) (A : Finset α) :
    run V K fs A=run W L fs (A.map e) := by
  induction fs generalizing K L with
  | nil => exact p A
  | cons f fs ih =>
    rw [run_cons,run_cons]
    apply ih
    intro D
    refine sum_bij (fun S _ => S.map e) ?_ (fun _ _ _ _ eq => map_injective e eq) ?_ ?_
    · intro S s
      exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp s))
    · intro S s
      obtain ⟨T,t,rfl⟩ := subset_map_iff.mp (mem_powerset.mp s)
      exact ⟨T,mem_powerset.mpr t,rfl⟩
    · intro S _
      rw [card_map,h,p]

def GoodTests (fs : List (Test R)) := ∀ f ∈ fs, Character f

variable [DecidableEq α]

theorem run_mul (p : Apart A B (live w)) (z : live w ∅=0)
    {K L M : State α R} (prod : ∀ S ⊆ A, ∀ T ⊆ B, K (S∪T)=L S*M T)
    {fs : List (Test R)} (h : GoodTests fs) :
    run (span true w (A∪B)) K fs (A∪B)=
      run (span true w A) L fs A*run (span true w B) M fs B := by
  induction fs generalizing K L M with
  | nil => exact prod _ (Finset.Subset.refl _) _ (Finset.Subset.refl _)
  | cons f fs ih =>
    rw [run_cons,run_cons,run_cons]
    refine ih ?_ (fun a ha => h a (List.mem_cons_of_mem _ ha))
    intro S sa T tb
    rw [step,step,step,sum_pairs (p.1.mono sa tb),sum_mul]
    refine sum_congr rfl fun C c => ?_
    rw [mul_sum]
    refine sum_congr rfl fun D d => ?_
    have ca := (mem_powerset.mp c).trans sa
    have db := (mem_powerset.mp d).trans tb
    rw [prod C ca D db,real_add p z ca db,card_union_of_disjoint (p.1.mono ca db),
      (h f (List.mem_cons_self ..)).add]
    exact mul_mul_mul_comm _ _ _ _

end
end JointFlags

#print axioms JointFlags.run_nil
#print axioms JointFlags.run_cons
#print axioms JointFlags.run_append
#print axioms JointFlags.run_mono
#print axioms JointFlags.run_sub
#print axioms JointFlags.run_sum
#print axioms JointFlags.run_map
#print axioms JointFlags.run_mul

