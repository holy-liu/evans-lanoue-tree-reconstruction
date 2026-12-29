import FlagFold

/-! The change at one observation. The selection at this time contributes
a difference only inside one arm. Earlier selections stay in that arm.
Later tests are rooted and factor across all arms. -/

open Finset Splits CenterCounts
namespace JointFlags
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

def rooted (w : Weights α) (A : Finset α) (fs : List (Test R)) :=
  flags (span true w A) A fs

def past (w : Weights α) (A : Finset α) (ps : List (Test R)) : State α R :=
  run (span false w A) (fun _ => 1) ps

def loss (w : Weights α) (A : Finset α) (ps : List (Test R)) (f : Test R) : State α R :=
  step (span true w A) f (past w A ps) - step (span false w A) f (past w A ps)

def singleChange (w : Weights α) (A : Finset α) (ps : List (Test R)) (f : Test R)
    (fs : List (Test R)) :=
  run (span true w A) (loss w A ps f) fs A

theorem loss_at (w : Weights α) (A : Finset α) (ps : List (Test R)) (f : Test R)
    (T : Finset α) :
    loss w A ps f T=∑ S ∈ T.powerset,past w A ps S*diff w A f S := by
  simp only [loss,Pi.sub_apply,step,← sum_sub_distrib,diff,mul_sub]

theorem split_loss (g : Grove A (live w)) (ps : List (Test R)) (f : Test R) :
    loss w A ps f=∑ B ∈ arms A (live w),fun T => loss w B ps f (T∩B) := by
  funext T
  rw [Finset.sum_apply,loss_at]
  have lift (B : Finset α) (b : B ∈ arms A (live w)) :
      loss w B ps f (T∩B) =
       ∑ S ∈ T.powerset,past w A ps S*(if S ⊆ B then diff w A f S else 0) := by
    have p : T.powerset.filter (· ⊆ B)=(T∩B).powerset := by
      ext S
      simp [Finset.subset_inter_iff]
    simp_rw [mul_ite,mul_zero]
    rw [loss_at,← sum_filter,p]
    refine sum_congr rfl fun S s => ?_
    have sb := (mem_powerset.mp s).trans inter_subset_right
    have k : past w B ps S=past w A ps S :=
      run_mono ps (fun _ d => local_span g b (d.trans sb) false) (fun _ _ => rfl)
    rw [k,diff,diff,local_span g b sb,local_span g b sb]
  rw [sum_congr rfl lift,sum_comm]
  exact sum_congr rfl fun S _ => by rw [← mul_sum,diff_sum g]

theorem rooted_product (g : Grove A (live w)) {fs : List (Test R)} (hf : GoodTests fs)
    {L : Finset (Finset α)} (sub : L ⊆ arms A (live w)) :
    rooted w (gather L) fs=∏ B ∈ L,rooted w B fs := by
  induction L using Finset.induction_on with
  | empty =>
    have emp (K : State α R) (u : List (Test R)) (h : GoodTests u) :
        run (span true w ∅) K u ∅=K ∅ := by
      induction u generalizing K with
      | nil => rfl
      | cons f u i =>
        rw [run_cons,i _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
        simp [step,(h f (List.mem_cons_self ..)).unit]
    simpa [gather,rooted,flags] using emp (fun _ => 1) fs hf
  | @insert B L n ih =>
    have e : gather (insert B L) = B ∪ gather L := biUnion_insert
    rw [e,prod_insert n,← ih (Finset.Subset.trans (subset_insert B L) sub)]
    exact run_mul (g.peel sub n) g.empty (fun _ _ _ _ => (one_mul _).symm) hf

theorem rooted_full (g : Grove A (live w)) {fs : List (Test R)} (hf : GoodTests fs) :
    rooted w A fs=∏ B ∈ arms A (live w),rooted w B fs := by
  have h := rooted_product g hf (Finset.Subset.refl _)
  rwa [g.union_arms] at h

theorem focused (g : Grove A (live w)) (b : B ∈ arms A (live w))
    (K : State α R) {fs : List (Test R)} (hf : GoodTests fs) :
    run (span true w A) (fun T => K (T∩B)) fs A =
      run (span true w B) K fs B * ∏ D ∈ (arms A (live w)).erase B,rooted w D fs := by
  let L := (arms A (live w)).erase B
  have i : insert B L=arms A (live w) := insert_erase b
  have p := g.peel (show insert B L ⊆ _ from le_of_eq i) (notMem_erase _ _)
  have j : B ∪ gather L=A := by
    have z : gather (insert B L)=B ∪ gather L := biUnion_insert
    rw [← z,i,g.union_arms]
  have u : ∀ S ⊆ B,∀ T ⊆ gather L, K ((S∪T)∩B)=K S * 1 := by
    intro S s T t
    rw [union_inter_distrib_right,inter_eq_left.mpr s,
      disjoint_iff_inter_eq_empty.mp (p.1.symm.mono_left t),union_empty,mul_one]
  have e := run_mul (K:=fun T => K (T∩B)) (L:=K) (M:=fun _ => 1) p g.empty u hf
  rw [j] at e
  rw [← rooted_product g hf (erase_subset _ _)]
  exact e

theorem change_sum (g : Grove A (live w)) (ps : List (Test R)) (f : Test R)
    {fs : List (Test R)} (hf : GoodTests fs) :
    singleChange w A ps f fs =
      ∑ B ∈ arms A (live w), singleChange w B ps f fs *
        ∏ D ∈ (arms A (live w)).erase B,rooted w D fs := by
  rw [singleChange,split_loss g,run_sum,Finset.sum_apply]
  exact sum_congr rfl fun B b => focused g b _ hf

end
end JointFlags

#print axioms JointFlags.loss_at
#print axioms JointFlags.split_loss
#print axioms JointFlags.rooted_product
#print axioms JointFlags.rooted_full
#print axioms JointFlags.focused
#print axioms JointFlags.change_sum

