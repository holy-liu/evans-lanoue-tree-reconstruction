import FlagType
import CenterSpan

/-! Exact forward formula for every joint observation at a leaf centroid.
The same list of branch counts enters the global product at every time.
The identity includes all selections with repeated or empty initial sets. -/

open Finset Splits CenterCounts
namespace JointFlags
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

variable [Fintype α]
theorem telescope (g : Grove univ (live w)) {L : Finset ArmType} (h : catalogue w ⊆ L)
    (ps : List (Test R)) {fs : List (Test R)} (hf : GoodTests fs) :
    run (span true w univ) (past w univ ps) fs univ -
      run (span false w univ) (past w univ ps) fs univ =
    errorSum (counts w) L ps fs := by
  induction fs generalizing ps with
  | nil => rw [run_nil,run_nil,sub_self,errorSum]
  | cons f fs ih =>
    have t : GoodTests fs := fun a ha => hf a (List.mem_cons_of_mem _ ha)
    have j : past w univ (ps++[f])=step (span false w univ) f (past w univ ps) := by
      rw [past,run_append]
      rfl
    rw [errorSum,← ih (ps++[f]) t,← by_type g h ps f t,singleChange,loss,← run_sub,j,
      run_cons,run_cons,Pi.sub_apply,sub_add_sub_cancel]

theorem forward (g : Grove univ (live w)) {L : Finset ArmType} (h : catalogue w ⊆ L)
    {fs : List (Test R)} (hf : GoodTests fs) :
    flags (span false w univ) univ fs=predicted (counts w) L fs := by
  rw [predicted,← base_mult g h hf,← telescope g h [] hf]
  change _=rooted w univ fs-(rooted w univ fs-flags (span false w univ) univ fs)
  rw [sub_sub_cancel]

end
end JointFlags

open JointFlags CenterCounts

open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {u : Sym2 V → ℕ} {v : Sym2 W → ℕ} {A : Finset (Leaf G)}

variable {R : Type} [CommRing R]

def armSet (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :=
  catalogue (centered G ℓ)

theorem mem_armSet (c : ArmType) : c ∈ armSet G ℓ ↔ 0<armCount G ℓ c :=
  mem_cat (centered G ℓ) c

theorem real_product (g : IsReducedTree G ℓ) {L : Finset ArmType} (h : armSet G ℓ ⊆ L)
    {f : Test R} (hf : Character f) :
    (∏ c ∈ L,typeTable true f c ^ armCount G ℓ c) =
      (∑ S ∈ (univ : Finset (Leaf G)).powerset,f S.card (metric G ℓ S))+
      ∑ c ∈ L,armCount G ℓ c • target f c := by
  have k := product_constraint (center_grove g) hf h
  rw [table] at k
  simp_rw [center_span g] at k
  exact k

theorem real_flags (g : IsReducedTree G ℓ) {L : Finset ArmType} (h : armSet G ℓ ⊆ L)
    {fs : List (Test R)} (hf : GoodTests fs) :
    flags (metric G ℓ) univ fs=predicted (armCount G ℓ) L fs := by
  have k := forward (center_grove g) h hf
  rw [funext (center_span g)] at k
  exact k

end
end ELModel

#print axioms JointFlags.telescope
#print axioms JointFlags.forward

#print axioms ELModel.mem_armSet
#print axioms ELModel.real_product
#print axioms ELModel.real_flags

