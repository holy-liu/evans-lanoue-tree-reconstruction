import ArmCounts
import FeasibleKernel

/-! Product observations for a finite list of feasible assemblies.
Different presentations of the same tree may occur on the list.
The degree bound is the number of distinct laws minus one. -/
namespace JointKernel
open Finset
noncomputable section
open scoped Classical

variable {I J K : Type} [Field K]

def scores (s : Finset I) (p : I → J → K) := s.image p

def total (s : Finset I) (a : I → K) (p : I → J → K) (q : J → K) :=
  ∑ i ∈ s with p i = q, a i

def Vanishes (s : Finset I) (a : I → K) (p : I → J → K) : Prop :=
  ∀ r : List J, r.length < (scores s p).card →
    ∑ i ∈ s, a i * (r.map (p i)).prod = 0

theorem grouped (s : Finset I) (a : I → K) (p : I → J → K) (F : (J → K) → K) :
    ∑ q ∈ scores s p, total s a p q * F q = ∑ i ∈ s, a i * F (p i) := by
  have h : ∀ i ∈ s, p i ∈ scores s p := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to h (fun i => a i * F (p i))]
  refine sum_congr rfl fun q _ => ?_
  rw [total,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem fiber_zero [Nonempty J] {s : Finset I} {a : I → K} {p : I → J → K}
    (h : Vanishes s a p) : ∀ q ∈ scores s p, total s a p q = 0 := by
  apply FeasibleKernel.signed (scores s p) (total s a p) id
    (fun _ _ _ _ e => e)
  intro t ht f
  change ∑ q ∈ scores s p, total s a p q * ∏ j ∈ t, q (f j) = 0
  rw [grouped s a p (fun q => ∏ j ∈ t, q (f j))]
  have b := h (t.toList.map f) (by simpa using ht)
  simpa only [List.map_map,prod_map_toList,Function.comp_apply] using b

theorem fiber_iff [Nonempty J] (s : Finset I) (a : I → K) (p : I → J → K) :
    Vanishes s a p ↔ ∀ q ∈ scores s p, total s a p q = 0 := by
  refine ⟨fiber_zero,fun h r _ => ?_⟩
  rw [← grouped s a p (fun q => (r.map q).prod)]
  exact sum_eq_zero fun q hq => by rw [h q hq,zero_mul]

theorem annihilate [Nonempty J] {s : Finset I} {a : I → K} {p : I → J → K}
    (h : Vanishes s a p) (T : I → K) (inv : ∀ i ∈ s, ∀ j ∈ s, p i=p j → T i=T j) :
    ∑ i ∈ s, a i * T i = 0 := by
  have cover : ∀ i ∈ s, p i ∈ scores s p := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to cover (fun i => a i * T i)]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  calc
    _ = total s a p (p j) * T j := by
      rw [total,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      rw [inv i hi j hj e]
    _ = 0 := by rw [fiber_zero h _ (cover _ hj),zero_mul]

end
end JointKernel

namespace ELModel
open CenterCounts JointKernel Finset
noncomputable section

variable {I : Type} {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (ℓ : ∀ i, Sym2 (V i) → ℝ)

def probabilities (i : I) (x : List ℝ) : ℝ := (lengthLaw (G i) (ℓ i) x).toReal

theorem same_probability {i j : I} (e : probabilities G ℓ i=probabilities G ℓ j) :
    lengthLaw (G i) (ℓ i)=lengthLaw (G j) (ℓ j) := by
  apply PMF.ext
  intro x
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ x)).mp
    (congrFun e x)

theorem signed_kernel (s : Finset I) (a : I → ℝ)
    (g : ∀ i ∈ s, IsReducedTree (G i) (ℓ i))
    (obs : Vanishes s a (probabilities G ℓ))
    (target : (ArmType → ℕ) → ℝ) :
    ∑ i ∈ s, a i * target (armCount (G i) (ℓ i)) = 0 := by
  apply annihilate obs (fun i => target (armCount (G i) (ℓ i)))
  exact fun i hi j hj e =>
    congrArg target (feasible_counts (g _ hi) (g _ hj) (same_probability G ℓ e))

theorem signed_counts (s : Finset I) (a : I → ℝ)
    (g : ∀ i ∈ s, IsReducedTree (G i) (ℓ i))
    (obs : Vanishes s a (probabilities G ℓ)) (c : ArmType) :
    ∑ i ∈ s, a i * (armCount (G i) (ℓ i) c:ℝ) = 0 :=
  signed_kernel G ℓ s a g obs (fun n => (n c:ℝ))

end
end ELModel

#print axioms JointKernel.grouped
#print axioms JointKernel.fiber_zero
#print axioms JointKernel.fiber_iff
#print axioms JointKernel.annihilate

#print axioms ELModel.same_probability
#print axioms ELModel.signed_kernel
#print axioms ELModel.signed_counts

