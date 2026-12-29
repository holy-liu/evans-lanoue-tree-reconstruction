import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import FirstCut

/-! Comparison between exact uniform PMFs on bijections and unrestricted
tests of the raw permutation record. Positions 0 and 1 are padded with 0.
Positions above the leaf count use the recorded final length. -/
open Finset UniformOrders FirstCut
open scoped ENNReal
namespace PermutationLaw
noncomputable section

section Probability
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem fiber [DecidableEq Z] (f : X → Z) (z : Z) :
    (PMF.map f (PMF.uniformOfFintype X)) z * (Fintype.card X : ℝ≥0∞) =
      ((univ.filter (fun x => f x = z)).card : ℝ≥0∞) := by
  rw [PMF.map_apply,tsum_fintype]
  have nz : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ne := ENNReal.natCast_ne_top (Fintype.card X)
  trans (∑ x, if f x = z then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) * (Fintype.card X : ℝ≥0∞)
  · apply congrArg (· * (Fintype.card X : ℝ≥0∞))
    refine sum_congr rfl fun x _ => ?_
    by_cases h : z=f x
    · simp [h, PMF.uniformOfFintype_apply]
    · simp [h,Ne.symm h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc,ENNReal.inv_mul_cancel nz ne,mul_one]

theorem total (f : X → Z) (g : Y → Z) (n : Fintype.card X = Fintype.card Y)
    (dist : PMF.map f (PMF.uniformOfFintype X)=PMF.map g (PMF.uniformOfFintype Y))
    (w : Z → ℝ) : ∑ x, w (f x) = ∑ y, w (g y) := by
  classical
  let S := univ.image f ∪ univ.image g
  have m : ∀ x ∈ univ, f x ∈ S := fun x _ => mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have k : ∀ y ∈ univ, g y ∈ S := fun y _ => mem_union_right _ (mem_image_of_mem _ (mem_univ y))
  rw [← sum_fiberwise_of_maps_to m,← sum_fiberwise_of_maps_to k]
  refine sum_congr rfl fun z _ => ?_
  have a := fiber f z
  rw [dist,n,fiber g] at a
  have b := congrArg ENNReal.toReal a
  simp only [ENNReal.toReal_natCast] at b
  calc
    _ = ∑ _ ∈ univ.filter (fun x => f x = z), w z := by
      refine sum_congr rfl fun x h => ?_
      rw [(mem_filter.mp h).2]
    _ = ∑ _ ∈ univ.filter (fun y => g y = z), w z := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,b]
    _ = _ := by
      refine sum_congr rfl fun y h => ?_
      rw [(mem_filter.mp h).2]

theorem lengths (f : X → List ℝ) (g : Y → List ℝ) (m n : ℕ)
    (u : ∀ x, (f x).length=m) (v : ∀ y, (g y).length=n)
    (law : PMF.map f (PMF.uniformOfFintype X) = PMF.map g (PMF.uniformOfFintype Y)) :
    m=n := by
  let x := Classical.arbitrary X
  have h : f x ∈ (PMF.map f (PMF.uniformOfFintype X)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨x,PMF.mem_support_uniformOfFintype x,rfl⟩
  rw [law,PMF.mem_support_map_iff] at h
  obtain ⟨y,_,e⟩ := h
  exact (u x).symm.trans ((congrArg List.length e).symm.trans (v y))

end Probability

variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
abbrev Ordering (α : Type) [Fintype α] := Fin (Fintype.card α) ≃ α

def seq (σ : Ordering α) := List.ofFn (fun i => σ i)

theorem seq_mem (σ : Ordering α) : seq σ ∈ orders univ := by
  rw [UniformOrders.mem,seq,List.nodup_ofFn]
  refine ⟨σ.injective,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_ofFn,mem_univ,iff_true]
  exact σ.surjective x

theorem number (α : Type) [DecidableEq α] [Fintype α] :
    Fintype.card (Ordering α) = (Fintype.card α).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin α).symm,Fintype.card_fin]

theorem bijections (f : List α → ℝ) :
    (∑ σ : Ordering α, f (seq σ)) = ∑ v ∈ orders (univ : Finset α), f v := by
  have m : Set.MapsTo (seq (α:=α)) (↑(univ : Finset (Ordering α)))
      (↑(orders (univ : Finset α))) := by
    intro i _
    exact seq_mem i
  have i : Set.InjOn (seq (α:=α)) (↑(univ : Finset (Ordering α))) := by
    intro a _ b _ h
    have e := List.ofFn_inj.mp h
    exact Equiv.ext (congrFun e)
  have n : (orders (univ : Finset α)).card ≤ (univ : Finset (Ordering α)).card := by
    rw [UniformOrders.card,card_univ,card_univ,number]
  have onto := surjOn_of_injOn_of_card_le (seq (α:=α)) m i n
  refine sum_bij (fun σ _ => seq σ) (fun a _ => seq_mem a) ?_ ?_ (fun _ _ => rfl)
  · exact fun a ha b hb h => i ha hb h
  · intro b hb
    obtain ⟨a,ha,h⟩ := onto hb
    exact ⟨a,ha,h⟩

def listForm (n : ℕ) (r : Record) := (List.range' 2 (n-1)).map r

def data (W : Finset α → ℝ) (σ : Ordering α) :=
  listForm (Fintype.card α) (trace W (seq σ))

def pad (n : ℕ) (l : List ℝ) : Record := fun k =>
  if k<2 then 0 else l[min k n-2]?.getD 0

def Tiny (W : Finset α → ℝ) := ∀ s : Finset α, s.card ≤ 1 → W s=0

theorem restore {W : Finset α → ℝ} (tiny : Tiny W) (n : 2 ≤ Fintype.card α)
    (σ : Ordering α) : pad (Fintype.card α) (data W σ)=trace W (seq σ) := by
  have len0 : (seq σ).length=Fintype.card α := List.length_ofFn
  funext k
  unfold pad
  by_cases h : k<2
  · rw [if_pos h,trace]
    symm
    apply tiny
    have e := List.toFinset_card_le ((seq σ).take k)
    rw [List.length_take] at e
    omega
  · rw [if_neg h]
    have a : min k (Fintype.card α)-2 < (List.range' 2 (Fintype.card α-1)).length := by
      rw [List.length_range'];omega
    unfold data listForm
    rw [List.getElem?_eq_getElem (by rwa [List.length_map]),
      List.getElem_map, List.getElem_range',one_mul,
      show 2+(min k (Fintype.card α)-2)=min k (Fintype.card α) by omega]
    simp only [Option.getD_some,trace]
    rcases le_total k (Fintype.card α) with u|u
    · rw [min_eq_left u]
    · rw [min_eq_right u,← len0,List.take_length,List.take_of_length_le (by omega : (seq σ).length≤k)]

def distribution (W : Finset α → ℝ) : PMF (List ℝ) :=
  haveI : Nonempty (Ordering α) := ⟨(Fintype.equivFin α).symm⟩
  (PMF.uniformOfFintype (Ordering α)).map (data W)

theorem comparison {W : Finset α → ℝ} {V : Finset β → ℝ}
    (a : Tiny W) (b : Tiny V) (n : 2 ≤ Fintype.card α) (m : 2 ≤ Fintype.card β)
    (law : distribution W = distribution V) :
    Fintype.card α=Fintype.card β ∧ raw univ W=raw univ V := by
  have : Nonempty (Ordering α) := ⟨(Fintype.equivFin α).symm⟩
  have : Nonempty (Ordering β) := ⟨(Fintype.equivFin β).symm⟩
  unfold distribution at law
  have len := lengths (data W) (data V) (Fintype.card α-1) (Fintype.card β-1)
    (fun _ => by simp [data,listForm]) (fun _ => by simp [data,listForm]) law
  have e : Fintype.card α=Fintype.card β := by omega
  refine ⟨e,?_⟩
  funext g
  have h := total (data W) (data V) (by rw [number,number,e]) law
    (fun l => g (pad (Fintype.card α) l))
  have q (τ : Ordering β) : pad (Fintype.card α) (data V τ)=trace V (seq τ) := by
    rw [e,restore b m]
  simp_rw [restore a n,q] at h
  unfold raw
  rw [← bijections,← bijections]
  exact h

end
end PermutationLaw
#print axioms PermutationLaw.fiber
#print axioms PermutationLaw.total
#print axioms PermutationLaw.lengths
#print axioms PermutationLaw.seq_mem
#print axioms PermutationLaw.number
#print axioms PermutationLaw.bijections
#print axioms PermutationLaw.restore
#print axioms PermutationLaw.comparison

