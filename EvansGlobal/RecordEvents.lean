import Cylinder
import ELModel

/-! Count separating events in the actual PMF of graph records.
A test uses only equality of the observed lengths at specified times. -/

namespace RecordGap
open Finset FirstCut UniformOrders PermutationLaw
noncomputable section

def times (n : ℕ) := (List.range' 2 (n-1)).toFinset

theorem time_le (n : ℕ) (i : ℕ) (h : i ∈ times n) : i ≤ n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp (List.mem_toFinset.mp h)
  omega

theorem all_match (x y : Record) (n : ℕ) :
    listForm n y=listForm n x ↔ ∀ i ∈ times n,x i=y i := by
  rw [listForm,listForm,List.map_inj_left]
  simp only [times,List.mem_toFinset]
  exact ⟨fun k i h => (k i h).symm,fun k i h => (k i h).symm⟩

theorem detect (x y : Record) (n : ℕ) :
    hit (times n) x y = if listForm n y=listForm n x then 1 else 0 := by
  split
  · next eq =>
      exact prod_eq_one fun i hi => if_pos ((all_match _ _ _).mp eq i hi)
  · next ne =>
      rw [all_match] at ne
      push Not at ne
      obtain ⟨i,hi,no⟩ := ne
      exact prod_eq_zero hi (show matchAt x y i=0 from if_neg no)

theorem raw_atom {α : Type} [DecidableEq α] (s : Finset α) (W : Finset α → ℝ)
    (n : ℕ) (x : Record) :
    raw s W (fun y => if listForm n y=listForm n x then (1:ℝ) else 0) =
      (freq s W (times n) x:ℝ) := by
  rw [freq,Nat.cast_sum,raw]
  exact sum_congr rfl fun l _ => by rw [detect];simp

end
end RecordGap

namespace ELModel
open RecordGap Finset FirstCut UniformOrders PermutationLaw
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {n : ℕ}

def statistic (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) (f : List ℝ → ℝ) :=
  ∑ σ : Ordering (Leaf G),f (record G ℓ σ)

theorem stat_atom (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (x : List ℝ) :
    statistic G ℓ (fun y => if y=x then 1 else 0) =
       (lengthLaw G ℓ x).toReal * ((Fintype.card (Leaf G)).factorial:ℝ) := by
  have : Nonempty (Ordering (Leaf G)) := ⟨(Fintype.equivFin _).symm⟩
  have h := congrArg ENNReal.toReal (fiber (record G ℓ) x)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,number] at h
  rw [statistic,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h.symm

theorem stat_raw (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (cs : Fintype.card (Leaf G)=n) (f : List ℝ → ℝ) :
    statistic G ℓ f = raw univ (metric G ℓ) (fun x => f (listForm n x)) := by
  rw [← cs,statistic,← record_eq,raw,← bijections]
  rfl

theorem stat_pad (g : IsReducedTree G ℓ) (cs : Fintype.card (Leaf G)=n) (f : Record → ℝ) :
    statistic G ℓ (fun y => f (pad n y)) = raw univ (metric G ℓ) f := by
  rw [← cs,statistic,← record_eq,raw,← bijections]
  exact sum_congr rfl fun i _ => by rw [restore (small G ℓ g.1) g.2.1]

theorem separated_event (cs : Fintype.card (Leaf G)=n) (ct : Fintype.card (Leaf H)=n)
    (ne : lengthLaw G ℓ≠lengthLaw H m) :
    ∃ x,freq univ (metric G ℓ) (times n) x ≠ freq univ (metric H m) (times n) x := by
  by_contra! e
  apply ne
  apply PMF.ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp
  apply mul_right_cancel₀ (show (n.factorial:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  have a := stat_atom G ℓ y
  have b := stat_atom H m y
  rw [cs] at a
  rw [ct] at b
  rw [← a,← b,stat_raw G ℓ cs,stat_raw H m ct]
  by_cases h : ∃ x,listForm n x=y
  · obtain ⟨x,rfl⟩ := h
    rw [raw_atom,raw_atom,e]
  · push Not at h
    simp [raw,h]

end
end ELModel

#print axioms RecordGap.time_le
#print axioms RecordGap.all_match
#print axioms RecordGap.detect
#print axioms RecordGap.raw_atom

#print axioms ELModel.stat_atom
#print axioms ELModel.stat_raw
#print axioms ELModel.stat_pad
#print axioms ELModel.separated_event

