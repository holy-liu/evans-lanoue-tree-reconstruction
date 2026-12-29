import Grid

/-! For an n-leaf graph, the complete law has denominator n!/2.
Swapping the first two sampled leaves pairs off the orders in every
record class. No separation of edge lengths is used. -/

open Finset JointKernel
namespace PermutationLaw
noncomputable section
open scoped Classical
variable {X Y : Type}

theorem even_fiber (S : Finset X) (f : X → X) (pred : X → Prop)
    (inv : Function.Involutive f) (closed : ∀ i ∈ S, f i ∈ S)
    (neg : ∀ i, pred (f i) ↔ ¬ pred i) : Even S.card := by
  have e : (S.filter pred).card=(S.filter fun x => ¬pred x).card := by
    apply card_bij' (fun i _ => f i) (fun i _ => f i)
    · intro i hi
      obtain ⟨iS,p⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨closed _ iS,fun z => ((neg _).mp z) p⟩
    · intro i hi
      obtain ⟨iS,p⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨closed _ iS,(neg _).mpr p⟩
    · exact fun i _ => inv i
    · exact fun i _ => inv i
  refine ⟨(S.filter pred).card,?_⟩
  have z := card_filter_add_card_filter_not (s:=S) pred
  rw [← e] at z
  exact z.symm

variable [Fintype X]

def exchange (i j : Fin (Fintype.card X)) (σ : Ordering X) : Ordering X :=
  (Equiv.swap i j).trans σ

theorem exchange_twice (i j : Fin (Fintype.card X)) : Function.Involutive (exchange i j) := by
  intro σ
  apply Equiv.ext
  intro v
  exact congrArg σ (Equiv.swap_apply_self i j v)

theorem paired [DecidableEq X] (i j : Fin (Fintype.card X)) (ne : i ≠ j)
    (F : Ordering X → Y) (h : ∀ σ, F (exchange i j σ)=F σ) (y : Y) :
    Even (univ.filter fun σ => F σ = y).card := by
  let e := Fintype.equivFin X
  apply even_fiber _ (exchange i j) (fun σ => e (σ i) < e (σ j)) (exchange_twice _ _)
  · intro σ hs
    exact mem_filter.mpr ⟨mem_univ _,(h _).trans (mem_filter.mp hs).2⟩
  · intro σ
    simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,not_lt]
    exact ⟨le_of_lt,fun p => lt_of_le_of_ne p (fun g => ne (σ.injective (e.injective g.symm)))⟩

def numOrders (F : X → Y) (y : Y) :=
  (univ.filter fun x => F x=y).card

theorem sum_numOrders (F : X → Y) :
    ∑ y ∈ univ.image F,numOrders F y = Fintype.card X := by
  have s := sum_fiberwise_of_maps_to (s:=univ) (g:=F) (t:=univ.image F)
    (fun i h => mem_image_of_mem _ h) (fun _ => 1 : X → ℕ)
  simpa [numOrders] using s

theorem paired_grid [Nonempty X] (F : X → Y) (h : ∀ y, Even (numOrders F y)) :
    Nonempty (Grid (Fintype.card X/2) (fun y => ((PMF.uniformOfFintype X).map F y).toReal)) := by
  let c := fun y => numOrders F y / 2
  have m : 2 * ∑ y ∈ univ.image F,c y = Fintype.card X := by
    rw [mul_sum,← sum_numOrders F]
    exact sum_congr rfl fun y _ => Nat.two_mul_div_two_of_even (h y)
  have total := Nat.two_mul_div_two_of_even (show Even (Fintype.card X) from
    ⟨_,m.symm.trans (two_mul _)⟩)
  refine ⟨⟨univ.image F,c,?_,?_,?_⟩⟩
  · intro y no
    have z : numOrders F y = 0 := by
      rw [numOrders,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      exact no (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    simp [c,z]
  · exact Nat.mul_left_cancel (by decide : 0 < 2) (m.trans total.symm)
  · intro y
    have k := congrArg ENNReal.toReal (fiber F y)
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at k
    change ((PMF.uniformOfFintype X).map F y).toReal * (Fintype.card X:ℝ) =
      (numOrders F y:ℝ) at k
    have a : (2:ℝ)*((Fintype.card X/2:ℕ):ℝ)=(Fintype.card X:ℝ) := by exact_mod_cast total
    have b : (2:ℝ)*(c y:ℝ)=(numOrders F y:ℝ) := by
      exact_mod_cast Nat.two_mul_div_two_of_even (h y)
    rw [← a,← b,mul_left_comm] at k
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) k

theorem denom_pos {n : ℕ} (h : 2≤n) : 0 < n.factorial/2 := by
  have v : 2 ∣ n.factorial := (show 2 ∣ Nat.factorial 2 by decide).trans
    (Nat.factorial_dvd_factorial h)
  have t := Nat.le_of_dvd (Nat.factorial_pos _) v
  omega

end
end PermutationLaw

namespace ELModel
open PermutationLaw
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}

omit [DecidableEq V] in
theorem record_exchange (i j : Fin (Fintype.card (Leaf G))) (hi : i.val<2) (hj : j.val<2)
    (σ : Ordering (Leaf G)) : record G ℓ (exchange i j σ) = record G ℓ σ := by
  unfold record
  apply List.map_congr_left
  intro k hk
  obtain ⟨_,_,rfl⟩ := List.mem_range'.mp hk
  apply congrArg (spanLength G ℓ)
  have valid (v : Fin (Fintype.card (Leaf G))) (bound : ℕ) (lo : 2 ≤ bound)
      (h : v.val<bound) : (Equiv.swap i j v).val < bound := by
    rw [Equiv.swap_apply_def]
    split
    · exact lt_of_lt_of_le hj lo
    split
    · exact lt_of_lt_of_le hi lo
    exact h
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Equiv.swap i j z,valid z _ (by omega) hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Equiv.swap i j z,valid z _ (by omega) hz,by simp [exchange]⟩

set_option maxHeartbeats 700000 in
theorem probability_grid (g : IsReducedTree G ℓ) :
    Nonempty (Grid ((Fintype.card (Leaf G)).factorial/2)
      (fun y => (lengthLaw G ℓ y).toReal)) := by
  let i : Fin (Fintype.card (Leaf G)) := ⟨0,by have := g.2.1; omega⟩
  let j : Fin (Fintype.card (Leaf G)) := ⟨1,g.2.1⟩
  have : Nonempty (Ordering (Leaf G)) := ⟨(Fintype.equivFin _).symm⟩
  rw [← number]
  apply paired_grid (record G ℓ)
  have ne : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have a : i.val < 2 := Nat.zero_lt_succ _
  have b : j.val < 2 := by exact Nat.lt_succ_self _
  exact paired (X:=Leaf G) i j ne (record G ℓ)
    (record_exchange (G:=G) (ℓ:=ℓ) i j a b)

end
end ELModel

#print axioms PermutationLaw.even_fiber
#print axioms PermutationLaw.exchange_twice
#print axioms PermutationLaw.paired
#print axioms PermutationLaw.sum_numOrders
#print axioms PermutationLaw.paired_grid
#print axioms PermutationLaw.denom_pos

#print axioms ELModel.record_exchange
#print axioms ELModel.probability_grid

