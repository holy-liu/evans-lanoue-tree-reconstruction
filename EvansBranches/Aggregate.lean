import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Linear steps in converting unresolved deletion mixtures to rooted data. -/
open Finset
namespace Aggregate

/-- Expand a sum of signed point masses against an arbitrary test. The
    index can contain both a side and a deletion order. No separation of
    the start and finish values or of the orders is assumed. -/
theorem integrate {ι α : Type} [DecidableEq α] (I : Finset ι) (S : Finset α)
    (a b : ι → α) (ha : ∀ i ∈ I, a i ∈ S) (hb : ∀ i ∈ I, b i ∈ S)
    (test : α → ℝ) :
    (∑ t ∈ S, test t * ∑ i ∈ I, ((if b i = t then (1:ℝ) else 0) -
        (if a i = t then (1:ℝ) else 0))) =
    ∑ i ∈ I, (test (b i) - test (a i)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [ha i hi, hb i hi]

/-- Losses before a selected suffix are removed multiplicatively.
    The final difference then contributes just a stem correction. -/
theorem cancel_prefix (pre tail stem : ℝ) (hp : pre ≠ 0) :
    (pre*tail*stem)/pre - (pre*tail)/pre = (stem-1)*tail := by
  rw [← sub_div, div_eq_iff hp]
  ring

/-- For any fixed nonempty sample, the branch contributions telescope
    over the nested path from the span to the chosen root. -/
theorem telescope {R : Type} [CommRing R] (v s : ℕ → R) (n : ℕ)
    (step : ∀ i, i < n → v (i+1) = s i * v i) :
    v n = v 0 + ∑ i ∈ range n, (s i-1)*v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rw [step n (Nat.lt_succ_self n), sum_range_succ, ← add_assoc, ← h]
    ring

/-- In the balanced case u is the unrooted transform, sides is the
    sum for the two halves, and corr denotes all strict contributions.
    t is the monomial of a half central edge. -/
theorem balanced {R : Type} [CommRing R] (P Q u sides corr t : R)
    (a : P+Q=sides+corr)
    (b : u=sides-1+t^2*(P-1)*(Q-1)) :
    (1+t*(P-1))*(1+t*(Q-1)) =
    u+corr+(t-1)*(sides+corr-2) := by
  rw [b, ← a]
  have e : corr=P+Q-sides := by rw [a]; ring
  rw [e]
  ring

/-- A strictly triangular family of linear extensions is invertible by
    successive subtraction. Each vector may encode every ordered word. -/
theorem successive {V : Type} [AddCommGroup V] (A B : ℕ → V)
    (extend : ℕ → ℕ → V → V) (m : ℕ)
    (eqn : ∀ j, j ≤ m →
      A j + ∑ i ∈ range j, extend j i (A i) =
      B j + ∑ i ∈ range j, extend j i (B i)) :
    ∀ j, j ≤ m → A j = B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have lower : (∑ i ∈ range j, extend j i (A i)) =
        ∑ i ∈ range j, extend j i (B i) := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [ih i lt (Nat.le_trans (Nat.le_of_lt lt) hj)]
    have atj := eqn j hj
    rw [lower] at atj
    exact add_right_cancel atj

end Aggregate
#print axioms Aggregate.integrate
#print axioms Aggregate.cancel_prefix
#print axioms Aggregate.telescope
#print axioms Aggregate.balanced
#print axioms Aggregate.successive
