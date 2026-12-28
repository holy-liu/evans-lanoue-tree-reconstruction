import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The linearization used in the two-window centroid formula.
The ring can be a truncated series algebra with a shuffle coefficient ring.
The abstract product and Euler rule are explicit hypotheses.
-/
open Finset
namespace CentroidMix

section
variable {R : Type} [CommRing R]

/-- Two errors which start at degree at least half the leaf count
have zero product in every degree strictly less than the leaf count. -/
theorem high_product (n j : ℕ) (hj : j < n) (a b : ℕ → R)
    (ha : ∀ i, 2*i < n → a i = 0) (hb : ∀ i, 2*i < n → b i = 0) :
    ∑ i ∈ range (j+1), a i * b (j-i) = 0 := by
  apply sum_eq_zero
  intro i hi
  by_cases small : 2*i < n
  · rw [ha i small, zero_mul]
  · rw [hb (j-i) (by omega), mul_zero]

/-- Euler multiplication by degree preserves the high support. -/
theorem high_euler (n : ℕ) (a : ℕ → R)
    (ha : ∀ i, 2*i < n → a i = 0) :
    ∀ i, 2*i < n → (i:R) * a i = 0 := by
  intro i hi
  rw [ha i hi, mul_zero]

/-- A series and its Euler logarithmic derivative are related by
D B = B * ell. Products turn these logarithmic derivatives into sums. -/
theorem euler_product {ι : Type} (s : Finset ι) (B ell : ι → R)
    (D : R → R) (one : D 1=0) (rule : ∀ a b, D (a*b)=D a*b+a*D b)
    (branch : ∀ i ∈ s, D (B i)=B i * ell i) :
    D (∏ i ∈ s, B i) = (∏ i ∈ s, B i)*(∑ i ∈ s, ell i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one]
  | @insert i s h ih =>
    rw [prod_insert h, sum_insert h, rule, branch i (by simp)]
    rw [ih (fun k hk => branch k (mem_insert_of_mem hk))]
    ring

/-- The error e and its derivative de start in the high half.
The first two premises describe the observed and rooted Euler rules. -/
theorem linearize (q iq h e de l : R) (inv : iq*q=1)
    (eqn : q*h+de=(q+e)*l)
    (sq : e*e=0) (dsq : e*de=0) :
    q*l + e*h - de = q*h := by
  have z : q*(e*l-e*h)=0 := by
    calc
      _ = e*((q+e)*l)-e*e*l-e*(q*h) := by ring
      _ = 0 := by rw [← eqn, sq, zero_mul, mul_add, dsq]; ring
  have ez : e*l-e*h=0 := by
    calc
      _ = iq*(q*(e*l-e*h)) := by rw [← mul_assoc, inv, one_mul]
      _ = 0 := by rw [z,mul_zero]
  rw [add_mul,sub_eq_zero.mp ez] at eqn
  rw [← eqn,add_sub_cancel_right]

/-- Each summand is computable from a candidate arm and the observations. -/
theorem columns {ι : Type} (s : Finset ι) (ell d ed : ι → R) (q iq h : R)
    (inv : iq*q=1)
    (eqn : q*h+(∑ i ∈ s, ed i) =
      (q+(∑ i ∈ s, d i))*(∑ i ∈ s, ell i))
    (sq : (∑ i ∈ s, d i)*(∑ i ∈ s, d i)=0)
    (dsq : (∑ i ∈ s, d i)*(∑ i ∈ s, ed i)=0) :
    (∑ i ∈ s, (q*ell i+d i*h-ed i)) = q*h := by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  exact linearize q iq h _ _ _ inv eqn sq dsq

/-- Removing an arm from the series of late observations yields the
outside series, even if its nonconstant terms are dependent. -/
theorem outside (v u inv rest : R) (h : v=u*rest) (g : inv*u=1) :
    inv*v=rest := by
  rw [h, ← mul_assoc, g, one_mul]

end

/-- A row representation certifies a target statistic even when no
unique list of arm counts is supplied by the linear equations. -/
theorem dual {ι κ : Type} (s : Finset ι) (rows : Finset κ)
    (A : κ → ι → ℝ) (weights : κ → ℝ) (goal x y : ι → ℝ)
    (representation : ∀ i ∈ s, goal i=∑ j ∈ rows, weights j*A j i)
    (data : ∀ j ∈ rows, (∑ i ∈ s, A j i*x i) = ∑ i ∈ s, A j i*y i) :
    (∑ i ∈ s, goal i*x i) = ∑ i ∈ s, goal i*y i := by
  have expand (v : ι → ℝ) :
      (∑ i ∈ s, goal i*v i) = ∑ j ∈ rows, weights j * ∑ i ∈ s, A j i*v i := by
    simp only [mul_sum]
    rw [sum_comm (s := rows)]
    refine sum_congr rfl fun i hi => ?_
    rw [representation i hi,sum_mul]
    simp only [mul_assoc]
  rw [expand x,expand y]
  exact sum_congr rfl fun j hj => by rw [data j hj]

end CentroidMix
#print axioms CentroidMix.high_product
#print axioms CentroidMix.high_euler
#print axioms CentroidMix.euler_product
#print axioms CentroidMix.linearize
#print axioms CentroidMix.columns
#print axioms CentroidMix.outside
#print axioms CentroidMix.dual
