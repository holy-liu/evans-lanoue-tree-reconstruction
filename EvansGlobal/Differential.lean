import Mathlib.Algebra.Polynomial.Derivative
import RootBranch
import Mathlib.Tactic.LinearCombination

/-! A comparison of derivatives in the removal variable. The zero
initial condition forces coefficientwise bounds in the subset variable.
No fraction field or choice of polynomial roots is needed. -/

open Polynomial Finset RootBranch
namespace Splits
set_option synthInstance.maxSize 512
noncomputable section
variable {U V H R S T U' V' : P[X]} {n m j b c : ℕ}

def Limited (U : P[X]) (b : ℕ) : Prop := ∀ j,(U.coeff j).natDegree≤b

theorem Limited.mul (u : Limited U n) (v : Limited V m) : Limited (U*V) (n+m) := by
  intro k
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun x _ => natDegree_mul_le.trans (Nat.add_le_add (u _) (v _))

theorem Limited.sub (u : Limited U n) (v : Limited V n) : Limited (U-V) n := by
  intro k
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (u _) (v _))

theorem Limited.const {A : P} (a : A.natDegree≤n) : Limited (C A) n := by
  intro i
  rw [coeff_C]
  split
  · exact a
  · simp

theorem degree_step (U : P[X]) (j : ℕ) :
    ((derivative U).coeff j).natDegree=(U.coeff (j+1)).natDegree := by
  rw [coeff_derivative]
  by_cases z : U.coeff (j+1)=0
  · simp [z]
  have e : (j:P)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero j)
  rw [natDegree_mul z e,← Nat.cast_add_one,natDegree_natCast,add_zero]

theorem Limited.diff (a : Limited U c) : Limited (derivative U) c := by
  intro i
  rw [degree_step]
  exact a _

theorem coeff_deriv_ne (h : U.coeff (j+1)≠0) : (derivative U).coeff j≠0 := by
  rw [coeff_derivative]
  exact mul_ne_zero h (by exact_mod_cast (Nat.succ_ne_zero j))

theorem product_coeff (U V : P[X]) (j : ℕ) :
    (U*V).coeff j=∑ i ∈ range (j+1),U.coeff i*V.coeff (j-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => U.coeff i*V.coeff k)]

theorem mul_small {u v : P} (h : u≠0 → u.natDegree+n≤b) (k : v.natDegree≤n) :
    (u*v).natDegree≤b := by
  by_cases e : u=0
  · simp [e]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left k _).trans (h e))

theorem differential_bound
    (u : Limited U n) (v : Limited V n) (deg : (U.coeff 0).natDegree=n) (nz : U.coeff 0≠0)
    (initial : R.coeff 0=0) (err : Limited (derivative R*U-R*V) b) :
    ∀ j,R.coeff j≠0 → (R.coeff j).natDegree+n≤b := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · exact fun z => (z initial).elim
    intro pos
    have l := err j
    rw [coeff_sub,product_coeff,sum_range_succ,Nat.sub_self] at l
    have x : (∑ i ∈ range j, (derivative R).coeff i * U.coeff (j-i)).natDegree≤b := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      apply mul_small _ (u _)
      intro h
      rw [degree_step]
      apply ih (i+1) (Nat.succ_lt_succ (mem_range.mp hi))
      exact fun z => h (by rw [coeff_derivative,z,zero_mul])
    have y : ((R*V).coeff j).natDegree≤b := by
      rw [product_coeff]
      apply natDegree_sum_le_of_forall_le
      exact fun i hi => mul_small (ih i (mem_range.mp hi)) (v _)
    have z := (natDegree_sub_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le l y)) x)
    rw [sub_add_cancel,add_sub_cancel_left,natDegree_mul (coeff_deriv_ne pos) nz,degree_step,
      deg] at z
    exact z

def crossDelta (A B : P[X]) := A*C (B.coeff 0)-B*C (A.coeff 0)

theorem differential_eq {A B : P[X]} (p : U*derivative A=V*A)
    (q : U'*derivative B=V'*B) :
    derivative (crossDelta A B)*U-crossDelta A B*V =
      C (A.coeff 0)*((V-V')*B-(U-U')*derivative B) := by
  simp only [crossDelta,derivative_sub,derivative_mul,derivative_C,mul_zero,add_zero]
  calc
    _ = C (B.coeff 0)*(U*derivative A-V*A) - C (A.coeff 0)*(U'*derivative B-V'*B) +
        C (A.coeff 0)*((V-V')*B-(U-U')*derivative B) := by ring
    _ = _ := by rw [p,q];ring

theorem cross_degree {A B : P[X]}
    (p : U*derivative A=V*A) (q : U'*derivative B=V'*B)
    (u : Limited U n) (v : Limited V n) (deg : (U.coeff 0).natDegree=n) (nz : U.coeff 0≠0)
    (x : Limited (U-U') m) (y : Limited (V-V') m) (a : Limited A c) (d : Limited B c) :
    ∀ j,(crossDelta A B).coeff j≠0 → ((crossDelta A B).coeff j).natDegree+n≤c+(m+c) := by
  refine differential_bound u v deg nz ?_ ?_
  · rw [crossDelta,coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,sub_self]
  · rw [differential_eq p q]
    exact (Limited.const (a 0)).mul ((y.mul d).sub (x.mul d.diff))

theorem cross_coeff (A B : P[X]) (j : ℕ) : (crossDelta A B).coeff j=
    A.coeff j*B.coeff 0-B.coeff j*A.coeff 0 := by rw [crossDelta,coeff_sub,coeff_mul_C,coeff_mul_C]


end
end Splits

#print axioms Splits.Limited.mul
#print axioms Splits.Limited.sub
#print axioms Splits.Limited.const
#print axioms Splits.degree_step
#print axioms Splits.Limited.diff
#print axioms Splits.coeff_deriv_ne
#print axioms Splits.product_coeff
#print axioms Splits.mul_small
#print axioms Splits.differential_bound
#print axioms Splits.differential_eq
#print axioms Splits.cross_degree
#print axioms Splits.cross_coeff

