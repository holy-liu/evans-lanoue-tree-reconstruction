import Mathlib.Algebra.Polynomial.Bivariate
import LastTwo
import RootBranch

/-! Getting t-coefficients while the subset variable remains symbolic.
Transfer the lifting lemmas to the orientation used in this development. -/

open Polynomial Polynomial.Bivariate RootBranch
namespace Splits
noncomputable section

theorem coeff_swap (A : P) (n j : ℕ) :
    ((swap A).coeff n).coeff j=(A.coeff j).coeff n := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial k a =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_monomial]
    rw [coeff_C_mul_X_pow]
    by_cases e : k=j
    · simp [e]
    · simp [e,Ne.symm e]

theorem eval_swap (A : P) (n : ℕ) :
    ((swap A).coeff n).eval 1=(A.eval 1).coeff n := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,eval_add,hf,hg]
  | monomial k a =>
    rw [swap_monomial,coeff_mul_C,coeff_map,eval_mul,eval_C,eval_pow,eval_X,eval_monomial]
    simp

theorem swap_zero (A : P) : (swap A).coeff 0=A.map constantCoeff := by
  ext j
  rw [coeff_swap,coeff_map]
  rfl

theorem degree_swap (A : P) (n : ℕ) : ((swap A).coeff n).natDegree≤A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [coeff_swap,coeff_eq_zero_of_natDegree_lt h,coeff_zero]

theorem swapped_short {A : P} {m : ℕ} (deg : A.natDegree≤m) (z : A.eval 1=0) :
    GlobalGap.Short m (swap A) := by
  intro i
  exact ⟨(degree_swap A i).trans deg,by rw [eval_swap,z,coeff_zero]⟩

theorem gap_recover {m n : ℕ} (A B A' B' : P) (gap : m+m ≤ n)
    (a : A'.map constantCoeff=X^n) (b : B.map constantCoeff=X^m)
    (big : (A-A').natDegree≤m) (n1 : (A-A').eval 1=0)
    (pair : (A*B-A'*B').natDegree≤m) (n2 : (A*B-A'*B').eval 1=0) :
    A=A' ∧ B=B' := by
  have l := swapped_short big n1
  have r := swapped_short pair n2
  rw [map_sub] at l
  rw [map_sub,map_mul,map_mul] at r
  obtain ⟨x,y⟩ := GlobalGap.recover m n (swap A) (swap B) (swap A') (swap B') gap
    ((swap_zero _).trans a) ((swap_zero _).trans b) l r
  exact ⟨swap.injective x,swap.injective y⟩

theorem residual_recover {m n : ℕ} (A B A' B' : P) (pos : 0<m)
    (a : A'.map constantCoeff=X^n) (b : B.map constantCoeff=(X^m-1)*(X^m-1))
    (deg : (A-A').natDegree≤n) (norm : (A-A').eval 1=0) (eq : A*B=A'*B') :
    A=A' ∧ B=B' := by
  have s := swapped_short deg norm
  rw [map_sub] at s
  have h := congrArg (swap (R:=ℚ)) eq
  rw [map_mul,map_mul] at h
  obtain ⟨x,y⟩ := GlobalLift.residual (swap A) (swap B) (swap A') (swap B') n m m pos pos h
    (fun i => by simpa only [coeff_sub] using (s i).2)
    (fun i => by simpa only [coeff_sub] using (s i).1)
    ((swap_zero _).trans a) ((swap_zero _).trans b)
  exact ⟨swap.injective x,swap.injective y⟩

theorem single_recover {m n : ℕ} (A B A' B' : P) (lt : m<n)
    (a : A'.map constantCoeff=X^n-1) (b : B.map constantCoeff=X^m-1)
    (deg : (A-A').natDegree<m) (eq : A*B=A'*B') :
    A=A' ∧ B=B' := by
  have h := congrArg (swap (R:=ℚ)) eq
  rw [map_mul,map_mul] at h
  obtain ⟨x,y⟩ := GlobalSingle.unique (swap A) (swap B) (swap A') (swap B') m n lt
    ((swap_zero _).trans a) ((swap_zero _).trans b) (fun i => by
      rw [← coeff_sub,← map_sub]
      exact (degree_swap _ _).trans_lt deg) h
  exact ⟨swap.injective x,swap.injective y⟩


end
end Splits

#print axioms Splits.coeff_swap
#print axioms Splits.eval_swap
#print axioms Splits.swap_zero
#print axioms Splits.degree_swap
#print axioms Splits.swapped_short
#print axioms Splits.gap_recover
#print axioms Splits.residual_recover
#print axioms Splits.single_recover

