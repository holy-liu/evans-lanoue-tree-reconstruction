import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! Uniqueness in a bivariate product. The inner variable Y is
one plus the subset variable, and the outer variable is z minus one. -/

open Polynomial Finset
namespace GlobalLift
noncomputable section
variable {K : Type} [Field K]

/-- A polynomial with a known factor using up the degree budget and
an additional zero away from that factor has to vanish. -/
theorem normalized_zero (P H : K[X]) (h : P ∣ H)
    (deg : H.natDegree ≤ P.natDegree) (p : eval 1 P ≠ 0)
    (z : eval 1 H = 0) : H = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [eval_mul] at z
  have q := (mul_eq_zero.mp z).resolve_left p
  have pn : P ≠ 0 := by
    intro e
    exact p (by rw [e, eval_zero])
  by_cases qn : Q = 0
  · rw [qn,mul_zero]
  rw [natDegree_mul pn qn] at deg
  have eq := eq_C_of_natDegree_eq_zero (p := Q) (by omega)
  rw [eq,eval_C] at q
  rw [eq,q,map_zero,mul_zero]

theorem first_term {R : Type} [CommRing R] (P Q : R[X]) (n : ℕ)
    (h : ∀ j < n, P.coeff j = 0) :
    (P*Q).coeff n = P.coeff n * Q.coeff 0 := by
  rw [coeff_mul]
  refine sum_eq_single (n,0) ?_ ?_
  · rintro ⟨i,j⟩ mem ne
    have eq : i+j = n := mem_antidiagonal.mp mem
    have lt : i < n := by
      by_contra e
      exact ne (Prod.ext (show i=n by omega) (show j=0 by omega))
    exact (congrArg (fun a => a * Q.coeff j) (h i lt)).trans (zero_mul _)
  · simp

theorem first_difference {R : Type} [CommRing R]
    (A B A' B' : R[X]) (n : ℕ)
    (a : ∀ j < n, A.coeff j = A'.coeff j)
    (b : ∀ j < n, B.coeff j = B'.coeff j) :
    (A*B - A'*B').coeff n =
      (A.coeff n - A'.coeff n) * B.coeff 0 +
      (B.coeff n - B'.coeff n) * A'.coeff 0 := by
  rw [show A*B - A'*B' = (A-A')*B + (B-B')*A' by ring, coeff_add]
  have f : ∀ j < n, (A-A').coeff j = 0 := by
    intro j hj
    rw [coeff_sub,a j hj,sub_self]
  have g : ∀ j < n, (B-B').coeff j = 0 := by
    intro j hj
    rw [coeff_sub,b j hj,sub_self]
  rw [first_term _ B n f,first_term _ A' n g,coeff_sub,coeff_sub]

/-- Equality of products with a normalized coprime specialization. -/
theorem separate (A B A' B' : K[X][X])
    (prod : A*B = A'*B')
    (norm : ∀ n, eval 1 (A.coeff n - A'.coeff n) = 0)
    (degree : ∀ n, (A.coeff n - A'.coeff n).natDegree ≤ (A'.coeff 0).natDegree)
    (nz : eval 1 (A'.coeff 0) ≠ 0)
    (cop : IsCoprime (A'.coeff 0) (B.coeff 0)) :
    A = A' ∧ B = B' := by
  have nn : A'.coeff 0 ≠ 0 := by
    intro e
    exact nz (by rw [e,eval_zero])
  have h : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [prod, sub_self, coeff_zero] at eq
      have dv : A'.coeff 0 ∣ (A.coeff n - A'.coeff n) * B.coeff 0 := by
        refine ⟨-(B.coeff n - B'.coeff n),?_⟩
        rw [mul_neg, mul_comm (A'.coeff 0)]
        exact eq_neg_of_add_eq_zero_left eq.symm
      have u := normalized_zero _ _ (cop.dvd_of_dvd_mul_right dv)
        (degree n) nz (norm n)
      rw [u,zero_mul,zero_add] at eq
      exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right nn)⟩
  exact ⟨Polynomial.ext fun n => (h n).1,Polynomial.ext fun n => (h n).2⟩

theorem power_coprime (l m : ℕ) (hm : 0 < m) :
    IsCoprime ((X:K[X])^l) (X^m-1) := by
  have c : IsCoprime (X:K[X]) (X^m-1) := by
    refine ⟨X^(m-1),-1,?_⟩
    rw [← pow_succ, Nat.sub_add_cancel hm]
    ring
  exact c.pow_left

theorem residual (A B A' B' : K[X][X]) (l p q : ℕ) (hp : 0<p) (hq : 0<q)
    (prod : A*B = A'*B')
    (norm : ∀ n, eval 1 (A.coeff n - A'.coeff n) = 0)
    (deg : ∀ n, (A.coeff n - A'.coeff n).natDegree ≤ l)
    (a : A'.coeff 0 = X^l)
    (b : B.coeff 0 = (X^p-1)*(X^q-1)) :
    A = A' ∧ B = B' := by
  apply separate A B A' B' prod norm
  · intro n
    simpa [a,natDegree_pow] using deg n
  · simp [a,eval_pow]
  · rw [a,b]
    exact (power_coprime _ _ hp).mul_right (power_coprime _ _ hq)

end
end GlobalLift

#print axioms GlobalLift.normalized_zero
#print axioms GlobalLift.first_term
#print axioms GlobalLift.first_difference
#print axioms GlobalLift.separate
#print axioms GlobalLift.power_coprime
#print axioms GlobalLift.residual
