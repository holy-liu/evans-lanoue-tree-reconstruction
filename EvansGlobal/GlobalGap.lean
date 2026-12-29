import GlobalLift

/-! Recover a large factor from the high terms of a product and of the
factor. All degree bounds are on *differences*. -/

namespace GlobalGap
open Polynomial GlobalLift
noncomputable section
variable {K : Type} [Field K]

def Short (m : ℕ) (H : K[X][X]) : Prop :=
  ∀ n, (H.coeff n).natDegree ≤ m ∧ eval 1 (H.coeff n) = 0

theorem zero_of_pow (m : ℕ) (P : K[X]) (dv : X^m ∣ P)
    (small : P.natDegree ≤ m ∧ eval 1 P = 0) : P = 0 :=
  normalized_zero _ _ dv (by simpa [natDegree_pow] using small.1)
    (by simp [eval_pow]) small.2

theorem common (m d : ℕ) (A B B' : K[X][X]) (md : m ≤ d)
    (a : A.coeff 0 = X^d) (h : Short m (A*B - A*B')) : B = B' := by
  apply Polynomial.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := first_difference A B A B' n (fun _ _ => rfl) ih
    rw [a,sub_self,zero_mul,zero_add] at e
    have v := h n
    rw [e] at v
    have u := zero_of_pow m _ (dvd_mul_of_dvd_right (pow_dvd_pow X md) _) v
    have g := (mul_eq_zero.mp u).resolve_right (pow_ne_zero _ X_ne_zero)
    exact sub_eq_zero.mp g

theorem recover (m d : ℕ) (A B A' B' : K[X][X]) (gap : m+m ≤ d)
    (a : A'.coeff 0 = X^d) (b : B.coeff 0 = X^m)
    (big : Short m (A-A')) (prod : Short m (A*B - A'*B')) :
    A = A' ∧ B = B' := by
  have E : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [a,b] at eq
      have z := prod n
      rw [eq] at z
      have dv : (X : K[X])^m ∣ X^d := pow_dvd_pow _ (show m≤d by omega)
      have u := zero_of_pow m _ (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right dv _)) z
      have v : (X : K[X])^m ∣ A.coeff n - A'.coeff n := by
        have d2 : (X : K[X])^m * X^m ∣ X^d := by
          rw [← pow_add]
          exact pow_dvd_pow _ gap
        obtain ⟨q,hq⟩ := d2
        rw [hq] at u
        refine ⟨-(B.coeff n-B'.coeff n)*q,?_⟩
        apply mul_right_cancel₀ (pow_ne_zero m (X_ne_zero (R := K)))
        calc
          _ = -((B.coeff n - B'.coeff n)*(X^m*X^m*q)) := eq_neg_of_add_eq_zero_left u
          _ = _ := by ring
      have short := big n
      rw [coeff_sub] at short
      have zero := zero_of_pow _ _ v short
      rw [zero,zero_mul,zero_add] at u
      exact ⟨sub_eq_zero.mp zero,
        sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (pow_ne_zero _ X_ne_zero))⟩
  exact ⟨Polynomial.ext fun n => (E n).1,Polynomial.ext fun n => (E n).2⟩

/-- The two means suffice. In the application A is the fixed exterior, B
is the normalized mean of a single retained arm, and C is the product
of every arm in the class. -/
theorem global_eq (m d : ℕ) (A B C A' B' C' : K[X][X]) (gap : m+m ≤ d)
    (a : A'.coeff 0 = X^d) (b : B.coeff 0 = X^m)
    (big : Short m (A-A')) (pair : Short m (A*B-A'*B'))
    (tree : Short m (A*C-A'*C')) : A*C = A'*C' := by
  obtain ⟨e,_⟩ := recover m d A B A' B' gap a b big pair
  subst A
  rw [common m d A' C C' (by omega) a tree]

end
end GlobalGap
#print axioms GlobalGap.zero_of_pow
#print axioms GlobalGap.common
#print axioms GlobalGap.recover
#print axioms GlobalGap.global_eq
