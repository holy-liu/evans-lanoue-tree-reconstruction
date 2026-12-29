import GlobalSingle
import GlobalGap

/-! Two largest arms with equal whole length and different stems.
Y is the translated subset variable. t is z-1. The first equation
uses a weighted mean of the two one-arm exteriors. The second uses
the full tree. No coprimality of leaf counts is required. -/
namespace LastTwo
open Polynomial GlobalSingle GlobalGap GlobalLift
noncomputable section
variable {K : Type} [Field K]

theorem full (m l : ℕ) (lpos : 0<l) (lm : l≤m)
    (D H A : K[X]) (d : D.natDegree ≤ l) (h : H.natDegree ≤ l)
    (n : eval 1 D = 0) (a : A.natDegree ≤ m-l)
    (two : H+(X^(m+m)-1)*D+(X^(l+m)-1)*A=0) :
    D=0 ∧ H=0 ∧ A=0 := by
  have decomp : (X:K[X])^(m+m) = X^(l+m)*X^(m-l) := by
    rw [← pow_add, show l+m+(m-l)=m+m by omega]
  have eq : H+(X^(m-l)-1)*D=-(X^(l+m)-1)*(A+X^(m-l)*D) := by
    calc
      _ = (H+(X^(m+m)-1)*D+(X^(l+m)-1)*A)
        -(X^(l+m)-1)*(A+X^(m-l)*D) := by rw [decomp]; ring
      _ = _ := by rw [two]; ring
  have bound : (H+(X^(m-l)-1)*D).natDegree ≤ m := by
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    refine natDegree_mul_le.trans ?_
    have w := natDegree_sub_le ((X:K[X])^(m-l)) 1
    rw [natDegree_pow,natDegree_X,natDegree_one] at w
    omega
  have ne := nonzero (K := K) (l+m) (by omega)
  have aux : A+X^(m-l)*D = 0 := by
    by_contra j
    rw [eq,natDegree_mul (neg_ne_zero.mpr ne) j,natDegree_neg,
      sub_one_degree _ (by omega)] at bound
    omega
  have dn : D = 0 := by
    by_contra j
    have ax : A = -(X^(m-l)*D) := eq_neg_of_add_eq_zero_left aux
    rw [ax,natDegree_neg,natDegree_mul (pow_ne_zero _ X_ne_zero) j,
      natDegree_pow,natDegree_X] at a
    have t := eq_C_of_natDegree_eq_zero (p := D) (by omega)
    rw [t,eval_C] at n
    exact j (by rw [t,n,map_zero])
  rw [dn,mul_zero,add_zero] at aux
  simp only [dn,aux,mul_zero,add_zero] at eq
  exact ⟨dn,eq,aux⟩

theorem step (m l : ℕ) (lpos : 0<l) (lm : l≤m)
    (D H A W : K[X]) (d : D.natDegree ≤ l) (h : H.natDegree ≤ l)
    (n : eval 1 D = 0) (a : A.natDegree ≤ m-l)
    (one : H+(X^m-1)*D+(X^l-1)*W=0)
    (two : H+(X^(m+m)-1)*D+(X^(l+m)-1)*A=0) :
    D=0 ∧ H=0 ∧ A=0 ∧ W=0 := by
  obtain ⟨dn,eq,aux⟩ := full m l lpos lm D H A d h n a two
  rw [dn,mul_zero,add_zero,eq,zero_add] at one
  exact ⟨dn,eq,aux,(mul_eq_zero.mp one).resolve_left (nonzero _ lpos)⟩

theorem identify (p q : K) (ne : p≠q) (A B : K[X])
    (a : A+B=0) (b : C p * A + C q * B = 0) :
    A = 0 ∧ B = 0 := by
  have h : C (p-q) * A = 0 := by
    rw [map_sub]
    calc
      _ = C p * A + C q * B - C q * (A+B) := by ring
      _ = 0 := by rw [a,b]; ring
  have np : C (p-q) ≠ 0 := by
    exact C_ne_zero.mpr (sub_ne_zero.mpr ne)
  have z := (mul_eq_zero.mp h).resolve_left np
  rw [z,zero_add] at a
  exact ⟨z,a⟩

end
end LastTwo
#print axioms LastTwo.full
#print axioms LastTwo.step
#print axioms LastTwo.identify

