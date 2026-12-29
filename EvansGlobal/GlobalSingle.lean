import GlobalLift

/-! Cancellation for a large exterior when a nonempty single branch
is multiplied by its nonempty exterior. Uses no gcd assumption. -/
namespace GlobalSingle
open Polynomial GlobalLift
noncomputable section
variable {K : Type} [Field K]

theorem sub_one_degree (d : ℕ) (h : 0<d) :
    ((X:K[X])^d-1).natDegree = d := by
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp [natDegree_pow]
  · simp [natDegree_pow,h]

theorem nonzero (d : ℕ) (h : 0<d) : (X:K[X])^d-1 ≠ 0 := by
  intro e
  have q := sub_one_degree (K := K) d h
  rw [e,natDegree_zero] at q
  omega

theorem residue (m l : ℕ) (h : m<l)
    (D E : K[X]) (small : D.natDegree < m)
    (eq : D * (X^m-1) + E * (X^l-1) = 0) : D = 0 ∧ E = 0 := by
  have pos : 0<l := by omega
  have dv : X^l-1 ∣ (X^(l-m)-1)*D := by
    refine ⟨D+X^(l-m)*E,?_⟩
    have ex : (X:K[X])^l = X^(l-m)*X^m := by
      rw [← pow_add,Nat.sub_add_cancel h.le]
    calc
      _ = (X^l-1)*(D+X^(l-m)*E)
          - X^(l-m)*(D*(X^m-1)+E*(X^l-1)) := by rw [ex]; ring
      _ = _ := by rw [eq,mul_zero,sub_zero]
  have zero : D=0 := by
    by_contra hz
    have p : 0<l-m := by omega
    have u := nonzero (K := K) _ p
    have le := natDegree_le_of_dvd dv (mul_ne_zero u hz)
    rw [natDegree_mul u hz,sub_one_degree l pos,sub_one_degree _ p] at le
    omega
  rw [zero,zero_mul,zero_add] at eq
  exact ⟨zero,(mul_eq_zero.mp eq).resolve_right (nonzero _ pos)⟩

theorem unique (A B A' B' : K[X][X]) (m l : ℕ) (h : m<l)
    (a : A'.coeff 0 = X^l-1)
    (b : B.coeff 0 = X^m-1)
    (small : ∀ n, (A.coeff n - A'.coeff n).natDegree < m)
    (prod : A*B=A'*B') : A=A' ∧ B=B' := by
  have e : ∀ n, A.coeff n = A'.coeff n ∧ B.coeff n = B'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq := first_difference A B A' B' n
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [a,b,prod,sub_self,coeff_zero] at eq
      obtain ⟨u,v⟩ := residue m l h _ _ (small n) eq.symm
      exact ⟨sub_eq_zero.mp u, sub_eq_zero.mp v⟩
  exact ⟨Polynomial.ext fun n => (e n).1,Polynomial.ext fun n => (e n).2⟩

end
end GlobalSingle

#print axioms GlobalSingle.sub_one_degree
#print axioms GlobalSingle.nonzero
#print axioms GlobalSingle.residue
#print axioms GlobalSingle.unique
