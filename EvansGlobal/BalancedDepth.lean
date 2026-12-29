import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! Depth and high-gain inversion, in the polynomial coordinates of
Sections 14 and 15. The two halves may have identical profiles. -/
open Polynomial
namespace BalancedDepth
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R]

theorem pair (A B A' B' : R) (s : A+B=A'+B') (p : A*B=A'*B') :
    A=A' ∧ B=B' ∨ A=B' ∧ B=A' := by
  have h : (A-A')*(A-B')=0 := by
    calc
      _ = A*A - A*(A'+B') + A'*B' := by ring
      _ = 0 := by rw [← s,← p]; ring
  rcases mul_eq_zero.mp h with a|b
  · rw [sub_eq_zero.mp a] at s
    exact Or.inl ⟨sub_eq_zero.mp a,add_left_cancel s⟩
  · rw [sub_eq_zero.mp b, add_comm A' B'] at s
    exact Or.inr ⟨sub_eq_zero.mp b,add_left_cancel s⟩

theorem same_profile (A A' B' : R) (s : A+A=A'+B') (p : A*A=A'*B') :
    A=A' ∧ A=B' := by
  rcases pair _ _ _ _ s p with h | h
  · exact h
  · exact And.symm h

theorem recover_half (A B V W V' W' : R) (ab : A ≠ B)
    (s : V+W = V'+W') (q : A*W+B*V=A*W'+B*V') :
    V=V' ∧ W=W' := by
  have h : (A-B)*(W-W')=0 := by
    calc
      _ = (A*W+B*V)-(A*W'+B*V') - B*((V+W)-(V'+W')) := by ring
      _ = 0 := by rw [s,q]; ring
  have w := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ab))
  rw [w] at s
  exact ⟨add_right_cancel s,w⟩

theorem tail_cancel (P F G : R[X]) (H : ℕ) (big : H<P.natDegree)
    (obs : ∀ i, H < i → (P*F).coeff i = (P*G).coeff i) : F=G := by
  by_contra ne
  have pn : P ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at big
    omega
  have fn := sub_ne_zero.mpr ne
  have pf := mul_ne_zero pn fn
  have gt : H < (P*(F-G)).natDegree := by
    rw [natDegree_mul pn fn]
    omega
  apply leadingCoeff_ne_zero.mpr pf
  rw [leadingCoeff]
  generalize eh : (P*(F-G)).natDegree = j at *
  rw [mul_sub,coeff_sub,obs j gt,sub_self]

theorem recover_sum (D U V U' V' : R[X]) (e : ℕ) (he : 0<e) (ne : D≠0)
    (obs : ∀ k, D.natDegree < k →
      (X^e*(D*U+D*V)).coeff k = (X^e*(D*U'+D*V')).coeff k) :
    U+V=U'+V' := by
  apply tail_cancel (X^e*D) _ _ D.natDegree
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ne,natDegree_pow,natDegree_X]
    omega
  · intro i hi
    rw [mul_assoc, mul_assoc (X^e) D (U'+V'), mul_add D U V,mul_add D U' V']
    exact obs i hi

theorem half_product (F G F' G' : R) (e : R) (ne : e≠0)
    (obs : e*((F-1)*(G-1))=e*((F'-1)*(G'-1))) (s : F+G=F'+G') :
    F=F' ∧ G=G' ∨ F=G' ∧ G=F' := by
  apply pair _ _ _ _ s
  have a := mul_left_cancel₀ ne obs
  calc
    _ = (F-1)*(G-1)+(F+G)-1 := by ring
    _ = _ := by rw [a,s]; ring

end
end BalancedDepth

#print axioms BalancedDepth.pair
#print axioms BalancedDepth.same_profile
#print axioms BalancedDepth.recover_half
#print axioms BalancedDepth.tail_cancel
#print axioms BalancedDepth.recover_sum
#print axioms BalancedDepth.half_product
