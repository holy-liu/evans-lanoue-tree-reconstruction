import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Polynomial rigidity for two forests built with common allowed factors.
No distinctness of the individual factors or multiplicity bound is assumed. -/
open Polynomial Finset
namespace DegreeRigidity
noncomputable section

def Clears (D P : ℝ[X]) : Prop := ∃ A : ℝ[X], D * derivative P = A * P

theorem factor {D B : ℝ[X]} (h : B ∣ D) : Clears D B := by
  obtain ⟨t,e⟩ := h
  refine ⟨t * derivative B,?_⟩
  rw [e]
  ring

theorem one (D : ℝ[X]) : Clears D 1 :=
  ⟨0,by simp⟩

theorem multiply {D P Q : ℝ[X]} (p : Clears D P) (q : Clears D Q) :
    Clears D (P*Q) := by
  obtain ⟨A,a⟩ := p
  obtain ⟨B,b⟩ := q
  refine ⟨A+B,?_⟩
  rw [derivative_mul]
  calc
    _ = (D * derivative P) * Q + (D * derivative Q) * P := by ring
    _ = _ := by rw [a,b]; ring

theorem power {D B : ℝ[X]} (h : Clears D B) (k : ℕ) : Clears D (B^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one D
  | succ k ih => rw [pow_succ]; exact multiply ih h

theorem forest {ι : Type} (S : Finset ι) (B : ι → ℝ[X]) (k : ι → ℕ)
    (D : ℝ[X]) (h : ∀ i ∈ S, B i ∣ D) :
    Clears D (∏ i ∈ S, (B i)^(k i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact one D
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact multiply (power (factor (h i (by simp))) _)
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem cross_degree (H Q : ℝ[X]) (n m : ℕ) (hm : 0<m)
    (q : Q.natDegree = n) (h : H.natDegree ≤ m) (mn : m<n) :
    (derivative H*Q-H*derivative Q).natDegree ≤ m+n-1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [q,natDegree_derivative]
    omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_derivative,q]
    omega

/-- A nonzero lower degree perturbation cannot have zero Wronskian
against the original polynomial. Leading coefficients suffice. -/
theorem no_perturbation (H Q : ℝ[X]) (q : Q ≠ 0)
    (lt : H.natDegree < Q.natDegree)
    (cross : derivative H * Q - H * derivative Q = 0) : H = 0 := by
  by_contra h
  have c := congrArg leadingCoeff (sub_eq_zero.mp cross)
  simp only [leadingCoeff_mul,leadingCoeff_derivative] at c
  have a : (H.natDegree : ℝ) = (Q.natDegree : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr h)
      (leadingCoeff_ne_zero.mpr q))
    calc
      _ = (H.leadingCoeff * H.natDegree) * Q.leadingCoeff := by ring
      _ = _ := by rw [c]; ring
  exact (ne_of_lt lt) (Nat.cast_injective a)

/-- All multiplicities can be arbitrary. A common denominator of
degree at most n-m and agreement above degree m force equality. -/
theorem rigidity (D P Q : ℝ[X]) (n m : ℕ)
    (d : D ≠ 0) (p : P ≠ 0) (q : Q ≠ 0)
    (dp : Clears D P) (dq : Clears D Q)
    (pn : P.natDegree = n) (qn : Q.natDegree = n)
    (hm : 0<m) (mn : m<n) (small : (P-Q).natDegree ≤ m)
    (cap : D.natDegree + m ≤ n) : P=Q := by
  obtain ⟨A,a⟩ := dp
  obtain ⟨B,b⟩ := dq
  let W := derivative (P-Q)*Q - (P-Q)*derivative Q
  have e : D * W = (A-B) * (P*Q) := by
    dsimp [W]
    rw [map_sub]
    calc
      _ = (D*derivative P)*Q - (D*derivative Q)*P := by ring
      _ = _ := by rw [a,b]; ring
  have h : W=0 := by
    by_contra w
    have g : A-B ≠ 0 := by
      intro z
      rw [z,zero_mul] at e
      exact (mul_ne_zero d w) e
    have equal := congrArg natDegree e
    rw [natDegree_mul d w, natDegree_mul g (mul_ne_zero p q),
      natDegree_mul p q,pn,qn] at equal
    have bound : W.natDegree ≤ m+n-1 := cross_degree _ Q n m hm qn small mn
    omega
  exact sub_eq_zero.mp (no_perturbation (P-Q) Q q (by omega) h)

end
end DegreeRigidity
#print axioms DegreeRigidity.factor
#print axioms DegreeRigidity.one
#print axioms DegreeRigidity.multiply
#print axioms DegreeRigidity.power
#print axioms DegreeRigidity.forest
#print axioms DegreeRigidity.cross_degree
#print axioms DegreeRigidity.no_perturbation
#print axioms DegreeRigidity.rigidity
