import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A monic normalized branch transform of prime leaf count has an
irreducible specialization. One irreducible whole branch suffices
in any factor comparison with the same degree bound. -/
open Polynomial
namespace PrimeArms
noncomputable section
abbrev Branch := ℚ[X][X]
def atOne : ℚ[X] →+* ℚ := evalRingHom 1

def Shape (p : ℕ) (A : Branch) : Prop :=
  A.Monic ∧ A.map atOne * (X-1) = X^p-1

theorem specialize {p : ℕ} [Fact p.Prime] {A : Branch} (h : Shape p A) :
    A.map atOne = cyclotomic p ℚ := by
  have ne : (X : ℚ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℚ)
  exact mul_right_cancel₀ ne (h.2.trans (cyclotomic_prime_mul_X_sub_one ℚ p).symm)

theorem branch_irred {p : ℕ} [hp : Fact p.Prime] {A : Branch} (h : Shape p A) :
    Irreducible A := by
  apply Monic.irreducible_of_irreducible_map atOne A h.1
  rw [specialize h]
  exact cyclotomic.irreducible_rat hp.out.pos

theorem single_dvd {p : ℕ} [Fact p.Prime] {A B : Branch}
    (a : Shape p A) (b : Shape p B) (d : A ∣ B) : B = A := by
  apply eq_of_monic_of_dvd_of_natDegree_le a.1 b.1 d
  rw [← b.1.natDegree_map atOne, ← a.1.natDegree_map atOne, specialize a, specialize b]

theorem paired {p : ℕ} [Fact p.Prime] {A B C D : Branch}
    (a : Shape p A) (c : Shape p C) (d : Shape p D) (e : A*B=C*D) :
    (A=C ∧ B=D) ∨ (A=D ∧ B=C) := by
  have dv : A ∣ C*D := e ▸ (dvd_mul_right A B)
  rcases (branch_irred a).prime.dvd_or_dvd dv with u | u
  · have ac := single_dvd a c u
    rw [ac] at e
    exact Or.inl ⟨ac.symm,mul_left_cancel₀ a.1.ne_zero e⟩
  · have ad := single_dvd a d u
    rw [ad,mul_comm C] at e
    exact Or.inr ⟨ad.symm,mul_left_cancel₀ a.1.ne_zero e⟩

theorem find_arm {ι : Type} {s : Finset ι} (P : ι → Branch) (A : Branch)
    (irr : Irreducible A) (ma : A.Monic) (mon : ∀ i ∈ s, (P i).Monic)
    (deg : ∀ i ∈ s, (P i).natDegree ≤ A.natDegree)
    (div : A ∣ ∏ i ∈ s, P i) : ∃ i ∈ s, P i = A := by
  obtain ⟨i,hi,h⟩ := (irr.prime.dvd_finsetProd_iff P).mp div
  exact ⟨i,hi,eq_of_monic_of_dvd_of_natDegree_le ma (mon i hi) h (deg i hi)⟩

end
end PrimeArms

#print axioms PrimeArms.specialize
#print axioms PrimeArms.branch_irred
#print axioms PrimeArms.single_dvd
#print axioms PrimeArms.paired
#print axioms PrimeArms.find_arm
