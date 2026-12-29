import SquareFreeRows

/-! Prime support of positive subset degree together with one
leading coefficient determines an arm polynomial. -/
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B D q p : P} {m : ℕ}

theorem scaled_divides (n : A≠0) (h : ∀ p : P,0<p.natDegree → ¬p*p ∣ A)
    (e : ∀ p : P,Prime p → 0<p.natDegree → p ∣ A → p ∣ B) :
    A ∣ C A.leadingCoeff*B := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n rfl).elim
  | h₂ _ u => exact u.dvd
  | h₃ D p d pp ih =>
      have k := ih d (fun u g x => h u g (dvd_mul_of_dvd_right x _))
        (fun u v w x => e u v w (dvd_mul_of_dvd_right x _))
      rw [leadingCoeff_mul,map_mul,mul_assoc]
      by_cases z : p.natDegree=0
      · have a : C p.leadingCoeff=p := by rw [leadingCoeff,z,← eq_C_of_natDegree_eq_zero z]
        rw [a]
        exact mul_dvd_mul_left _ k
      have pos := Nat.pos_of_ne_zero z
      have v := e p pp pos (dvd_mul_right p D)
      have t : ¬p ∣ D := fun g => h p pos (mul_dvd_mul_left _ g)
      obtain ⟨y,hy⟩ := k
      have r : p ∣ D*y := hy ▸ dvd_mul_of_dvd_right v _
      have w := (pp.dvd_or_dvd r).resolve_left t
      apply dvd_mul_of_dvd_right
      rw [hy,mul_comm p]
      exact mul_dvd_mul_left _ w

theorem SimpleAt.rigid (x : SimpleAt A m) (y : SimpleAt B m)
    (lc : A.leadingCoeff=B.leadingCoeff)
    (e : ∀ p : P,Prime p → 0<p.natDegree → p ∣ A → p ∣ B) : A=B := by
  have d := scaled_divides x.nz (fun _ h => x.simple h) e
  by_contra z
  have g : A ∣ C A.leadingCoeff*(A-B) := by
    rw [mul_sub];exact dvd_sub (dvd_mul_left _ _) d
  have c := leadingCoeff_ne_zero.mpr x.nz
  have n := sub_ne_zero.mpr z
  have v := natDegree_le_of_dvd g (mul_ne_zero (C_ne_zero.mpr c) n)
  rw [natDegree_C_mul c] at v
  have w : A.degree=B.degree := by
    rw [degree_eq_natDegree x.nz,degree_eq_natDegree y.nz,x.deg,y.deg]
  have l := degree_sub_lt_left w x.nz lc
  rw [degree_eq_natDegree n,degree_eq_natDegree x.nz] at l
  exact (not_lt_of_ge v) (by exact_mod_cast l)

end
end Splits

#print axioms Splits.scaled_divides
#print axioms Splits.SimpleAt.rigid

