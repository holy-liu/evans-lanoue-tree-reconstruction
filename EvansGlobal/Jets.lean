import SwapLift

/-! Differences at one order in the length variable. They are
polynomials in the subset variable. -/
open Polynomial Polynomial.Bivariate RootBranch
namespace Splits
noncomputable section
variable {A B D E : P} {n m : ℕ}

def jet (n : ℕ) (A B : P) : K := (swap A).coeff n-(swap B).coeff n
def Agree (n : ℕ) (A B : P) := ∀ i<n,(swap A).coeff i=(swap B).coeff i
def spec (A : P) : K := A.map constantCoeff

theorem jet_zero (e : A=B) (n : ℕ) : jet n A B=0 := by rw [jet,e,sub_self]
theorem jet_eq : jet n A B=0 ↔ (swap A).coeff n=(swap B).coeff n := sub_eq_zero

theorem jet_add (n : ℕ) (A B D E : P) :
    jet n (A+D) (B+E)=jet n A B+jet n D E := by
  simp only [jet,map_add,coeff_add];ring

theorem jet_sub (n : ℕ) (A B D E : P) :
    jet n (A-D) (B-E)=jet n A B-jet n D E := by
  simp only [jet,map_sub,coeff_sub];ring

theorem jet_scale (a n : ℕ) (A B : P) :
    jet n (a*A) (a*B)=(a:K)*jet n A B := by
  simp only [jet,map_mul,map_natCast,mul_sub]
  rw [← map_natCast (Polynomial.C (R:=K)) a,coeff_C_mul,coeff_C_mul]

theorem jet_size (A B : P) (n : ℕ) : (jet n A B).natDegree≤(A-B).natDegree := by
  rw [jet,← coeff_sub,← map_sub]
  exact degree_swap _ _

theorem jet_norm (e : A.eval 1=B.eval 1) (n : ℕ) : (jet n A B).eval 1=0 := by
  rw [jet,eval_sub,eval_swap,eval_swap,e,sub_self]

theorem jet_mul (h : Agree n A B) (j : Agree n D E) :
    jet n (A*D) (B*E)=jet n A B*spec D+jet n D E*spec B := by
  rw [jet,map_mul,map_mul,← coeff_sub,GlobalLift.first_difference _ _ _ _ n h j,
    swap_zero,swap_zero]
  rfl

theorem Agree.below (h : Agree n A B) (l : m≤n) : Agree m A B :=
  fun i r => h i (r.trans_le l)

theorem Agree.mul (h : Agree n A B) (j : Agree n D E) : Agree n (A*D) (B*E) := by
  intro i q
  rw [← jet_eq,jet_mul (h.below q.le) (j.below q.le),jet_eq.mpr (h i q),jet_eq.mpr (j i q)]
  ring

theorem Agree.scale (h : Agree n A B) (a : ℕ) : Agree n (a*A) (a*B) := by
  intro i q
  rw [← jet_eq,jet_scale,jet_eq.mpr (h i q),mul_zero]

theorem Agree.add (h : Agree n A B) (j : Agree n D E) : Agree n (A+D) (B+E) := by
  intro i q
  rw [← jet_eq,jet_add,jet_eq.mpr (h i q),jet_eq.mpr (j i q),add_zero]

theorem all_jets (h : ∀ n,jet n A B=0) : A=B :=
  swap.injective (Polynomial.ext fun n => jet_eq.mp (h n))

end
end Splits

#print axioms Splits.jet_zero
#print axioms Splits.jet_eq
#print axioms Splits.jet_add
#print axioms Splits.jet_sub
#print axioms Splits.jet_scale
#print axioms Splits.jet_size
#print axioms Splits.jet_norm
#print axioms Splits.jet_mul
#print axioms Splits.Agree.below
#print axioms Splits.Agree.mul
#print axioms Splits.Agree.scale
#print axioms Splits.Agree.add
#print axioms Splits.all_jets

