import Mathlib.Algebra.Polynomial.Derivative
import DerivativeRows

/-! The outer variable records the number of removed arms. All
coefficient polynomials are in P. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def armFactor (d : Lengths α) (A : Finset α) : P[X] :=
  Polynomial.C (d A:P)*X+Polynomial.C (F A d)

def armPoly (d : Lengths α) (I : Finset (Finset α)) : P[X] :=
  ∏ A ∈ I,armFactor d A

def sweep (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) :=
  Polynomial.C (F (rest s I) d)*armPoly d I

theorem arm_coeff (d : Lengths α) (I : Finset (Finset α)) (j : ℕ) :
    (armPoly d I).coeff j=
      ∑ J ∈ I.powersetCard j,(cost d J:P)*∏ T ∈ I\J,F T d := by
  rw [armPoly]
  unfold armFactor
  erw [Finset.prod_add (fun A => Polynomial.C (d A:P)*X) (fun A => Polynomial.C (F A d)) I,finsetSum_coeff,← sum_sizes]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,← Nat.cast_prod,
      coeff_mul_C,coeff_C_mul_X_pow]
  simp [cost,eq_comm,ite_mul]

theorem arm_zero (d : Lengths α) (I : Finset (Finset α)) :
    (armPoly d I).coeff 0=∏ T ∈ I,F T d := by
  simp [arm_coeff,cost]

theorem arm_last (d : Lengths α) (I : Finset (Finset α)) :
    (armPoly d I).coeff I.card=(cost d I:P) := by
  simp [arm_coeff]

theorem arm_penultimate (d : Lengths α) (h : I.Nonempty) :
    (armPoly d I).coeff (I.card-1)=oneAt I d := by
  rw [arm_coeff,omit_one I h,oneAt]
  exact sum_congr rfl fun C hC => by rw [sdiff_erase hC];simp

theorem Plot.two_rest (p : Plot s W d m) (sub : I ⊆ arms s d) (a : J ⊆ I) :
    F (rest s J) d=F (rest s I) d*∏ T ∈ I\J,F T d := by
  have v : (∏ T ∈ J,F T d)≠0 := prod_ne_zero_iff.mpr (fun _ _ => F_nz _ _)
  apply mul_right_cancel₀ v
  rw [← p.factor_out (a.trans sub),mul_assoc,prod_sdiff a,← p.factor_out sub]

theorem Plot.sweep_coeff (p : Plot s W d m) (sub : I ⊆ arms s d) (j : ℕ) :
    (sweep s d I).coeff j=rootedAt s d I j := by
  rw [sweep,coeff_C_mul,arm_coeff,mul_sum,rootedAt]
  refine sum_congr rfl fun J hJ => ?_
  rw [p.two_rest sub (mem_powersetCard.mp hJ).1,mul_left_comm]

theorem Plot.sweep_zero (p : Plot s W d m) (sub : I ⊆ arms s d) :
    (sweep s d I).coeff 0=F s d := by
  rw [sweep,coeff_C_mul,arm_zero,← p.factor_out sub]

theorem arm_step (d : Lengths α) (a : A ∈ I) :
    armPoly d I=armFactor d A*armPoly d (I.erase A) := (mul_prod_erase I _ a).symm

theorem rest_erase (s : Finset α) (I : Finset (Finset α)) (h : A ∈ I) :
    rest (s\A) (I.erase A)=rest s I := by
  have z := rest_union s {A} (I.erase A)
  rw [singleton_union,insert_erase h,show rest s {A}=s\A by simp [rest,gather]] at z
  exact z.symm

theorem sweep_step (h : A ∈ I) (s : Finset α) (d : Lengths α) :
    sweep s d I=armFactor d A*sweep (s\A) d (I.erase A) := by
  rw [sweep,sweep,rest_erase _ _ h,arm_step d h]
  ring

theorem step_derivative (d : Lengths α) (I : Finset (Finset α)) :
    derivative (armPoly d I)=
      ∑ A ∈ I,armPoly d (I.erase A)*Polynomial.C (d A:P) := by
  simp only [armPoly,derivative_prod_finset,armFactor,derivative_add,derivative_C,
    derivative_mul,derivative_X,zero_mul,zero_add,mul_one,add_zero]

def responsePoly (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  ∑ A ∈ byStem s d m a,Polynomial.C (d A:P)*sweep (s\A) d ((big s d m).erase A)

theorem response_identity (s : Finset α) (d : Lengths α) (m a : ℕ) :
    sweep s d (big s d m)*derivative (armPoly d (byStem s d m a))=
      responsePoly s d m a*armPoly d (byStem s d m a) := by
  rw [step_derivative,responsePoly,mul_sum,sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [sweep_step ((byStem_sub _ _ _ _) hT),arm_step d hT]
  ring


end
end Splits

#print axioms Splits.arm_coeff
#print axioms Splits.arm_zero
#print axioms Splits.arm_last
#print axioms Splits.arm_penultimate
#print axioms Splits.Plot.two_rest
#print axioms Splits.Plot.sweep_coeff
#print axioms Splits.Plot.sweep_zero
#print axioms Splits.arm_step
#print axioms Splits.rest_erase
#print axioms Splits.sweep_step
#print axioms Splits.step_derivative
#print axioms Splits.response_identity

