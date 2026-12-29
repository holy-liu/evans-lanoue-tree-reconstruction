import RootBranch
import Mathlib.Tactic.LinearCombination

/-! Last and penultimate class coefficients. Normalization at Y=1
eliminates the remaining degree-zero ambiguity. -/
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B U V : P} {m : ℕ}

theorem by_constant {L : P} (l : L.natDegree≤0) (e : L.eval 1=0) : L=0 := by
  have y := eq_C_of_natDegree_eq_zero (p:=L) (Nat.eq_zero_of_le_zero l)
  rw [y,eval_C] at e
  rw [y,e,map_zero]

theorem positive_difference (z : A.eval 1=B.eval 1) (x : A≠B) :
    0<(A-B).natDegree := by
  by_contra! l
  exact x (sub_eq_zero.mp (by_constant l (by rw [eval_sub,z,sub_self])))

theorem penultimate_unique (pos : 0<m) (h : m+m≤B.natDegree)
    (x : (A-B).natDegree≤m) (z : (U*B-V*A).natDegree≤m)
    (e : A.eval 1=B.eval 1) (f : U.eval 1=V.eval 1) (r : V.natDegree=m) :
    A=B := by
  have np : B≠0 := by intro j;rw [j,natDegree_zero] at h;omega
  have vp : V≠0 := by intro j;rw [j,natDegree_zero] at r;omega
  have a : U=V := by
    by_contra l
    have d : ((U-V)*B).natDegree≤m+m := by
      rw [show (U-V)*B=U*B-V*A+V*(A-B) by ring]
      exact (natDegree_add_le _ _).trans (max_le (z.trans (Nat.le_add_right _ _))
        (natDegree_mul_le.trans (Nat.add_le_add r.le x)))
    rw [natDegree_mul (sub_ne_zero.mpr l) np] at d
    have := positive_difference f l
    omega
  rw [a,← mul_sub] at z
  by_contra y
  have g := positive_difference e.symm (Ne.symm y)
  rw [natDegree_mul vp (sub_ne_zero.mpr (Ne.symm y)),r] at z
  omega

theorem degree_times_nat {a : ℕ} (z : 0<a) (H : P) : ((a:P)*H).natDegree=H.natDegree := by
  by_cases e : H=0
  · simp [e]
  rw [natDegree_mul (show (a:P)≠0 by exact_mod_cast z.ne') e]
  simp


end
end Splits

#print axioms Splits.by_constant
#print axioms Splits.positive_difference
#print axioms Splits.penultimate_unique
#print axioms Splits.degree_times_nat

