import Mathlib.Tactic.LinearCombination
import Jets

/-! Two large arms with common total and distinct stem lengths.
The full tree and one stem-weighted removal suffice, together with
the high rows read from the two distinct stem classes. -/
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {H H' B B' A A' D D' : P} {a b l m n : ℕ}

def pairModel (H B A D : P) := H-B+B*(A*D)-(A+D)
def singleModel (H B A : P) := H-B+B*A-A
def choiceModel (H B A D : P) (a b : ℕ) :=
  (a:P)*singleModel H B A+(b:P)*singleModel H B D

theorem pair_jet (lpos : 0<l) (lm : l≤m)
    (d : (B-B').natDegree≤l) (h : (H-H').natDegree≤l)
    (v : B.eval 1=B'.eval 1) (sa : (A-A').natDegree≤m-l) (sd : (D-D').natDegree≤m-l)
    (p : spec B'=X^l) (q : spec A'=X^m) (r : spec D=X^m) (u : spec A=X^m)
    (c : pairModel H B A D=pairModel H' B' A' D')
    (ib : Agree n B B') (ia : Agree n A A') (id : Agree n D D') :
    jet n B B'=0 ∧ jet n H H'=0 ∧ jet n A A'+jet n D D'=0 := by
  have t := jet_zero c n
  have e : spec (A*D)=X^(m+m) := by
    rw [spec,Polynomial.map_mul,← show spec A=A.map constantCoeff by rfl,
      ← show spec D=D.map constantCoeff by rfl,u,r,pow_add]
  rw [pairModel,pairModel,jet_sub,jet_add,jet_sub,jet_mul ib (ia.mul id),jet_add,jet_mul ia id,
    p,q,r,e] at t
  refine LastTwo.full m l lpos lm _ _ _ ((jet_size _ _ _).trans d)
    ((jet_size _ _ _).trans h) (jet_norm v n)
    ((natDegree_add_le _ _).trans (max_le ((jet_size _ _ n).trans sa)
      ((jet_size _ _ n).trans sd))) ?_
  rw [pow_add (X:K) l m]
  linear_combination t

theorem single_jet (ib : Agree n B B') (ia : Agree n A A')
    (h : jet n H H'=0) (z : jet n B B'=0) :
    jet n (singleModel H B A) (singleModel H' B' A')=(spec B'-1)*jet n A A' := by
  rw [singleModel,singleModel,jet_sub,jet_add,jet_sub,jet_mul ib ia,h,z]
  ring

theorem pair_recover (lpos : 0<l) (lm : l≤m) (ne : a≠b)
    (d : (B-B').natDegree≤l) (h : (H-H').natDegree≤l)
    (v : B.eval 1=B'.eval 1) (sa : (A-A').natDegree≤m-l) (sd : (D-D').natDegree≤m-l)
    (p : spec B'=X^l) (q : spec A'=X^m) (r : spec D=X^m) (u : spec A=X^m)
    (c : pairModel H B A D=pairModel H' B' A' D')
    (f : choiceModel H B A D a b=choiceModel H' B' A' D' a b) :
    B=B' ∧ H=H' ∧ A=A' ∧ D=D' := by
  have z : ∀ n,jet n B B'=0 ∧ jet n H H'=0 ∧ jet n A A'=0 ∧ jet n D D'=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ib : Agree n B B' := fun i g => jet_eq.mp (ih i g).1
      have ia : Agree n A A' := fun i g => jet_eq.mp (ih i g).2.2.1
      have id : Agree n D D' := fun i g => jet_eq.mp (ih i g).2.2.2
      obtain ⟨xb,xh,x⟩ := pair_jet lpos lm d h v sa sd p q r u c ib ia id
      have k := jet_zero f n
      rw [choiceModel,choiceModel,jet_add,jet_scale,jet_scale,single_jet ib ia xh xb,
        single_jet ib id xh xb,p,mul_left_comm (a:K),mul_left_comm (b:K),← mul_add] at k
      have y := (mul_eq_zero.mp k).resolve_left (GlobalSingle.nonzero _ lpos)
      refine ⟨xb,xh,LastTwo.identify (a:ℚ) (b:ℚ) (by exact_mod_cast ne) _ _ x ?_⟩
      simpa using y
  exact ⟨all_jets fun i => (z i).1,all_jets fun i => (z i).2.1,
    all_jets fun i => (z i).2.2.1,all_jets fun i => (z i).2.2.2⟩

end
end Splits

#print axioms Splits.pair_jet
#print axioms Splits.single_jet
#print axioms Splits.pair_recover

