import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A recursive algebraic model for the rooted uniqueness step. The inner
variable is z-1 and the outer variable is 1+x. Edge index n means length n+1.
The coefficient of the central edge is not included in the child tree. -/
open Polynomial
namespace RootBranch
noncomputable section

abbrev K := ℚ[X]
abbrev P := K[X]

structure Normal (F : P) : Prop where
  value : F.eval 1 = 1
  spec : F.map constantCoeff = X^F.natDegree

structure Inside (F : P)  : Prop extends Normal F where
  pos : 0 < F.natDegree
  linear : (F.coeff 0).coeff 1 = 0

def edge (n : ℕ) : K := (1+X)^(n+1)
def stem (n : ℕ) (F : P) : P := 1 + C (edge n)*(F-1)

theorem nz {F : P} (f : Normal F) : F ≠ 0 := by
  intro z
  have a := f.value
  rw [z,eval_zero] at a
  exact zero_ne_one a

theorem reduced_const {F : P} (f : Normal F) (n : ℕ) :
    (F.coeff n).coeff 0 = if n=F.natDegree then 1 else 0 := by
  have h := congrArg (fun p : ℚ[X] => p.coeff n) f.spec
  simpa only [coeff_map,coeff_X_pow,constantCoeff_apply] using h

theorem zero_const {F : P} (f : Normal F) (p : 0<F.natDegree) :
    (F.coeff 0).coeff 0=0 := by
  rw [reduced_const f,if_neg (ne_of_lt p)]

theorem first_mul (p q : K) :
    (p*q).coeff 1 = p.coeff 1*q.coeff 0+p.coeff 0*q.coeff 1 := by
  rw [mul_coeff_one,add_comm]

theorem edge0 (n : ℕ) : (edge n).coeff 0=1 := by
  simp [edge,coeff_zero_eq_eval_zero,eval_pow]

theorem edge1 (n : ℕ) : (edge n).coeff 1=(n:ℚ)+1 := by
  simp [edge,coeff_one_add_X_pow]

theorem edge_ne (n : ℕ) : edge n ≠ 0 := by
  intro e
  have h := edge0 n
  rw [e,coeff_zero] at h
  exact zero_ne_one h

theorem stem_basic {F : P} (f : Inside F) (n : ℕ) :
    Normal (stem n F) ∧ (stem n F).natDegree = F.natDegree := by
  have s : (stem n F).map constantCoeff = X^F.natDegree := by
    simp [stem,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_C,constantCoeff_apply,edge0,f.spec]
  have a : (stem n F).natDegree ≤ F.natDegree := by
    unfold stem
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_one,natDegree_C_mul (edge_ne n)]
    exact max_le (Nat.zero_le _) ((natDegree_sub_le _ _).trans (by simp))
  have b : F.natDegree ≤ (stem n F).natDegree := by
    have c := natDegree_map_le (p:=stem n F) (f:=constantCoeff)
    rw [s,natDegree_pow,natDegree_X] at c
    simpa using c
  have eq := le_antisymm a b
  refine ⟨⟨?_,by rw [eq,s]⟩,eq⟩
  simp [stem,f.value]

theorem stem1 {F : P} (f : Inside F) (n : ℕ) :
    ((stem n F).coeff 0).coeff 1 = -((n:ℚ)+1) := by
  simp only [stem,coeff_add,coeff_C_mul,coeff_sub,coeff_one_zero,first_mul,edge0,
    edge1,zero_const f.toNormal f.pos,f.linear]
  simp

theorem prime_of_normal {F : P} (f : Normal F)
    (pos : 0<F.natDegree) (lin : (F.coeff 0).coeff 1 ≠ 0) : Prime F := by
  apply Irreducible.prime
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero (R:=ℚ))).mpr prime_X)
  · rw [Ideal.mem_span_singleton, X_dvd_iff, leadingCoeff, reduced_const f]
    simp
  · intro n hn
    have h : n<F.natDegree := WithBot.coe_lt_coe.mp (lt_of_lt_of_le hn degree_le_natDegree)
    rw [Ideal.mem_span_singleton, X_dvd_iff,reduced_const f,if_neg (ne_of_lt h)]
  · exact natDegree_pos_iff_degree_pos.mp pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    rintro ⟨p,h⟩
    apply lin
    rw [h,sq,mul_assoc,first_mul]
    simp [mul_coeff_zero]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨p,h⟩
    have u := f.value
    rw [h,eval_mul,eval_C] at u
    exact isUnit_of_dvd_one ⟨_,u.symm⟩

theorem stem_prime {F : P} (f : Inside F) (n : ℕ) : Prime (stem n F) := by
  obtain ⟨h,e⟩ := stem_basic f n
  apply prime_of_normal h
  · rw [e]; exact f.pos
  · rw [stem1 f]
    exact neg_ne_zero.mpr (by positivity)

theorem stem_inj {F G : P} (f : Inside F) (g : Inside G)
    {n m : ℕ} (same : stem n F = stem m G) : n=m ∧ F=G := by
  have eq : -((n:ℚ)+1) = -((m:ℚ)+1) := by
    rw [← stem1 f,← stem1 g,same]
  have nm : n=m := Nat.cast_injective (R:=ℚ) (add_right_cancel (neg_inj.mp eq))
  subst m
  unfold stem at same
  have e := mul_left_cancel₀ (C_ne_zero.mpr (edge_ne n)) (add_left_cancel same)
  exact ⟨rfl, sub_left_inj.mp e⟩

end
end RootBranch
#print axioms RootBranch.first_mul
#print axioms RootBranch.edge0
#print axioms RootBranch.edge1
#print axioms RootBranch.stem_basic
#print axioms RootBranch.stem1
#print axioms RootBranch.prime_of_normal
#print axioms RootBranch.stem_prime
#print axioms RootBranch.stem_inj

