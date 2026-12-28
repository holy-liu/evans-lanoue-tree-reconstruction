import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic parts of terminal tagging and spine recovery. -/
open Finset
namespace Spine

/-- The two loss contrasts separate two distinct stems on one total-loss
    fiber, for stars with more than two leaves. Here M_i is the discrepancy
    in the residual history coefficient multiplied by the stem. -/
theorem split_two (d U s t M N : ℝ) (hd : 2 < d) (hst : s ≠ t)
    (h : M+N=0)
    (e : (2*U+(d-2)*s)*M + (2*U+(d-2)*t)*N=0) : M=0 ∧ N=0 := by
  have z : ((d-2)*(s-t))*M=0 := by
    have q : N = -M := by linarith
    rw [q] at e
    linarith
  have nz : (d-2)*(s-t) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hd)) (sub_ne_zero.mpr hst)
  have y := (mul_eq_zero.mp z).resolve_left nz
  exact ⟨y, by linarith⟩

/-- Reflection twice gives a strictly positive multiplier gap, even for
    repeated entries. u and v stand for the two positive exponentials. -/
theorem reflection (u v X Y : ℝ) (hu : 0 < u) (hv : 0 < v)
    (one : X=(u+v)*Y) (two : u*v*Y=(u+v)*X) : X=0 ∧ Y=0 := by
  have nz : u^2+u*v+v^2 ≠ 0 :=
    ne_of_gt (add_pos (add_pos (sq_pos_of_pos hu) (mul_pos hu hv)) (sq_pos_of_pos hv))
  rw [one] at two
  have zz : (u^2+u*v+v^2)*Y=0 := by linarith
  have e := (mul_eq_zero.mp zz).resolve_left nz
  exact ⟨by rw [one,e,mul_zero],e⟩

/-- Tag subtraction for products up to order three. The e_i are the
    coefficients of the full inventory, y_i those of its complement.
    The selected inventory has coefficients a,b,c. -/
theorem third_tag {R : Type} [CommRing R] (a b c y₁ y₂ y₃ e₁ e₂ e₃ : R)
    (f : e₁=a+y₁) (g : e₂=b+a*y₁+y₂) (h : e₃=c+b*y₁+a*y₂+y₃) :
    c=e₃-e₂*y₁+e₁*(y₁^2-y₂)-y₁^3+2*y₁*y₂-y₃ := by
  rw [f,g,h]
  ring

/-- Regroup the directed products of the two spine polynomials by
    their unordered pairs. -/
theorem oriented_product {ι R : Type} [CommRing R] (I : Finset ι)
    (left right : ι → R) :
    2 * ((∑ i ∈ I, left i) * ∑ j ∈ I, right j) =
      ∑ i ∈ I, ∑ j ∈ I, (left i * right j + left j * right i) := by
  simp only [sum_add_distrib, two_mul, sum_mul_sum]
  congr 1
  rw [sum_comm]

/-- The two endpoint polynomials are recovered up to a common reversal. -/
theorem recover {R : Type} [CommRing R] [IsDomain R]
    (a b c d f known : R) (hf : f ≠ 0)
    (h : known + f*(a+b) = known + f*(c+d)) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have s : a+b=c+d := mul_left_cancel₀ hf (add_left_cancel h)
  have z : (a-c)*(a-d) = 0 := by
    calc
      _ = a*a - a*(c+d) + c*d := by ring
      _ = 0 := by rw [← s, ← hp]; ring
  rcases mul_eq_zero.mp z with r|r
  · have t := sub_eq_zero.mp r
    rw [t] at s
    exact .inl ⟨t, add_left_cancel s⟩
  · have t := sub_eq_zero.mp r
    rw [t, add_comm c d] at s
    exact .inr ⟨t, add_left_cancel s⟩

end Spine
#print axioms Spine.split_two
#print axioms Spine.reflection
#print axioms Spine.third_tag
#print axioms Spine.oriented_product
#print axioms Spine.recover

