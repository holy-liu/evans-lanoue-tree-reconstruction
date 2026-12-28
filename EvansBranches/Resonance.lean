import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Algebra for the two different cherries with proportional terminal signals.
The ring in the reciprocal calculation is intended to be the finite sums
of real powers in a formal variable z. The homomorphism evaluates at one.
-/
namespace Resonance

/-- Correct a two-tag coefficient from its complement. -/
theorem complement {R : Type} [CommRing R] (a b c d e : R)
    (h : e=b+a*c+d) :
    b = e-(a+c)*c+(c^2-2*d)+d := by
  rw [h]
  ring

/-- The ambiguous part of the corrected tags is a single square.
    Here u and v are the two errors in the counts of omitted cherries,
    and a,b,c correspond to pendant marks p, p+h and p+2h. -/
theorem square_error (a b c u v : ℝ) (h : 2*u+v=0) :
    u*(a^2-a*c) + v*(a*b-(a*c+b^2)/2) = u*(a-b)^2 := by
  have hv : v = -2*u := by linarith
  rw [hv]
  ring

section
variable {R : Type} [CommRing R]

/-- Subtract products using the antisymmetric loss equation. -/
theorem eliminate (C D C' D' e : R) (h : 4*(C-C')+(1+e)*(D-D')=0) :
    (1+e)*(C*D-C'*D') = ((1+e)*D-4*C')*(C-C') := by
  calc
    _ = ((1+e)*D-4*C')*(C-C') + C'*(4*(C-C')+(1+e)*(D-D')) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

variable [IsDomain R]

/-- Two reciprocal equations force the first error to vanish if the
    multiplier on the left is nonzero at one and the right vanishes. -/
theorem reciprocal (ev : R →+* ℝ) (k l r s x y : R)
    (h : k*x=r*y) (g : l*y=s*x)
    (hk : ev k ≠ 0) (hl : ev l ≠ 0) (hr : ev r = 0) :
    x = 0 := by
  have q : (k*l-r*s)*x = 0 := by
    calc
      _ = l*(k*x) - r*(s*x) := by ring
      _ = 0 := by rw [h, ← g]; ring
  have ne : k*l-r*s ≠ 0 := by
    intro e
    have z := congrArg ev e
    simp only [map_sub, map_mul, hr, zero_mul, sub_zero, map_zero] at z
    exact (mul_ne_zero hk hl) z
  exact (mul_eq_zero.mp q).resolve_left ne

/-- The full scalar system for the ambiguous caterpillar ends. A bar
    denotes evaluation at z inverse. The two product errors are the
    contributions of the reflected pair distances. -/
theorem resolve (ev : R →+* ℝ) (C D C' D' Cb Db Cb' Db' e eb I Ib : R)
    (n : ℝ) (hn : n ≠ 0)
    (he : ev e=1) (heb : ev eb=1)
    (hd : ev D=n) (hc : ev C'=n) (hdb : ev Db=n) (hcb : ev Cb'=n)
    (h : 4*(C-C')+(1+e)*(D-D')=0)
    (hb : 4*(Cb-Cb')+(1+eb)*(Db-Db')=0)
    (g : C*D-C'*D' = -2*I*(1-e^2)^2*(Cb-Cb'))
    (gb : Cb*Db-Cb'*Db' = -2*Ib*(1-eb^2)^2*(C-C')) :
    C=C' ∧ D=D' := by
  have m := eliminate C D C' D' e h
  have mb := eliminate Cb Db Cb' Db' eb hb
  rw [g, ← mul_assoc] at m
  rw [gb, ← mul_assoc] at mb
  have eq := reciprocal ev _ _ _ _ _ _ m.symm mb.symm
  have a : ev ((1+e)*D-4*C') ≠ 0 := by
    simp only [map_sub, map_mul, map_add, map_one, map_ofNat, he, hd, hc]
    intro w
    apply hn
    linarith
  have b : ev ((1+eb)*Db-4*Cb') ≠ 0 := by
    simp only [map_sub, map_mul, map_add, map_one, map_ofNat, heb, hdb, hcb]
    intro w
    apply hn
    linarith
  have ec : C-C'=0 := eq a b (by simp [he])
  rw [ec, mul_zero, zero_add] at h
  have pos : 1+e ≠ 0 := by
    intro z
    have w := congrArg ev z
    rw [map_add, map_one, he, map_zero] at w
    linarith
  exact ⟨sub_eq_zero.mp ec, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos)⟩

/-- Once two independent linear forms are normalized, the sum and
    product at a test vector give two choices. An oriented reference
    test separates them by polarization. -/
theorem orient (x y x' y' a b : R) (ab : a ≠ b)
    (sum : x+y=x'+y') (mixed : a*y+b*x=a*y'+b*x') :
    x=x' ∧ y=y' := by
  have h : (a-b)*(y-y')=0 := by
    calc
      _ = (a*y+b*x)-(a*y'+b*x')-b*((x+y)-(x'+y')) := by ring
      _ = 0 := by rw [sum, mixed, sub_self, sub_self, mul_zero, sub_zero]
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ab))
  rw [ey] at sum
  exact ⟨add_right_cancel sum,ey⟩

end
end Resonance
#print axioms Resonance.complement
#print axioms Resonance.square_error
#print axioms Resonance.eliminate
#print axioms Resonance.reciprocal
#print axioms Resonance.resolve
#print axioms Resonance.orient
