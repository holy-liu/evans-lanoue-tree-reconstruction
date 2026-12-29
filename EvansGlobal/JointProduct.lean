import BalancedDepth
import Mathlib.Tactic.LinearCombination

/-! Algebra for (23)–(27). The coefficient ring may contain any edge-length
monomials. In the last section the polynomial variable counts selected leaves. -/
open Polynomial
namespace JointProduct
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- Subtraction of the downward cuts in the two observations in (24). -/
theorem second_cut (t X Y J u v : R)
    (first : u = t * ((Y+t*J)+(X+t*J))) (full : v=X+Y) :
    u - t*v = 2*t^2*J := by
  rw [first,full]
  ring

theorem recover_small (A B A' B' e : R) (ep : e ≠ 0)
    (s : A+B=A'+B') (j : e*(A*B)=e*(A'*B')) :
    (A=A' ∧ B=B') ∨ (A=B' ∧ B=A') :=
  BalancedDepth.pair _ _ _ _ s (mul_left_cancel₀ ep j)

/-- Label the small depth polynomials by the two distinct large depth profiles. -/
theorem label (a b d f d' f' : R) (ab : a≠b)
    (s : d+f=d'+f') (m : d*b+f*a=d'*b+f'*a) :
    d=d' ∧ f=f' := by
  apply BalancedDepth.recover_half a b _ _ _ _ ab s
  calc
    _ = d*b+f*a := by ring
    _ = _ := m
    _ = _ := by ring

theorem equal_mark (a b d f u : R) (ab : a≠b)
    (hn : u≠0) (h : a=d+u) (k : b=f+u) : d*b≠f*a := by
  intro e
  have z : (d-f)*u=0 := by
    calc
      _ = d*b - f*a := by rw [h,k]; ring
      _ = 0 := sub_eq_zero.mpr e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hn)
  exact ab (by rw [h,k,eq])

/-- Two independent marked aggregate laws identify each exterior. -/
theorem split_exteriors (c f t v w v' w' : R) (cf : c≠f) (tn : t≠0)
    (s : v+w=v'+w')
    (m : t*c*v+t*f*w=t*c*v'+t*f*w') : v=v' ∧ w=w' := by
  apply BalancedDepth.recover_half f c _ _ _ _ (Ne.symm cf) s
  apply mul_left_cancel₀ tn
  calc
    _ = t*c*v+t*f*w := by ring
    _ = _ := m
    _ = _ := by ring

/-- Assignment by any score (stem specialization or a low coefficient).
The product of the full halves and a *single sum* determine the result. -/
theorem scored {ι : Type*} (score : R → ι) (A B A' B' X Y : R)
    (xn : X≠0) (yn : Y≠0)
    (full : A*B=A'*B') (outside : X*B+Y*A = X*B'+Y*A')
    (tag : score (X*B) ≠ score (Y*A')) : A=A' ∧ B=B' := by
  have m : (X*B)*(Y*A)=(X*B')*(Y*A') := by
    calc
      _ = X*Y*(A*B) := by ring
      _ = _ := by rw [full]
      _ = _ := by ring
  rcases BalancedDepth.pair _ _ _ _ outside m with h|h
  · exact ⟨mul_left_cancel₀ yn h.2, mul_left_cancel₀ xn h.1⟩
  · exact (tag (congrArg score h.1)).elim

/-- The one-branch case in (23). -/
theorem one (A B A' B' X e : R) (bn : B ≠ 0) (xn : X ≠ 0) (en : e ≠ 0)
    (full : A*B=A'*B') (outside : e*(X*B)=e*(X*B')) : A=A' ∧ B=B' := by
  have b := mul_left_cancel₀ xn (mul_left_cancel₀ en outside)
  rw [← b] at full
  exact ⟨mul_right_cancel₀ bn full,b⟩

def position (A B H : R[X]) (l r : R) := C l * A + C r * B + H

omit [IsDomain R] in
theorem vary (A B H : R[X]) (a b l r l' r' : R)
    (dep : l*a+r*b=l'*a+r'*b) :
    C b*(position A B H l r - position A B H l' r') =
      C (l-l') * (C b*A-C a*B) := by
  have h : C l*C a+C r*C b=C l'*C a+C r'*C b := by
    simpa only [map_add,map_mul] using congrArg (C : R →+* R[X]) dep
  unfold position
  rw [map_sub]
  linear_combination B * h

/-- The two attachment positions in isomorphic unrooted halves need not be
identified geometrically. It suffices to compare one common high coefficient. -/
theorem two_positions (A B H : R[X]) (a b l r u v l' r' u' v' : R)
    (bn : b≠0) (first : l*a+r*b=l'*a+r'*b) (second : u*a+v*b=u'*a+v'*b)
    (prod : position A B H l r * position A B H u v =
       position A B H l' r' * position A B H u' v')
    (h : ℕ) (c : R) (cn : c≠0)
    (top : (position A B H u v).coeff h = c)
    (top' : (position A B H l' r').coeff h = c) :
    (position A B H l r=position A B H l' r' ∧
       position A B H u v=position A B H u' v') ∨
    (position A B H l r=position A B H u' v' ∧
       position A B H u v=position A B H l' r') := by
  apply BalancedDepth.pair _ _ _ _ _ prod
  have f := vary A B H _ _ _ _ _ _ first
  have g := vary A B H _ _ _ _ _ _ second
  have n : (C b : R[X]) ≠ 0 := by simpa using bn
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ n
  rw [mul_zero]
  rw [show position A B H l r + position A B H u v -
          (position A B H l' r' + position A B H u' v') =
          (position A B H l r - position A B H l' r') +
          (position A B H u v - position A B H u' v') by ring,
      mul_add, f,g, ← add_mul]
  by_cases z : C b*A-C a*B=0
  · rw [z,mul_zero]
  have hh : (C (l-l') * position A B H u v +
       C (u-u') * position A B H l' r') * (C b*A-C a*B) = 0 := by
    calc
      _ = (C (l-l')*(C b*A-C a*B)) * position A B H u v +
          (C (u-u')*(C b*A-C a*B)) * position A B H l' r' := by ring
      _ = C b*(position A B H l r * position A B H u v -
          position A B H l' r' * position A B H u' v') := by rw [← f,← g]; ring
      _ = 0 := by rw [prod,sub_self,mul_zero]
  have he := congrArg (fun p : R[X] => p.coeff h) ((mul_eq_zero.mp hh).resolve_right z)
  simp only [coeff_add,coeff_C_mul,top,top',coeff_zero,← add_mul] at he
  rw [← map_add,(mul_eq_zero.mp he).resolve_right cn, map_zero, zero_mul]

end
end JointProduct

#print axioms JointProduct.second_cut
#print axioms JointProduct.recover_small
#print axioms JointProduct.label
#print axioms JointProduct.equal_mark
#print axioms JointProduct.split_exteriors
#print axioms JointProduct.scored
#print axioms JointProduct.one
#print axioms JointProduct.vary
#print axioms JointProduct.two_positions
