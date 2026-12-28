import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The adjacent-window decoder. The first and last displayed pendant slots
have weights a and p. All other slots are fixed throughout the proof.
The hidden nonnegative integer counts may even be replaced by real weights.
-/
open Finset
namespace Window
noncomputable section

abbrev Table := ℝ → ℝ → ℝ → ℝ

/-- The coefficient of mark m when the deletion of p incurs the extra cost s. -/
def jump (p s m : ℝ) : ℝ :=
  (if p + s = m then 1 else 0) - (if p = m then 1 else 0)

def row (S : Finset ℝ) (c : Table) (a m p : ℝ) : ℝ :=
  ∑ s ∈ S, c a p s * jump p s m

def short (P S : Finset ℝ) (c : Table) (a m : ℝ) : ℝ :=
  ∑ p ∈ P, row S c a m p

/-- q a y counts y slots after removing the known prefix. The term n is
    invariant under interchanging a and m. -/
def long (P S : Finset ℝ) (c qNoise : Table) (q : ℝ → ℝ → ℝ) (a m y : ℝ) : ℝ :=
  qNoise a m y + ∑ p ∈ P, row S c a m p * (q a y - if p = y then 1 else 0)

theorem residual {P S : Finset ℝ} (c n : Table) (q : ℝ → ℝ → ℝ)
    (a m y : ℝ) (hy : y ∈ P) :
    short P S c a m * q a y - long P S c n q a m y = row S c a m y - n a m y := by
  unfold short long
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' _ _ _, if_pos hy]
  abel

theorem lower {S : Finset ℝ} (c : Table) (a m p : ℝ)
    (hs : ∀ s ∈ S, 0 < s) (h : m < p) : row S c a m p = 0 := by
  refine sum_eq_zero fun s hmem => ?_
  have hn : p + s ≠ m := by linarith [hs s hmem]
  simp [jump, hn, h.ne']

theorem upper {S : Finset ℝ} (c : Table) (a p t : ℝ) (ht : t ∈ S)
    (h : 0 < t) : row S c a (p+t) p = c a p t := by
  have hp : p ≠ p+t := by linarith
  simp [row, jump, hp, ht]

theorem contrast {P S : Finset ℝ} {c d n v : Table} {q : ℝ → ℝ → ℝ}
    (hn : ∀ a m y, n a m y = n m a y)
    (hv : ∀ a m y, v a m y = v m a y)
    (hs : short P S c = short P S d) (hl : long P S c n q = long P S d v q)
    (a m p : ℝ) (hp : p ∈ P) :
    row S c a m p - row S c m a p = row S d a m p - row S d m a p := by
  have u := residual (S := S) c n q a m p hp
  have w := residual (S := S) c n q m a p hp
  rw [hs,hl,residual d v q a m p hp] at u
  rw [hs,hl,residual d v q m a p hp, hn m a p, hv m a p] at w
  linarith

/-- Injectivity of the two-window transform, with arbitrary symmetric noise.
    This covers all positive shifts including ties and coincident marks. -/
theorem identify {P S : Finset ℝ} {c d n v : Table} {q : ℝ → ℝ → ℝ}
    (hS : ∀ t ∈ S, 0 < t)
    (zc : ∀ a ∉ P, ∀ p t, c a p t = 0) (zd : ∀ a ∉ P, ∀ p t, d a p t = 0)
    (hc : ∀ a p t, c a p t = c p a t) (hd : ∀ a p t, d a p t = d p a t)
    (hn : ∀ a m y, n a m y = n m a y)
    (hv : ∀ a m y, v a m y = v m a y)
    (hs : short P S c = short P S d) (hl : long P S c n q = long P S d v q) :
    ∀ a ∈ P, ∀ p ∈ P, ∀ t ∈ S, c a p t = d a p t := by
  have eq := contrast hn hv hs hl
  have strict : ∀ a p : ℝ, p ∈ P → a < p → ∀ t ∈ S, c a p t = d a p t := by
    intro a p hp h t ht
    have z := eq a (p+t) p hp
    rwa [upper c _ _ _ ht (hS t ht), upper d _ _ _ ht (hS t ht),
         lower c _ _ _ hS h, lower d _ _ _ hS h, sub_zero, sub_zero] at z
  intro a ha p hp t ht
  rcases lt_trichotomy a p with h | h | h
  · exact strict a p hp h t ht
  · subst a
    have z := eq p (p+t) p hp
    have same : row S c (p+t) p p = row S d (p+t) p p := by
      by_cases hmem : p + t ∈ P
      · refine sum_congr rfl fun s hs' => ?_
        rw [hc (p+t) p s, hd (p+t) p s, strict p (p+t) hmem (by linarith [hS t ht]) s hs']
      · simp [row, zc (p+t) hmem, zd (p+t) hmem]
    rw [upper c _ _ _ ht (hS t ht), upper d _ _ _ ht (hS t ht), same] at z
    linarith
  · rw [hc, hd]
    exact strict p a ha h t ht

end
end Window

namespace Window

/-- Extract the disjoint weight from the three two-clock coefficients. -/
theorem triangle (a b c x y z : ℝ)
    (ha : a = x+y) (hb : b = x+z) (hc : c = y+z) :
    a+b-c = 2*x := by linarith

/-- Removing a bridge and knowing the two cross terms is enough to put it
    back at the midpoint, without distinguishing its two ends. -/
theorem midpoint {R : Type} [CommRing R] (u v t : R) :
    (1+t*(u-1))*(1+t*(v-1)) =
      1 + t*(u*v-1) + (t^2-t)*((u-1)*(v-1)) := by ring

/-- A known leaf polynomial sum and a weighted sum with unequal stem
    lengths determine the two pendant inventories. -/
theorem two_stems (a b x y u v : ℝ) (hne : a ≠ b)
    (hs : x+y=u+v) (hw : a*x+b*y=a*u+b*v) : x=u ∧ y=v := by
  have h : (a-b)*(x-u)=0 := by
    have ht := congrArg (fun z : ℝ => b*z) hs
    change b * (x+y) = b * (u+v) at ht
    linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨he, by linarith⟩

end Window

namespace Window

/-- Equal shifts are identifiable on every fixed prefix by finite support. -/
theorem equal_shift (f g : ℝ → ℝ) (A : Finset ℝ) (s : ℝ) (hs : 0 < s)
    (support : ∀ x, f x ≠ g x → x ∈ A)
    (record : ∀ x, f x - f (x+s) = g x - g (x+s)) : f=g := by
  classical
  let B := A.filter fun x => f x ≠ g x
  funext x
  by_contra h
  have hx : x ∈ B := mem_filter.mpr ⟨support x h, h⟩
  have hb : B.Nonempty := ⟨x,hx⟩
  let m := B.max' hb
  have hm : m ∈ B := B.max'_mem hb
  have he : f (m+s) = g (m+s) := by
    by_contra e
    have h1 : m+s ∈ B := mem_filter.mpr ⟨support (m+s) e,e⟩
    have h2 : m+s ≤ m := B.le_max' _ h1
    linarith
  have hr := record m
  rw [he] at hr
  exact (mem_filter.mp hm).2 (by linarith)

/-- The two roots can be identified as an unordered pair. -/
theorem unordered {R : Type} [CommRing R] [IsDomain R] (a b x y : R)
    (sum : a+b=x+y) (prod : a*b=x*y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have hz : (a-x)*(a-y)=0 := by
    calc
      _ = a*a - a*(x+y) + x*y := by ring
      _ = 0 := by rw [← sum, ← prod]; ring
  rcases mul_eq_zero.mp hz with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at sum
    exact Or.inl ⟨e,add_left_cancel sum⟩
  · have e := sub_eq_zero.mp h
    rw [e, add_comm x y] at sum
    exact Or.inr ⟨e,add_left_cancel sum⟩

end Window

/-! Fiberwise recovery of a minimal star and a cubic stem certificate.
    The other slots, opposite history and total drop are fixed throughout. -/
open Finset
namespace LeafFiber

/-- In an active block, before shifting the final entry, the two chosen slots
    are symmetric. The rest of the data contribute arbitrary symmetric noise.
    Positive common shift makes the signal uniquely identifiable. -/
theorem isolate
    (s : ℝ) (hs : 0 < s) (F G A B : ℝ → ℝ → ℝ)
    (P : Finset ℝ) (hP : ∀ x y, F x y ≠ G x y → x ∈ P)
    (hF : ∀ x y, F x y = F y x) (hG : ∀ x y, G x y = G y x)
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (law : ∀ x y, A x y + F x (y-s) = B x y + G x (y-s)) :
    F = G := by
  classical
  let bad := P.filter (fun x => ∃ y, F x y ≠ G x y)
  funext x y
  by_contra h
  have ne : bad.Nonempty := ⟨x, mem_filter.mpr ⟨hP x y h, y, h⟩⟩
  let a := bad.min' ne
  have ha : a ∈ bad := bad.min'_mem ne
  obtain ⟨b, hb⟩ := (mem_filter.mp ha).2
  have prev : F (a-s) (b+s) = G (a-s) (b+s) := by
    by_contra e
    have hmem : a-s ∈ bad := mem_filter.mpr ⟨hP _ _ e,b+s,e⟩
    have hle : a ≤ a-s := bad.min'_le _ hmem
    linarith
  have u := law a (b+s)
  have v := law (b+s) a
  rw [add_sub_cancel_right] at u
  rw [hA, hB, hF (b+s), hG (b+s),prev] at v
  exact hb (by linarith)

/-- Numerical identity for the third power of the final versus first loss.
    d is the size of the star, p2 the sum of its squared pendant lengths,
    x the sum of its pendant lengths, and s the stem. -/
theorem cubic (d p2 x s : ℝ) :
    2 * (3 * s * p2 + 3 * s^2 * x + d * s^3) -
      6 * s * p2 - 3 * (s * (x+s)^2 - s * x^2) =
        (2*d-3)*s^3 := by ring

theorem one_leaf (p s : ℝ) :
    (p+s)^3 - p^3 = 3*s*p^2 + 3*s^2*p + s^3 := by ring

/-- Certificate computed from the first three raw length moments. -/
theorem flat {ι : Type} (I : Finset ι) (w : ι → ℝ) (a : ℝ)
    (pos : ∀ i ∈ I, 0 < w i)
    (cert : (∑ i ∈ I, w i ^ 3) - 2*a*(∑ i ∈ I, w i ^ 2) +
      a^2 * (∑ i ∈ I, w i) = 0) :
    ∀ i ∈ I, w i = a := by
  have eq : ∑ i ∈ I, w i * (w i - a)^2 = 0 := by
    calc
      _ = ∑ i ∈ I, (w i ^ 3 - 2*a * w i ^ 2 + a^2 * w i) :=
        sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]; exact cert
  have z := (sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (pos i hi).le (sq_nonneg (w i - a)))).mp eq
  intro i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (z i hi)).resolve_left (pos i hi).ne'))

/-- A split-weighted marked-pendant total is obtained by the
    coefficient recursion E_j = P * S_j - B_j + B_(j+1). -/
theorem marks (P : ℝ) (S B C : ℕ → ℝ) (h0 : B 0 = C 0)
    (h : ∀ j, P * S j - B j + B (j+1) = P * S j - C j + C (j+1)) :
    B = C := by
  funext j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have g := h j
    rw [ih] at g
    exact add_left_cancel g

end LeafFiber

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

/-! Peeling nested sides at one cardinality, after subtracting smaller sides.
    A directed interval goes from the cost without its stem to the cost
    with its stem. All arrays are restricted to a common finite set S. -/
open Finset
namespace Peeling

/-- A row of nonnegative integer counts of total at most one has exactly
    one occupied position as soon as some coefficient is nonzero. -/
theorem single (S : Finset ℝ) (f : ℝ → ℕ) (a : ℝ)
    (h : ∑ t ∈ S, f t ≤ 1) (ha : a ∈ S) (pa : f a ≠ 0) :
    f a = 1 ∧ ∀ t ∈ S, t ≠ a → f t = 0 := by
  have rest := sum_erase_add _ f ha
  have key : (∑ t ∈ S.erase a, f t) + f a ≤ 1 := rest.trans_le h
  have z : ∑ t ∈ S.erase a, f t = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro t ht ne
  have le := single_le_sum (f := f) (fun i _ => Nat.zero_le (f i)) (mem_erase.mpr ⟨ne,ht⟩)
  omega

/-- Fix the row total and the sum of the outgoing lengths.
    If the original row has at most one edge this pins down the target. -/
theorem one_target (S : Finset ℝ) (f g : ℝ → ℕ) (x : ℝ)
    (h : ∑ t ∈ S, f t ≤ 1)
    (hc : ∑ t ∈ S, f t = ∑ t ∈ S, g t)
    (hw : ∑ t ∈ S, (t-x)*(f t : ℝ) = ∑ t ∈ S, (t-x)*(g t : ℝ)) :
    ∀ t ∈ S, f t = g t := by
  have hg : ∑ t ∈ S, g t ≤ 1 := hc ▸ h
  by_cases nz : ∃ a ∈ S, f a ≠ 0
  · obtain ⟨a, ha, pa⟩ := nz
    obtain ⟨fa, za⟩ := single S f a h ha pa
    have ex : ∃ b ∈ S, g b ≠ 0 := by
      by_contra p
      have zero : ∑ t ∈ S, g t = 0 := sum_eq_zero (fun t ht => by
        by_contra z
        exact p ⟨t,ht,z⟩)
      have le := single_le_sum (f := f) (fun i _ => Nat.zero_le (f i)) ha
      omega
    obtain ⟨b,hb,pb⟩ := ex
    obtain ⟨gb, zb⟩ := single S g b hg hb pb
    rw [sum_eq_single_of_mem a ha (fun t ht ne => by rw [za t ht ne]; simp),
        sum_eq_single_of_mem b hb (fun t ht ne => by rw [zb t ht ne]; simp),
        fa,gb,Nat.cast_one,mul_one,mul_one] at hw
    have eq : a = b := by linarith
    subst b
    intro t ht
    by_cases ta : t = a
    · rw [ta,fa,gb]
    · rw [za t ht ta,zb t ht ta]
  · have z : ∀ t ∈ S, f t = 0 := by
      intro t ht
      by_contra ht'
      exact nz ⟨t,ht,ht'⟩
    have e := sum_eq_zero z
    intro t ht
    have le := single_le_sum (f := g) (fun i _ => Nat.zero_le (g i)) ht
    rw [z t ht]
    omega

/-- Abstract triangular inversion for a finite table. Each row is uniquely
    determined once the corresponding incoming coefficients agree. -/
theorem triangular {α : Type} (S : Finset ℝ) (A B : ℝ → ℝ → α)
    (upper : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → A x y = B x y)
    (step : ∀ x ∈ S, (∀ t ∈ S, A t x = B t x) → ∀ t ∈ S, A x t = B x t) :
    ∀ x ∈ S, ∀ y ∈ S, A x y = B x y := by
  classical
  intro a ha b hb
  by_contra contra
  let bad := S.filter (fun x => ∃ y ∈ S, A x y ≠ B x y)
  have ne : bad.Nonempty := ⟨a,mem_filter.mpr ⟨ha,b,hb,contra⟩⟩
  let x := bad.min' ne
  have hx : x ∈ bad := bad.min'_mem ne
  obtain ⟨hs,y,hy,d⟩ := mem_filter.mp hx
  apply d
  apply step x hs _ y hy
  intro t ht
  by_cases h : x ≤ t
  · exact upper t ht x hs h
  · by_contra k
    exact h (bad.min'_le t (mem_filter.mpr ⟨ht,x,hs,k⟩))

/-- Signed incidence and the length mass of each row force the full
    count table, even against a competitor with unrestricted row totals. -/
theorem intervals (S : Finset ℝ) (A B : ℝ → ℝ → ℕ)
    (upper : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → A x y = B x y)
    (unique : ∀ x ∈ S, ∑ y ∈ S, A x y ≤ 1)
    (bal : ∀ x ∈ S, (∑ y ∈ S, A x y) + (∑ y ∈ S, B y x) =
      (∑ y ∈ S, B x y) + (∑ y ∈ S, A y x))
    (mass : ∀ x ∈ S, ∑ y ∈ S, (y-x)*(A x y : ℝ) =
      ∑ y ∈ S, (y-x)*(B x y : ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, A x y = B x y := by
  apply triangular S A B upper
  intro x hx incoming
  have k := bal x hx
  rw [sum_congr rfl incoming] at k
  exact one_target S (A x) (B x) x (unique x hx) (add_right_cancel k) (mass x hx)

end Peeling

/-! Linear steps in converting unresolved deletion mixtures to rooted data. -/
open Finset
namespace Aggregate

/-- Expand a sum of signed point masses against an arbitrary test. The
    index can contain both a side and a deletion order. No separation of
    the start and finish values or of the orders is assumed. -/
theorem integrate {ι α : Type} [DecidableEq α] (I : Finset ι) (S : Finset α)
    (a b : ι → α) (ha : ∀ i ∈ I, a i ∈ S) (hb : ∀ i ∈ I, b i ∈ S)
    (test : α → ℝ) :
    (∑ t ∈ S, test t * ∑ i ∈ I, ((if b i = t then (1:ℝ) else 0) -
        (if a i = t then (1:ℝ) else 0))) =
    ∑ i ∈ I, (test (b i) - test (a i)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [ha i hi, hb i hi]

/-- Losses before a selected suffix are removed multiplicatively.
    The final difference then contributes just a stem correction. -/
theorem cancel_prefix (pre tail stem : ℝ) (hp : pre ≠ 0) :
    (pre*tail*stem)/pre - (pre*tail)/pre = (stem-1)*tail := by
  rw [← sub_div, div_eq_iff hp]
  ring

/-- For any fixed nonempty sample, the branch contributions telescope
    over the nested path from the span to the chosen root. -/
theorem telescope {R : Type} [CommRing R] (v s : ℕ → R) (n : ℕ)
    (step : ∀ i, i < n → v (i+1) = s i * v i) :
    v n = v 0 + ∑ i ∈ range n, (s i-1)*v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rw [step n (Nat.lt_succ_self n), sum_range_succ, ← add_assoc, ← h]
    ring

/-- In the balanced case u is the unrooted transform, sides is the
    sum for the two halves, and corr denotes all strict contributions.
    t is the monomial of a half central edge. -/
theorem balanced {R : Type} [CommRing R] (P Q u sides corr t : R)
    (a : P+Q=sides+corr)
    (b : u=sides-1+t^2*(P-1)*(Q-1)) :
    (1+t*(P-1))*(1+t*(Q-1)) =
    u+corr+(t-1)*(sides+corr-2) := by
  rw [b, ← a]
  have e : corr=P+Q-sides := by rw [a]; ring
  rw [e]
  ring

/-- A strictly triangular family of linear extensions is invertible by
    successive subtraction. Each vector may encode every ordered word. -/
theorem successive {V : Type} [AddCommGroup V] (A B : ℕ → V)
    (extend : ℕ → ℕ → V → V) (m : ℕ)
    (eqn : ∀ j, j ≤ m →
      A j + ∑ i ∈ range j, extend j i (A i) =
      B j + ∑ i ∈ range j, extend j i (B i)) :
    ∀ j, j ≤ m → A j = B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have lower : (∑ i ∈ range j, extend j i (A i)) =
        ∑ i ∈ range j, extend j i (B i) := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [ih i lt (Nat.le_trans (Nat.le_of_lt lt) hj)]
    have atj := eqn j hj
    rw [lower] at atj
    exact add_right_cancel atj

end Aggregate

/-! Two start values in the projection of ordered pairs.
    For a fixed total, the projected row is symmetric about half that total.
    No upper bound on the number of pairs of either total is imposed. -/
namespace Symmetry

/-- Two possible start values suffice to separate the two projected
    signed measures. S contains the support of the first discrepancy. -/
theorem two_planes (a b : ℝ) (ne : a ≠ b) (S : Finset ℝ)
    (f g u v : ℝ → ℝ) (supp : ∀ x, f x ≠ u x → x ∈ S)
    (f1 : ∀ x, f x = f (a-x)) (g1 : ∀ x, g x = g (b-x))
    (f2 : ∀ x, u x = u (a-x)) (g2 : ∀ x, v x = v (b-x))
    (data : ∀ x, f x+g x=u x+v x) : f=u ∧ g=v := by
  classical
  let bad := S.filter (fun x => f x ≠ u x)
  have mb : ∀ x, f x ≠ u x → x ∈ bad :=
    fun x h => Finset.mem_filter.mpr ⟨supp x h,h⟩
  have ea : ∀ x, f x ≠ u x → f (a-x) ≠ u (a-x) := by
    intro x h e
    apply h
    rw [f1 x,f2 x,e]
  have eb : ∀ x, f x ≠ u x → f (b-x) ≠ u (b-x) := by
    intro x h e
    have t := data (b-x)
    rw [← g1 x, ← g2 x] at t
    apply h
    linarith [data x]
  have eq : f=u := by
    funext x
    by_contra d
    have h : bad.Nonempty := ⟨x,mb x d⟩
    let m := bad.min' h
    have hm : m ∈ bad := bad.min'_mem h
    have nh := (Finset.mem_filter.mp hm).2
    have ha : m ≤ a-(b-m) := bad.min'_le _ (mb _ (ea _ (eb _ nh)))
    have hb : m ≤ b-(a-m) := bad.min'_le _ (mb _ (eb _ (ea _ nh)))
    exact ne (by linarith)
  refine ⟨eq,?_⟩
  funext x
  have h := data x
  rw [eq] at h
  exact add_left_cancel h

/-- The missing third pendant is fixed once the common rooted cost
    and the entire cherry including its stem have been identified. -/
theorem third (w p q s t t' : ℝ) (h : w=p+q+s+t) (g : w=p+q+s+t') :
    t=t' := add_left_cancel (h.symm.trans g)

end Symmetry
