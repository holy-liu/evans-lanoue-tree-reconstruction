import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
#print axioms LeafFiber.isolate
#print axioms LeafFiber.one_leaf
#print axioms LeafFiber.cubic
#print axioms LeafFiber.flat
#print axioms LeafFiber.marks

