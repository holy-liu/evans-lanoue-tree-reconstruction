import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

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

#print axioms Peeling.single
#print axioms Peeling.one_target
#print axioms Peeling.triangular
#print axioms Peeling.intervals
