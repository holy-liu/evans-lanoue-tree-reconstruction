import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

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
#print axioms Symmetry.two_planes
#print axioms Symmetry.third
