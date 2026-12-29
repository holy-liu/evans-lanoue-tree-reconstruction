import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

/-! A triangular inverse for a sum of translates. The largest shift may
have arbitrary positive multiplicity. No polynomial factorization is needed.
The chosen test vanishes below the largest shift. -/
open Finset
namespace Translate
noncomputable section

variable {α : Type}

def Highest (a : Finset α) (r : α → ℕ) (M : ℕ) :=
  (∀ i ∈ a, r i≤M) ∧ ∃ i ∈ a, r i=M

def mult (a : Finset α) (r : α → ℕ) (M : ℕ) : ℝ :=
  ((a.filter (fun i => r i=M)).card:ℝ)

def inverse (a : Finset α) (r : α → ℕ) (M : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if M≤j then
    (f (j-M) - ∑ i ∈ a, if M ≤ j ∧ r i<M then
      inverse a r M f (j-M+r i) else 0) / mult a r M
  else 0
termination_by j
decreasing_by omega

variable {a : Finset α} {r : α → ℕ} {M : ℕ}

theorem mult_pos (p : Highest a r M) : 0<mult a r M := by
  obtain ⟨i,hi,m⟩ := p.2
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,m⟩⟩)

theorem low (a : Finset α) (r : α → ℕ) (M : ℕ) (f : ℕ → ℝ) {j : ℕ} (hj : j<M) :
    inverse a r M f j=0 := by
  rw [inverse,if_neg hj.not_ge]

theorem recover (p : Highest a r M) (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ a,inverse a r M f (k+r i)=f k := by
  let g := inverse a r M f
  have eq : g (k+M)=(f k-∑ i ∈ a, if r i<M then g (k+r i) else 0)/mult a r M := by
    have h : M≤k+M := Nat.le_add_left _ _
    unfold g
    conv => lhs; rw [inverse]
    simp [h]
  have z : (∑ i ∈ a, if r i=M then g (k+M) else 0)=mult a r M*g (k+M) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mult]
  change ∑ i ∈ a,g (k+r i)=f k
  calc
    _ = ∑ i ∈ a, ((if r i=M then g (k+M) else 0)+(if r i<M then g (k+r i) else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      rcases (p.1 _ hi).eq_or_lt with h|h
      · simp [h]
      · simp [h,h.ne]
    _ = _ := by
      rw [sum_add_distrib,z,eq,mul_div_cancel₀ _ (mult_pos p).ne']
      ring

end
end Translate

#print axioms Translate.mult_pos
#print axioms Translate.low
#print axioms Translate.recover

