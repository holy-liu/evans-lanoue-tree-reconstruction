import BalancedProduct

/-! A marked cut for an entire half, with arbitrary test functions on
leaf depth. The inverse finite difference below works at every positive
integer stem, including when many depths coincide. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open DepthCut

def invDiff (e : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | n => if 0<e ∧ e ≤ n then invDiff e f (n-e)+f (n-e) else 0
termination_by n => n
decreasing_by omega

theorem invert (e : ℕ) (h : 0<e) (f : ℕ → ℝ) (d : ℕ) :
    invDiff e f (e+d)-invDiff e f d=f d := by
  rw [invDiff,if_pos ⟨h,Nat.le_add_right _ _⟩,Nat.add_sub_cancel_left]
  ring

def depthCount (a : Finset α) (u : Lengths α) (f : ℕ → ℝ) :=
  ∑ i ∈ a,f (root a (strip a u) {i})

def invTest (e : ℕ) (f : ℕ → ℝ) (r : ℝ) := invDiff e f ⌊r⌋₊

theorem Good.across (p : Good s W u) (n : 2<s.card) (x : Balanced s u a) {i : α}
    (hi : i ∈ a) :
    W (insert i (s\a))=u a+root a (strip a u) {i}+W (s\a) := by
  have h := p.layout (p.balanced_root n x)
  have q := p.apart_half n x
  have sa := (p.proper x.1).sub
  have z := h.cross (union_sdiff_of_subset sa).symm q (singleton_subset_iff.mpr hi)
    (Finset.Subset.refl _) (singleton_nonempty i) (p.proper x.1).opp.1
  have y := (p.edge_layout n x).2.full (by simp [strip])
  rw [singleton_union,root_congr (s:=a) (fun _ k => facing_left x k),
      root_congr (s:=s\a) (fun _ k => p.facing_right x k),← y,
      root_stem x.1 (singleton_subset_iff.mpr hi) (singleton_nonempty i)] at z
  exact z

theorem Good.mark_half (p : Good s W u) (n : 2<s.card) (x : Balanced s u a)
    (f : ℕ → ℝ) :
    branch s (s\a) (val W) (u a) (invTest (u a) f) = depthCount a u f := by
  unfold branch depthCount
  rw [Finset.sdiff_sdiff_eq_self (p.proper x.1).sub]
  refine sum_congr rfl fun i hi => ?_
  let d := root a (strip a u) {i}
  have h : val W (insert i (s\a))-val W (s\a) = ((u a+d:ℕ):ℝ) := by
    rw [val,val,p.across n x hi,Nat.cast_add,add_sub_cancel_right]
  rw [h,show ((u a+d:ℕ):ℝ)-(u a:ℝ)=(d:ℝ) by rw [Nat.cast_add,add_sub_cancel_left]]
  simp only [invTest,Nat.floor_natCast]
  exact invert _ x.1 _ _

theorem Good.split_mark (p : Good s W u) (n : 2<s.card) (x : Balanced s u a)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    selected s (val W) (cuts s u) id (val u) a.card
      (invTest (u a) f) (fun _ => g) =
      (a.card.factorial:ℝ) * (depthCount a u f * nu (s\a) W g +
          depthCount (s\a) u f * nu a W g) := by
  unfold selected
  rw [p.halves x _ ?_]
  · have z := p.mark_half n (p.bisect x) f
    simp only [p.complement (p.proper x.1).sub,Finset.sdiff_sdiff_eq_self (p.proper x.1).sub] at z
    rw [p.bound (p.proper x.1).sub,p.bound sdiff_subset,p.complement (p.proper x.1).sub,
      p.mark_half n x f,z,integrate,integrate,p.half_card x]
    ring
  · intro B hb z
    rw [p.bound hb,z]
    simp [branch]

variable {c : Finset β}
theorem Good.cross_observed (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    depthCount a u f * nu (s\a) W g + depthCount (s\a) u f * nu a W g =
      depthCount c v f * nu (t\c) V g + depthCount (t\c) v f * nu c V g := by
  have k' := k.trans_eq n
  have j := x.2
  have i := y.2
  have r : a.card=c.card := by omega
  have e := p.edge_length q n same x y
  have z : selected s (val W) (cuts s u) id (val u) a.card=
      selected t (val V) (cuts t v) id (val v) a.card :=
    DepthCut.transfer p.fit q.fit p.lam q.lam n ((same_nu n).mpr same) _
      (card_pos.mpr (p.proper x.1).1) (by omega)
  have h := p.split_mark k x f g
  rw [z,r] at h
  rw [e,q.split_mark k' y f g] at h
  exact (mul_left_cancel₀ (fact_ne _) h).symm

end
end Splits

#print axioms Splits.invert
#print axioms Splits.Good.across
#print axioms Splits.Good.mark_half
#print axioms Splits.Good.split_mark
#print axioms Splits.Good.cross_observed

