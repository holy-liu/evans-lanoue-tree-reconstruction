import HalfMark
import Rows
import BalancedDepth

/-! Recovery of the depth pair and, for distinct profiles, the two
individually matched ordinary half laws. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open RootBranch Polynomial
variable {c : Finset β}

def D (a : Finset α) (u : Lengths α) := profile a (strip a u)

theorem D_count (a : Finset α) (u : Lengths α) (k : ℕ) :
    depthCount a u (fun j => if j=k then 1 else 0) = ((D a u).coeff k:ℝ) := by
  rw [D,profile,histogram]
  simp [depthCount,count]

theorem D_law {b : Finset β} (h : D a u=D b v) (f : ℕ → ℝ) :
    depthCount a u f=depthCount b v f := equal_probes h f

theorem Good.depth_sum (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c) :
    D a u+D (s\a) u=D c v+D (t\c) v := by
  apply Polynomial.ext
  intro j
  have h := p.cross_observed q n same k x y (fun i => if i=j then 1 else 0) (fun _ => 1)
  simp only [nu_mass,mul_one,D_count] at h
  rw [coeff_add,coeff_add]
  exact_mod_cast h

theorem Good.depth_product (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c) :
    D a u*D (s\a) u=D c v*D (t\c) v := by
  have h := congrArg (fun A => row A 2) (p.edge_product q n same k x y)
  simpa only [halfProd,child,row_nonempty2,D] using h

theorem Good.match_depths (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) :
    ∃ c, Balanced t v c ∧ D a u=D c v ∧ D (s\a) u=D (t\c) v := by
  obtain ⟨b,y⟩ := p.edge q n same x
  rcases BalancedDepth.pair _ _ _ _ (p.depth_sum q n same k x y)
    (p.depth_product q n same k x y) with h|h
  · exact ⟨b,y,h⟩
  · refine ⟨t\b,q.bisect y,h.1,?_⟩
    rw [Finset.sdiff_sdiff_eq_self (q.proper y.1).sub]
    exact h.2

theorem Good.match_records (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c)
    (dx : D a u=D c v) (dy : D (s\a) u=D (t\c) v) (ne : D a u≠D (s\a) u) :
    nu a W=nu c V ∧ nu (s\a) W=nu (t\c) V := by
  obtain ⟨j,hj⟩ : ∃ j,(D a u).coeff j ≠ (D (s\a) u).coeff j := by
    by_contra! z
    exact ne (Polynomial.ext z)
  have h : ((D a u).coeff j:ℝ) ≠ ((D (s\a) u).coeff j:ℝ) :=
    fun e => hj (Rat.cast_injective e)
  have e (g : Record → ℝ) : nu a W g=nu c V g ∧ nu (s\a) W g=nu (t\c) V g := by
    have f := p.cross_observed q n same k x y (fun i => if i=j then 1 else 0) g
    simp only [D_count,← dx,← dy] at f
    exact BalancedDepth.recover_half _ _ _ _ _ _ h (congrFun (p.edge_law q n same x y) g) f
  exact ⟨funext fun g => (e g).1,funext fun g => (e g).2⟩

end
end Splits

#print axioms Splits.D_count
#print axioms Splits.D_law
#print axioms Splits.Good.depth_sum
#print axioms Splits.Good.depth_product
#print axioms Splits.Good.match_depths
#print axioms Splits.Good.match_records

