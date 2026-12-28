import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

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
#print axioms Window.identify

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
#print axioms Window.midpoint
#print axioms Window.two_stems
#print axioms Window.triangle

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
#print axioms Window.equal_shift
#print axioms Window.unordered

