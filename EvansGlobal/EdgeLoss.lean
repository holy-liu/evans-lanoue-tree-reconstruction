import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The signed measure in (21) is tested at a total and against an arbitrary function
of the first b-1 loss coordinates. All lengths in this module are real.
-/
namespace EdgeLoss
noncomputable section
open Classical

def spike (u x : ℝ) : ℝ := if x = u then 1 else 0
def jump (e t u x : ℝ) : ℝ :=
  e * (spike u x - spike (u+t) x) + t * (spike u x - spike (u+e) x)

theorem vanish {e t u x : ℝ} (ep : 0 < e) (ht : 0 ≤ t) (h : x < u) :
    jump e t u x = 0 := by
  have a : x ≠ u := ne_of_lt h
  have b : x ≠ u+t := by linarith
  have c : x ≠ u+e := by linarith
  simp [jump, spike, a, b, c]

theorem start {e t : ℝ} (ep : 0 < e) (ht : 0 < t) (u : ℝ) :
    jump e t u u = e+t := by
  have b : u ≠ u+t := by linarith
  have c : u ≠ u+e := by linarith
  simp [jump, spike, b, c]

theorem identify {e t u t' u' : ℝ} (ep : 0 < e) (ht : 0 < t) (ht' : 0 < t')
    (h : ∀ x, jump e t u x = jump e t' u' x) :
    u=u' ∧ t=t' := by
  rcases lt_trichotomy u u' with l|l|l
  · have hx := h u
    rw [start ep ht, vanish ep ht'.le l] at hx
    linarith
  · subst u'
    have hx := h u
    rw [start ep ht,start ep ht'] at hx
    exact ⟨rfl,add_left_cancel hx⟩
  · have hx := h u'
    rw [start ep ht', vanish ep ht.le l] at hx
    linarith

/-- The first two parameters attached to a word are its total and its
expectation under a chosen prefix test. The constant test reads the mass. -/
theorem one_arm {ι : Type} (i : ι) (p p' : ι → ℝ)
    {e t u t' u' : ℝ} (ep : 0 < e) (ht : 0 < t) (ht' : 0 < t')
    (a : p i = 1) (a' : p' i = 1)
    (h : ∀ x j, jump e t u x * p j = jump e t' u' x * p' j) :
    u=u' ∧ t=t' ∧ p=p' := by
  obtain ⟨rfl,rfl⟩ := identify ep ht ht' (fun x => by simpa [a,a'] using h x i)
  refine ⟨rfl,rfl,?_⟩
  funext j
  have hx := h u j
  rw [start ep ht] at hx
  exact mul_left_cancel₀ (ne_of_gt (add_pos ep ht)) hx

/-- Both terms are included at every point, also for attachments at endpoints. -/
def response (e l u v s p q x : ℝ) : ℝ :=
  jump e (l-s) (u+s) x * p + jump e s (v+(l-s)) x * q

theorem reflection {e l u v s r : ℝ} (ep : 0<e)
    (hs : 0 ≤ s) (lt : s<r) (hr : r ≤ l)
    (h : ∀ x, response e l u v s 1 1 x = response e l u v r 1 1 x) :
    s+r=l ∧ u=v := by
  have hp : 0<l-s := by linarith
  have rp : 0<r := by linarith
  have right : 0≤l-r := by linarith
  have us : u+s<u+r := by linarith
  have vr : v+(l-r)<v+(l-s) := by linarith
  rcases lt_trichotomy (u+s) (v+(l-r)) with a|a|a
  · have eq := h (u+s)
    unfold response at eq
    rw [start ep hp, vanish ep hs (lt_trans a vr), vanish ep right us,
        vanish ep rp.le a] at eq
    linarith
  · have eq := h (u+s)
    unfold response at eq
    rw [start ep hp, vanish ep hs (by linarith : u+s<v+(l-s)),
        vanish ep right us, a, start ep rp] at eq
    constructor <;> linarith
  · have eq := h (v+(l-r))
    unfold response at eq
    rw [start ep rp, vanish ep hp.le a, vanish ep hs vr,
        vanish ep right (lt_trans a us)] at eq
    linarith

theorem endpoints {ι : Type} (i : ι) (p q : ι → ℝ)
    {e l u v s r : ℝ} (ep : 0<e) (hs : 0 ≤ s) (lt : s<r) (hr : r ≤ l)
    (pn : p i=1) (qn : q i=1)
    (h : ∀ x j, response e l u v s (p j) (q j) x =
       response e l u v r (p j) (q j) x) :
    s+r=l ∧ u=v ∧ p=q := by
  obtain ⟨dist,eq⟩ := reflection (u:=u) (v:=v) ep hs lt hr
    (fun x => by simpa [pn,qn] using h x i)
  refine ⟨dist,eq,?_⟩
  have rp : 0<r := by linarith
  have hp : 0<l-s := by linarith
  funext j
  have a := h (u+s) j
  unfold response at a
  rw [start ep hp, vanish ep hs (show u+s<v+(l-s) by linarith),
      vanish ep (show 0≤l-r by linarith) (show u+s<u+r by linarith),
      show v+(l-r)=u+s by linarith, start ep rp, show l-s=r by linarith] at a
  simp only [zero_mul, add_zero, zero_add] at a
  exact mul_left_cancel₀ (ne_of_gt (add_pos ep rp)) a

end
end EdgeLoss

#print axioms EdgeLoss.vanish
#print axioms EdgeLoss.start
#print axioms EdgeLoss.identify
#print axioms EdgeLoss.one_arm
#print axioms EdgeLoss.reflection
#print axioms EdgeLoss.endpoints
