import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Four-leaf trees with one fixed cherry (a,b) and fixed remaining length h.
The opposite cherry is (x,y) with stem h-x-y. The table lists the
12 choices of an unordered initial pair and one of the two remaining
leaves to end the order. It records (W₂, L-W₃), with W₄=L=a+b+h.
Results in this file use that explicit table. -/

namespace Quartets
open Finset
noncomputable section

@[ext] structure Pair where
  x : ℝ
  y : ℝ
  sorted : x ≤ y

def Valid (a b h : ℝ) (p : Pair) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < p.x ∧ 0 < p.y ∧ p.x+p.y < h

abbrev Test := ℝ → ℝ → ℝ

def block (a b h : ℝ) (f : Test) (x : ℝ) : ℝ :=
    f (a+b) x + f (a+h-x) b + f (a+h-x) x + f (b+h-x) a + f (b+h-x) x

def row (a b h : ℝ) (p : Pair) (f : Test) : ℝ :=
    block a b h f p.x + block a b h f p.y + f (p.x+p.y) a + f (p.x+p.y) b

def single (p : Pair) (g : ℝ → ℝ) := g p.x + g p.y

def singleTest (a b : ℝ) (g : ℝ → ℝ) : Test :=
    fun _ w => g w / 3 - (g a + g b) / 12

def shift (a b h : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (a+h-x) + g (b+h-x)

def sumTest (a b h : ℝ) (g : ℝ → ℝ) : Test :=
    fun u w => g u / 2 - g (a+b) / 12 - singleTest a b (shift a b h g) u w

theorem read_single (a b h : ℝ) (p : Pair) (g : ℝ → ℝ) :
    row a b h p (singleTest a b g) = single p g := by
  unfold row block singleTest single
  ring

theorem read_sum (a b h : ℝ) (p : Pair) (g : ℝ → ℝ) :
    row a b h p (sumTest a b h g) = g (p.x+p.y) := by
  unfold row block sumTest singleTest shift
  ring

variable {I : Type} (a b h : ℝ) (s : Finset I) (w : I → ℝ) (p : I → Pair)

theorem linear_iff :
    (∀ f, ∑ i ∈ s, w i * row a b h (p i) f = 0) ↔
    (∀ g, ∑ i ∈ s, w i * single (p i) g = 0) ∧
      ∀ g : ℝ → ℝ, ∑ i ∈ s, w i * g ((p i).x+(p i).y) = 0 := by
  constructor
  · intro z
    exact ⟨fun g => by simpa only [read_single] using z (singleTest a b g),
      fun g => by simpa only [read_sum] using z (sumTest a b h g)⟩
  · rintro ⟨u,v⟩ f
    have q := u (block a b h f)
    have r := v (fun x => f x a)
    have t := v (fun x => f x b)
    simp only [single,mul_add,sum_add_distrib] at q
    simp only [row,mul_add,sum_add_distrib,q,r,t,zero_add]

def point (a x : ℝ) : ℝ := if x=a then 1 else 0

theorem isolate (u q : Pair) :
    single q (point u.x) * point (u.x+u.y) (q.x+q.y) =
    if q.x=u.x ∧ q.y=u.y then (1+point u.x u.y) else 0 := by
  by_cases e : q.x=u.x ∧ q.y=u.y
  · simp [single,e.1,e.2,point]
  rw [if_neg e]
  have a := u.sorted
  have b := q.sorted
  by_cases z : q.x+q.y=u.x+u.y
  · have no : q.x ≠ u.x := fun r => e ⟨r,by linarith⟩
    have no' : q.y ≠ u.x := fun r => e ⟨by linarith,by linarith⟩
    simp [single,point,no,no']
  · simp [point,z]

theorem quadratic (obs : ∀ f g, ∑ i ∈ s, w i * row a b h (p i) f * row a b h (p i) g = 0)
    (u : Pair) : ∑ i ∈ s with (p i).x=u.x ∧ (p i).y=u.y, w i = 0 := by
  have eq := obs (singleTest a b (point u.x)) (sumTest a b h (point (u.x+u.y)))
  simp only [read_single, read_sum, mul_assoc, isolate, mul_ite, mul_zero] at eq
  rw [← sum_filter,← sum_mul] at eq
  have pos : 0 < 1 + point u.x u.y := by unfold point; split <;> norm_num
  exact (mul_eq_zero.mp eq).resolve_right pos.ne'

/- Six actual trees. A mixture can have the same law and a different
expectation of a coefficient of the centroid correction. -/
def p22 : Pair := ⟨2,2,le_rfl⟩
def p33 : Pair := ⟨3,3,le_rfl⟩
def p14 : Pair := ⟨1,4,by norm_num⟩
def p23 : Pair := ⟨2,3,by norm_num⟩
def p13 : Pair := ⟨1,3,by norm_num⟩
def p24 : Pair := ⟨2,4,by norm_num⟩

theorem realized :
    Valid 1 1 7 p22 ∧ Valid 1 1 7 p33 ∧ Valid 1 1 7 p14 ∧
    Valid 1 1 7 p23 ∧ Valid 1 1 7 p13 ∧ Valid 1 1 7 p24 := by
  norm_num [Valid,p22,p33,p14,p23,p13,p24]

theorem mixture (f : Test) :
    row a b h p22 f + row a b h p33 f + row a b h p14 f =
    row a b h p23 f + row a b h p13 f + row a b h p24 f := by
  norm_num [row,p22,p33,p14,p23,p13,p24]
  ring

def correction (a b h r : ℝ) (p : Pair) : ℝ :=
  let d := (h-p.x-p.y)/2
  point r (a+d) + point r (b+d) + point r (p.x+d) + point r (p.y+d) -
    (point r a + point r b + point r p.x + point r p.y)

theorem obstruction :
    correction 1 1 7 2 p22 + correction 1 1 7 2 p33 + correction 1 1 7 2 p14 = 1 ∧
    correction 1 1 7 2 p23 + correction 1 1 7 2 p13 + correction 1 1 7 2 p24 = 0 := by
  norm_num [correction,point,p22,p33,p14,p23,p13,p24]

def contrast (h r d : ℝ) := point r ((h-d)/2) + point r ((h+d)/2)

theorem remaining_term (r : ℝ) (lin : ∀ f, ∑ i ∈ s, w i * row a b h (p i) f = 0) :
    ∑ i ∈ s, w i * correction a b h r (p i) =
    ∑ i ∈ s, w i * contrast h r ((p i).y-(p i).x) := by
  obtain ⟨ls,lt⟩ := (linear_iff a b h s w p).mp lin
  let g := fun t => point r (a+(h-t)/2) + point r (b+(h-t)/2) - point r a - point r b
  have iden (q : Pair) : correction a b h r q =
      contrast h r (q.y-q.x) + g (q.x+q.y) - single q (point r) := by
    simp only [correction,contrast,g,single]
    rw [show q.x+(h-q.x-q.y)/2=(h-(q.y-q.x))/2 by ring,
      show q.y+(h-q.x-q.y)/2=(h+(q.y-q.x))/2 by ring,
      show h-q.x-q.y=h-(q.x+q.y) by ring]
    ring
  simp only [iden,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,ls,lt,add_zero,sub_zero]

end
end Quartets

#print axioms Quartets.read_single
#print axioms Quartets.read_sum
#print axioms Quartets.linear_iff
#print axioms Quartets.isolate
#print axioms Quartets.quadratic
#print axioms Quartets.realized
#print axioms Quartets.mixture
#print axioms Quartets.obstruction

#print axioms Quartets.remaining_term

