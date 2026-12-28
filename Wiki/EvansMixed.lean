import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! A finite cut model for the late observation identity. The inputs
are leaf sets below each edge of the rooted tree, assigned to the
incident arm that contains the edge. Any nonempty sample is allowed. -/
open Finset
namespace ArmCuts
noncomputable section
variable {L E I : Type} [DecidableEq L] [DecidableEq I]
variable (edges : Finset E) (side : E → Finset L) (weight : E → ℝ)

/-- Rooted missing length. -/
def rooted (s : Finset L) : ℝ :=
  ∑ e ∈ edges, if Disjoint s (side e) then weight e else 0

/-- Missing length for the unrooted span of a nonempty set.
All leaves on one side of the cut means that edge is missing. -/
def free (s : Finset L) : ℝ :=
  ∑ e ∈ edges, if Disjoint s (side e) ∨ s ⊆ side e then weight e else 0

theorem equal_of_not_inside (s : Finset L) (h : ∀ e ∈ edges, ¬s ⊆ side e) :
    free edges side weight s = rooted edges side weight s := by
  unfold free rooted
  refine sum_congr rfl fun e he => ?_
  simp [h e he]

theorem large_sample (s : Finset L) (n : ℕ)
    (cap : ∀ e ∈ edges, 2*(side e).card ≤ n) (big : n < 2*s.card) :
    free edges side weight s = rooted edges side weight s := by
  apply equal_of_not_inside
  intro e he h
  have a := card_le_card h
  have b := cap e he
  omega

theorem same_loss (a b : Finset L) (n : ℕ)
    (cap : ∀ e ∈ edges, 2*(side e).card ≤ n)
    (ha : n < 2*a.card) (hb : n < 2*b.card) :
    free edges side weight a - free edges side weight b =
    rooted edges side weight a - rooted edges side weight b := by
  rw [large_sample edges side weight a n cap ha,
      large_sample edges side weight b n cap hb]

variable (arms : Finset I) (branch : I → Finset L) (belongs : E → I)

def block (i : I) := edges.filter (fun e => belongs e = i)

/-- Every correction localizes to one arm. All edges outside that arm
are charged their full weight in both missing lengths. -/
theorem localized (s : Finset L) (i : I)
    (sub : s ⊆ branch i)
    (lam : ∀ e ∈ edges, side e ⊆ branch (belongs e))
    (sep : ∀ a b, a ≠ b → Disjoint (branch a) (branch b)) :
    let p := block edges belongs i
    let rest := ∑ e ∈ edges.filter (fun e => ¬belongs e = i), weight e
    rooted edges side weight s = rooted p side weight s + rest ∧
    free edges side weight s = free p side weight s + rest := by
  have out : ∀ e ∈ edges.filter (fun e => ¬belongs e = i), Disjoint s (side e) := by
    intro e he
    obtain ⟨h,ne⟩ := mem_filter.mp he
    exact (sep i (belongs e) (Ne.symm ne)).mono sub (lam e h)
  dsimp only
  unfold rooted free block
  constructor
  · rw [← sum_filter_add_sum_filter_not edges (fun e => belongs e = i)]
    congr 1
    exact sum_congr rfl fun e he => if_pos (out e he)
  · rw [← sum_filter_add_sum_filter_not edges (fun e => belongs e = i)]
    congr 1
    exact sum_congr rfl fun e he => if_pos (Or.inl (out e he))

/-- A selected set cannot contribute to two arms. Applied to the
exponential length test this identity gives the additive correction
that is later multiplied by the common ordered loss record. -/
theorem correction (s : Finset L) (hs : s.Nonempty) (test : ℝ → ℝ)
    (dom : ∀ e ∈ edges, belongs e ∈ arms)
    (lam : ∀ e ∈ edges, side e ⊆ branch (belongs e))
    (sep : ∀ a b, a ≠ b → Disjoint (branch a) (branch b)) :
    test (rooted edges side weight s) - test (free edges side weight s) =
    ∑ i ∈ arms, if s ⊆ branch i then
      let p := block edges belongs i
      let r := ∑ e ∈ edges.filter (fun e => ¬belongs e = i), weight e
      test (rooted p side weight s + r) - test (free p side weight s + r)
      else 0 := by
  by_cases hit : ∃ i ∈ arms, s ⊆ branch i
  · obtain ⟨i,hi,h⟩ := hit
    have unique : ∀ j ∈ arms, j ≠ i → ¬s ⊆ branch j := by
      intro j _ ne sub
      obtain ⟨x,hx⟩ := hs
      exact disjoint_left.mp (sep j i ne) (sub hx) (h hx)
    rw [sum_eq_single_of_mem i hi (fun j hj ne => if_neg (unique j hj ne)), if_pos h]
    obtain ⟨a,b⟩ := localized edges side weight branch belongs s i h lam sep
    rw [a,b]
  · have none : ∀ i ∈ arms, ¬s ⊆ branch i :=
      fun i hi sub => hit ⟨i,hi,sub⟩
    have empty : ∀ e ∈ edges, ¬s ⊆ side e :=
      fun e he h => none (belongs e) (dom e he) (h.trans (lam e he))
    rw [equal_of_not_inside edges side weight s empty, sub_self]
    symm
    exact sum_eq_zero fun i hi => if_neg (none i hi)

end
end ArmCuts

/-!
The linearization used in the two-window centroid formula.
The ring can be a truncated series algebra with a shuffle coefficient ring.
The abstract product and Euler rule are explicit hypotheses.
-/
open Finset
namespace CentroidMix

section
variable {R : Type} [CommRing R]

/-- Two errors which start at degree at least half the leaf count
have zero product in every degree strictly less than the leaf count. -/
theorem high_product (n j : ℕ) (hj : j < n) (a b : ℕ → R)
    (ha : ∀ i, 2*i < n → a i = 0) (hb : ∀ i, 2*i < n → b i = 0) :
    ∑ i ∈ range (j+1), a i * b (j-i) = 0 := by
  apply sum_eq_zero
  intro i hi
  by_cases small : 2*i < n
  · rw [ha i small, zero_mul]
  · rw [hb (j-i) (by omega), mul_zero]

/-- Euler multiplication by degree preserves the high support. -/
theorem high_euler (n : ℕ) (a : ℕ → R)
    (ha : ∀ i, 2*i < n → a i = 0) :
    ∀ i, 2*i < n → (i:R) * a i = 0 := by
  intro i hi
  rw [ha i hi, mul_zero]

/-- A series and its Euler logarithmic derivative are related by
D B = B * ell. Products turn these logarithmic derivatives into sums. -/
theorem euler_product {ι : Type} (s : Finset ι) (B ell : ι → R)
    (D : R → R) (one : D 1=0) (rule : ∀ a b, D (a*b)=D a*b+a*D b)
    (branch : ∀ i ∈ s, D (B i)=B i * ell i) :
    D (∏ i ∈ s, B i) = (∏ i ∈ s, B i)*(∑ i ∈ s, ell i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one]
  | @insert i s h ih =>
    rw [prod_insert h, sum_insert h, rule, branch i (by simp)]
    rw [ih (fun k hk => branch k (mem_insert_of_mem hk))]
    ring

/-- The error e and its derivative de start in the high half.
The first two premises describe the observed and rooted Euler rules. -/
theorem linearize (q iq h e de l : R) (inv : iq*q=1)
    (eqn : q*h+de=(q+e)*l)
    (sq : e*e=0) (dsq : e*de=0) :
    q*l + e*h - de = q*h := by
  have z : q*(e*l-e*h)=0 := by
    calc
      _ = e*((q+e)*l)-e*e*l-e*(q*h) := by ring
      _ = 0 := by rw [← eqn, sq, zero_mul, mul_add, dsq]; ring
  have ez : e*l-e*h=0 := by
    calc
      _ = iq*(q*(e*l-e*h)) := by rw [← mul_assoc, inv, one_mul]
      _ = 0 := by rw [z,mul_zero]
  rw [add_mul,sub_eq_zero.mp ez] at eqn
  rw [← eqn,add_sub_cancel_right]

/-- Each summand is computable from a candidate arm and the observations. -/
theorem columns {ι : Type} (s : Finset ι) (ell d ed : ι → R) (q iq h : R)
    (inv : iq*q=1)
    (eqn : q*h+(∑ i ∈ s, ed i) =
      (q+(∑ i ∈ s, d i))*(∑ i ∈ s, ell i))
    (sq : (∑ i ∈ s, d i)*(∑ i ∈ s, d i)=0)
    (dsq : (∑ i ∈ s, d i)*(∑ i ∈ s, ed i)=0) :
    (∑ i ∈ s, (q*ell i+d i*h-ed i)) = q*h := by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  exact linearize q iq h _ _ _ inv eqn sq dsq

/-- Removing an arm from the series of late observations yields the
outside series, even if its nonconstant terms are dependent. -/
theorem outside (v u inv rest : R) (h : v=u*rest) (g : inv*u=1) :
    inv*v=rest := by
  rw [h, ← mul_assoc, g, one_mul]

end

/-- A row representation certifies a target statistic even when no
unique list of arm counts is supplied by the linear equations. -/
theorem dual {ι κ : Type} (s : Finset ι) (rows : Finset κ)
    (A : κ → ι → ℝ) (weights : κ → ℝ) (goal x y : ι → ℝ)
    (representation : ∀ i ∈ s, goal i=∑ j ∈ rows, weights j*A j i)
    (data : ∀ j ∈ rows, (∑ i ∈ s, A j i*x i) = ∑ i ∈ s, A j i*y i) :
    (∑ i ∈ s, goal i*x i) = ∑ i ∈ s, goal i*y i := by
  have expand (v : ι → ℝ) :
      (∑ i ∈ s, goal i*v i) = ∑ j ∈ rows, weights j * ∑ i ∈ s, A j i*v i := by
    simp only [mul_sum]
    rw [sum_comm (s := rows)]
    refine sum_congr rfl fun i hi => ?_
    rw [representation i hi,sum_mul]
    simp only [mul_assoc]
  rw [expand x,expand y]
  exact sum_congr rfl fun j hj => by rw [data j hj]

end CentroidMix

/-! Polynomial rigidity for two forests built with common allowed factors.
No distinctness of the individual factors or multiplicity bound is assumed. -/
open Polynomial Finset
namespace DegreeRigidity
noncomputable section

def Clears (D P : ℝ[X]) : Prop := ∃ A : ℝ[X], D * derivative P = A * P

theorem factor {D B : ℝ[X]} (h : B ∣ D) : Clears D B := by
  obtain ⟨t,e⟩ := h
  refine ⟨t * derivative B,?_⟩
  rw [e]
  ring

theorem one (D : ℝ[X]) : Clears D 1 :=
  ⟨0,by simp⟩

theorem multiply {D P Q : ℝ[X]} (p : Clears D P) (q : Clears D Q) :
    Clears D (P*Q) := by
  obtain ⟨A,a⟩ := p
  obtain ⟨B,b⟩ := q
  refine ⟨A+B,?_⟩
  rw [derivative_mul]
  calc
    _ = (D * derivative P) * Q + (D * derivative Q) * P := by ring
    _ = _ := by rw [a,b]; ring

theorem power {D B : ℝ[X]} (h : Clears D B) (k : ℕ) : Clears D (B^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one D
  | succ k ih => rw [pow_succ]; exact multiply ih h

theorem forest {ι : Type} (S : Finset ι) (B : ι → ℝ[X]) (k : ι → ℕ)
    (D : ℝ[X]) (h : ∀ i ∈ S, B i ∣ D) :
    Clears D (∏ i ∈ S, (B i)^(k i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact one D
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact multiply (power (factor (h i (by simp))) _)
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem cross_degree (H Q : ℝ[X]) (n m : ℕ) (hm : 0<m)
    (q : Q.natDegree = n) (h : H.natDegree ≤ m) (mn : m<n) :
    (derivative H*Q-H*derivative Q).natDegree ≤ m+n-1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [q,natDegree_derivative]
    omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_derivative,q]
    omega

/-- A nonzero lower degree perturbation cannot have zero Wronskian
against the original polynomial. Leading coefficients suffice. -/
theorem no_perturbation (H Q : ℝ[X]) (q : Q ≠ 0)
    (lt : H.natDegree < Q.natDegree)
    (cross : derivative H * Q - H * derivative Q = 0) : H = 0 := by
  by_contra h
  have c := congrArg leadingCoeff (sub_eq_zero.mp cross)
  simp only [leadingCoeff_mul,leadingCoeff_derivative] at c
  have a : (H.natDegree : ℝ) = (Q.natDegree : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr h)
      (leadingCoeff_ne_zero.mpr q))
    calc
      _ = (H.leadingCoeff * H.natDegree) * Q.leadingCoeff := by ring
      _ = _ := by rw [c]; ring
  exact (ne_of_lt lt) (Nat.cast_injective a)

/-- All multiplicities can be arbitrary. A common denominator of
degree at most n-m and agreement above degree m force equality. -/
theorem rigidity (D P Q : ℝ[X]) (n m : ℕ)
    (d : D ≠ 0) (p : P ≠ 0) (q : Q ≠ 0)
    (dp : Clears D P) (dq : Clears D Q)
    (pn : P.natDegree = n) (qn : Q.natDegree = n)
    (hm : 0<m) (mn : m<n) (small : (P-Q).natDegree ≤ m)
    (cap : D.natDegree + m ≤ n) : P=Q := by
  obtain ⟨A,a⟩ := dp
  obtain ⟨B,b⟩ := dq
  let W := derivative (P-Q)*Q - (P-Q)*derivative Q
  have e : D * W = (A-B) * (P*Q) := by
    dsimp [W]
    rw [map_sub]
    calc
      _ = (D*derivative P)*Q - (D*derivative Q)*P := by ring
      _ = _ := by rw [a,b]; ring
  have h : W=0 := by
    by_contra w
    have g : A-B ≠ 0 := by
      intro z
      rw [z,zero_mul] at e
      exact (mul_ne_zero d w) e
    have equal := congrArg natDegree e
    rw [natDegree_mul d w, natDegree_mul g (mul_ne_zero p q),
      natDegree_mul p q,pn,qn] at equal
    have bound : W.natDegree ≤ m+n-1 := cross_degree _ Q n m hm qn small mn
    omega
  exact sub_eq_zero.mp (no_perturbation (P-Q) Q q (by omega) h)

end
end DegreeRigidity
