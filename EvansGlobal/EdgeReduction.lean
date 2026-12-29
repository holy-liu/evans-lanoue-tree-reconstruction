import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace a finite list of positive real edge lengths by positive integers.
All comparisons of subset sums, including ties, are preserved simultaneously.
The method uses the bounded carry in the sum of floors on every subset. -/

open Finset
namespace EdgeReduction
noncomputable section
variable {α : Type}

def carry (f : α → ℝ) (s : Finset α) : ℤ := ⌊∑ i ∈ s, f i⌋ - ∑ i ∈ s, ⌊f i⌋

theorem two (x y : ℝ) : 0 ≤ ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ∧
    ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ≤ 1 := by
  have u : ⌊x⌋+⌊y⌋ ≤ ⌊x+y⌋ := by
    rw [Int.le_floor,Int.cast_add]
    exact add_le_add (Int.floor_le x) (Int.floor_le y)
  have v : ⌊x+y⌋ < ⌊x⌋+⌊y⌋+2 := by
    rw [Int.floor_lt,Int.cast_add,Int.cast_add,Int.cast_ofNat]
    linarith [Int.lt_floor_add_one x,Int.lt_floor_add_one y]
  omega

theorem bounds (f : α → ℝ) (s : Finset α) : 0 ≤ carry f s ∧ carry f s ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [carry]
  | @insert a s ha ih =>
    unfold carry at *
    rw [sum_insert ha,sum_insert ha,card_insert_of_notMem ha]
    have pair := two (f a) (∑ i ∈ s, f i)
    omega

theorem scale (d : α → ℝ) (s : Finset α) :
    ∃ k : ℕ, ∀ a ∈ s, 0 < d a → 2 < (k:ℝ)*d a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / d a)
    refine ⟨n+k,?_⟩
    intro i hi hp
    rw [Nat.cast_add]
    rcases mem_insert.mp hi with h|h
    · subst i
      apply lt_of_lt_of_le ((div_lt_iff₀ hp).mp hn)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg k)) hp.le
    · apply lt_of_lt_of_le (hk i h hp)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg n)) hp.le

theorem round_order (j i k : ℕ) (ji : j<i) {x y : ℝ} (gap : 2<(k:ℝ)*(y-x))
    :
    ⌊(i:ℝ)*k*x⌋ - ⌊(j:ℝ)*k*x⌋ < ⌊(i:ℝ)*k*y⌋ - ⌊(j:ℝ)*k*y⌋ := by
  have h : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast ji
  have a := mul_le_mul_of_nonneg_right h (show 0≤(k:ℝ)*(y-x) from by linarith)
  rw [← Int.cast_lt (R:=ℝ), Int.cast_sub,Int.cast_sub]
  linarith [Int.floor_le ((i:ℝ)*k*x),Int.lt_floor_add_one ((j:ℝ)*k*x),
    Int.lt_floor_add_one ((i:ℝ)*k*y),Int.floor_le ((j:ℝ)*k*y)]

variable [Fintype α]

def colors (x : α → ℝ) (k i : ℕ) (s : Finset α) : Fin (Fintype.card α + 1) :=
  ⟨(carry (fun b => (i:ℝ)*k*x b) s).toNat, by
    have h := bounds (fun b => (i:ℝ)*k*x b) s
    have le := card_le_univ s
    omega⟩

theorem indices (x : α → ℝ) (k : ℕ) :
    ∃ j i, j<i ∧ colors x k j=colors x k i := by
  classical
  obtain ⟨j,i,n,e⟩ := Finite.exists_ne_map_eq_of_infinite (colors x k)
  rcases lt_or_gt_of_ne n with h|h
  · exact ⟨j,i,h,e⟩
  · exact ⟨i,j,h,e.symm⟩

def weight (x : α → ℝ) (k j i : ℕ) (a : α) : ℤ :=
  ⌊(i:ℝ)*k*x a⌋ - ⌊(j:ℝ)*k*x a⌋

theorem exact_sum (x : α → ℝ) {k j i : ℕ} (h : colors x k j=colors x k i) (s : Finset α) :
    ∑ a ∈ s, weight x k j i a =
      ⌊(i:ℝ)*k*(∑ a ∈ s,x a)⌋ - ⌊(j:ℝ)*k*(∑ a ∈ s,x a)⌋ := by
  have e := congrArg Fin.val (congrFun h s)
  have b := bounds (fun a => (j:ℝ)*k*x a) s
  have c := bounds (fun a => (i:ℝ)*k*x a) s
  change (carry (fun a => (j:ℝ)*k*x a) s).toNat = (carry (fun a => (i:ℝ)*k*x a) s).toNat at e
  have z := congrArg (fun n : ℕ => (n : ℤ)) e
  simp only [Int.toNat_of_nonneg b.1,Int.toNat_of_nonneg c.1] at z
  unfold carry at z
  dsimp only at z
  unfold weight
  rw [sum_sub_distrib,mul_sum,mul_sum]
  omega

theorem preserve (x : α → ℝ) :
    ∃ w : α → ℤ,
    (∀ s t : Finset α, (∑ a ∈ s,x a)=(∑ a ∈ t,x a) →
       (∑ a ∈ s,w a)=(∑ a ∈ t,w a)) ∧
    (∀ s t : Finset α, (∑ a ∈ s,x a)<(∑ a ∈ t,x a) →
       (∑ a ∈ s,w a)<(∑ a ∈ t,w a)) := by
  classical
  let d : Finset α × Finset α → ℝ := fun p => (∑ a ∈ p.2,x a) - (∑ a ∈ p.1,x a)
  obtain ⟨k,hs⟩ := scale d univ
  obtain ⟨j,i,ji,h⟩ := indices x k
  refine ⟨weight x k j i,?_,?_⟩
  · intro s t e
    rw [exact_sum x h s,exact_sum x h t,e]
  · intro s t e
    rw [exact_sum x h s,exact_sum x h t]
    exact round_order j i k ji (hs (s,t) (mem_univ _) (sub_pos.mpr e))

theorem integer_lengths (x : α → ℝ) (xp : ∀ i, 0 < x i) :
    ∃ u : α → ℕ, (∀ i, 0 < u i) ∧
      (∀ s t : Finset α, (∑ a ∈ s,x a)=(∑ a ∈ t,x a) ↔
        (∑ a ∈ s,u a)=(∑ a ∈ t,u a)) ∧
      (∀ s t : Finset α, (∑ a ∈ s,x a)<(∑ a ∈ t,x a) ↔
        (∑ a ∈ s,u a)<(∑ a ∈ t,u a)) := by
  classical
  obtain ⟨w,eq,lt⟩ := preserve x
  have pos : ∀ i, 0<w i := by
    intro i
    simpa using lt ∅ {i} (by simpa using xp i)
  let u := fun i => (w i).toNat
  have value : ∀ s : Finset α, ∑ i ∈ s,w i = ((∑ i ∈ s,u i : ℕ):ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,Int.natCast_add,ih]
      exact congrArg (· + ((∑ i ∈ s,u i : ℕ):ℤ)) (Int.toNat_of_nonneg (pos a).le).symm
  refine ⟨u,(fun i => by unfold u; have h := pos i; omega),?_,?_⟩
  · intro s t
    have a := value s
    have b := value t
    constructor
    · intro h
      have z := eq _ _ h
      omega
    · intro h
      rcases lt_trichotomy (∑ i ∈ s,x i) (∑ i ∈ t,x i) with q|q|q
      · have z := lt _ _ q
        omega
      · exact q
      · have z := lt _ _ q
        omega
  · intro s t
    have a := value s
    have b := value t
    constructor
    · intro h
      have z := lt _ _ h
      omega
    · intro h
      rcases lt_trichotomy (∑ i ∈ s,x i) (∑ i ∈ t,x i) with q|q|q
      · exact q
      · have z := eq _ _ q
        omega
      · have z := lt _ _ q
        omega

end
end EdgeReduction
#print axioms EdgeReduction.two
#print axioms EdgeReduction.bounds
#print axioms EdgeReduction.scale
#print axioms EdgeReduction.round_order
#print axioms EdgeReduction.indices
#print axioms EdgeReduction.exact_sum
#print axioms EdgeReduction.preserve
#print axioms EdgeReduction.integer_lengths

