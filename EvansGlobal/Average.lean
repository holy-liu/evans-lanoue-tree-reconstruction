import Comparison
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact uniform averages with all multiplicities. Laws act on arbitrary
test functions, so that weighted selections and tensor products remain
linear operations. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


abbrev Obs (X : Type) := (X → ℝ) → ℝ

def nu (s : Finset α) (W : Lengths α) : Obs Record :=
  fun g => law s W g / (s.card.factorial:ℝ)

theorem fact_ne (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n

theorem integrate (s : Finset α) (W : Lengths α) (g : Record → ℝ) :
    raw s (val W) g=(s.card.factorial:ℝ)*nu s W g := by
  unfold nu law
  exact (mul_div_cancel₀ _ (fact_ne _)).symm

theorem same_nu (n : s.card=t.card) :
    law s W=law t V ↔ nu s W=nu t V := by
  constructor
  · intro h
    funext g
    rw [nu,nu,h,n]
  · intro h
    funext g
    rw [law,law,integrate,integrate,h,n]

theorem nu_const (s : Finset α) (W : Lengths α) (c : ℝ) :
    nu s W (fun _ => c)=c := by
  rw [nu,law,raw,sum_const,nsmul_eq_mul,UniformOrders.card]
  exact mul_div_cancel_left₀ _ (fact_ne _)

theorem nu_mass (s : Finset α) (W : Lengths α) : nu s W (fun _ => 1)=1 := nu_const _ _ _

theorem nu_full (s : Finset α) (W : Lengths α) (g : ℝ → Record → ℝ) :
    nu s W (fun r => g (r s.card) r) = nu s W (g (W s)) := by
  unfold nu law raw
  refine congrArg (· / (s.card.factorial:ℝ)) (sum_congr rfl fun l hl => ?_)
  have a : trace (val W) l s.card = (W s:ℝ) := by
    rw [trace,← len hl,List.take_length,(UniformOrders.mem.mp hl).2,val]
  simp only [a]

theorem total_observed (n : s.card=t.card) (h : nu s W=nu t V) : W s=V t := by
  have z (s : Finset α) (W : Lengths α) : nu s W (fun r => r s.card)=W s := by
    rw [nu_full s W (fun x _ => x),nu_const]
  have y : nu t V (fun r => r t.card)=V t := by
    rw [nu_full t V (fun x _ => x),nu_const]
  have a := z s W
  rw [n] at a
  rw [h,y] at a
  exact (Nat.cast_injective (R:=ℝ) a).symm

def all_test (n : ℕ) (f : ℕ → ℕ → ℝ) (r : Record) :=
  ∑ k ∈ range (n+1),(n.choose k:ℝ)*f k ⌊r k⌋₊

theorem nu_all (s : Finset α) (W : Lengths α) (f : ℕ → ℕ → ℝ) :
    nu s W (all_test s.card f) = ∑ A ∈ s.powerset,f A.card (W A) := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm]
  have e := all_subsets s (fun A => f A.card (W A))
  refine Eq.trans ?_ e
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
  have n : k≤l.length := (Nat.le_of_lt_succ (mem_range.mp hk)).trans_eq (len hl).symm
  have nd : (l.take k).Nodup := (UniformOrders.mem.mp hl).1.take
  rw [List.toFinset_card_of_nodup nd,List.length_take,min_eq_left n,trace,val]
  simp

def size_test (n k : ℕ) (f : ℕ → ℝ) (r : Record) :=
  (n.choose k:ℝ)*f ⌊r k⌋₊

theorem nu_size (s : Finset α) (W : Lengths α) (k : ℕ) (hk : k ≤ s.card)
    (f : ℕ → ℝ) :
    nu s W (size_test s.card k f)=∑ A ∈ s.powersetCard k,f (W A) := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm]
  have h := first_sum s k hk (fun a => f (W a))
  rw [mul_sum] at h
  simpa [size_test,trace,val] using h

def asLinear (s : Finset α) (W : Lengths α) : (Record → ℝ) →ₗ[ℝ] ℝ where
  toFun := nu s W
  map_add' := by
    intro f g
    simp [nu,law,raw,sum_add_distrib,add_div]
  map_smul' := by
    intro c f
    simp [nu,law,raw,← mul_sum,mul_div_assoc]

end
end Splits

#print axioms Splits.fact_ne
#print axioms Splits.integrate
#print axioms Splits.same_nu
#print axioms Splits.nu_const
#print axioms Splits.nu_mass
#print axioms Splits.nu_full
#print axioms Splits.total_observed
#print axioms Splits.nu_all
#print axioms Splits.nu_size
#print axioms Splits.asLinear

