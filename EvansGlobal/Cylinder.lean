import BlockFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A minimal separating cylinder gives a bounded sign test. The
proper subcylinders cancel when the product is expanded. -/

open Finset UniformOrders FirstCut
namespace RecordGap
noncomputable section

def coin (A : Finset ℕ) (x y : Record) :=
  ∏ i ∈ A, (2*(matchAt x y i:ℝ)+(-1))

theorem magnitude (A : Finset ℕ) (x y : Record) : |coin A x y|=1 := by
  rw [coin,Finset.abs_prod]
  refine prod_eq_one fun i _ => ?_
  unfold matchAt
  split <;> norm_num

theorem flip (A : Finset ℕ) (x y : Record) :
    coin A x y = ∑ B ∈ A.powerset,
      (2:ℝ)^B.card * (-1)^(A\B).card * hit B x y := by
  rw [coin]
  erw [prod_add (fun i => 2*(matchAt x y i:ℝ)) (fun _ => (-1:ℝ)) A]
  refine sum_congr rfl fun B _ => ?_
  rw [prod_mul_distrib,prod_const,prod_const,hit,Nat.cast_prod]
  ring

variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {W : Finset α → ℝ} {V : Finset β → ℝ}
    {A : Finset ℕ} {x : Record}

theorem expand (s : Finset α) (W : Finset α → ℝ) (A : Finset ℕ) (x : Record) :
    raw s W (coin A x) = ∑ B ∈ A.powerset,
      (2:ℝ)^B.card * (-1)^(A\B).card * freq s W B x := by
  unfold raw
  simp_rw [flip]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [freq,Nat.cast_sum,mul_sum]

theorem survive (eq : ∀ B ⊂ A,freq s W B x = freq t V B x) :
    raw s W (coin A x)-raw t V (coin A x) =
    (2:ℝ)^A.card * ((freq s W A x:ℝ) - freq t V A x) := by
  rw [expand,expand,← sum_sub_distrib,sum_eq_single_of_mem A (mem_powerset_self _)]
  · simp [mul_sub]
  · intro B h ne
    rw [eq B (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,ne⟩),sub_self]

theorem separated_multiples {i j d : ℕ} (di : d ∣ i) (dj : d ∣ j) (ne : i≠j) :
    (d:ℝ) ≤ |(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne ne with h|h
  · have b := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dj di)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    have q : (d:ℝ) ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast b
    rwa [Nat.cast_sub h.le] at q
  · have b := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub di dj)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    have q : (d:ℝ) ≤ ((i-j:ℕ):ℝ) := by exact_mod_cast b
    rwa [Nat.cast_sub h.le] at q

theorem gap {n : ℕ} (cs : s.card=n) (ct : t.card=n)
    (cap : ∀ i ∈ A, i ≤ n) (ne : freq s W A x≠freq t V A x) :
    ∃ B ⊆ A, (2:ℝ)^n ≤ 2*|raw s W (coin B x)-raw t V (coin B x)| := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : ∀ B ⊂ A,freq s W B x=freq t V B x
    · obtain ⟨d,bd,dv⟩ := common A n cap
      have u := separated_multiples (dv _ W x cs) (dv _ V x ct) ne
      refine ⟨A,Subset.rfl,?_⟩
      rw [survive e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^A.card)]
      calc
        _ ≤ (2:ℝ)^(A.card+1)*d := by exact_mod_cast bd
        _ = 2*(2^A.card*(d:ℝ)) := by rw [pow_succ];ring
        _ ≤ _ := by gcongr
    push Not at e
    obtain ⟨B,h,z⟩ := e
    obtain ⟨C,w,k⟩ := ih B h (fun i hi => cap _ (h.1 hi)) z
    exact ⟨C,w.trans h.1,k⟩

end
end RecordGap

#print axioms RecordGap.magnitude
#print axioms RecordGap.flip
#print axioms RecordGap.expand
#print axioms RecordGap.survive
#print axioms RecordGap.separated_multiples
#print axioms RecordGap.gap

