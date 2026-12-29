import Crown
import FollowStart

/-! The polynomial of the deepest starts factors by arms. Only
coefficients with at least two initial leaves are read directly
from an ordinary span. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

theorem extensions_one (s : Finset α) (W : Lengths α) (A : Finset α) :
    (extensions s W A).eval 1=((1+X)^W A:K) := by
  rw [extensions,gen,eval_finsetSum,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [term,Z]
  · intro D _ n
    simp [term,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr n))]

theorem deep_nonzero (x : i ∈ A) (h : root A d {i}=M) : deep d M A≠0 := by
  have a : ((A.powersetCard 1).filter (fun T => root A d T=M)).Nonempty :=
    ⟨{i},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr x,card_singleton _⟩,h⟩⟩
  have w : ((deep d M A).eval 1).eval 0=(((A.powersetCard 1).filter
      (fun T => root A d T=M)).card:ℚ) := by
    rw [deep,rootedAnchors,anchors,one_mul,← sum_filter,eval_finsetSum,eval_finsetSum]
    trans ∑ _ ∈ (A.powersetCard 1).filter (fun T => root A d T=M),(1:ℚ)
    · exact sum_congr rfl fun T _ => by simp [extensions_one]
    · simp
  intro e
  rw [e,eval_zero,eval_zero] at w
  exact (by exact_mod_cast (card_pos.mpr a).ne' : (((A.powersetCard 1).filter
    (fun T => root A d T=M)).card:ℚ)≠0) w.symm

theorem Crown.attained (p : Crown s W d m) (hi : i ∈ s) (h : root s d {i}=M) :
    ∃ A ∈ big s d m,deep d M A≠0 := by
  obtain ⟨A,a,x⟩ := p.grove.cover hi
  rw [p.root_tip a (singleton_subset_iff.mpr x)] at h
  exact ⟨A,p.arms_eq ▸ a,deep_nonzero x h⟩

theorem Plot.seed_factors (p : Plot s W d m) (h : Ceiling s d M)
    (sub : I ⊆ big s d m) :
    seeds (gather I) d M=∏ A ∈ I,(Polynomial.C (deep d M A)*X+Polynomial.C (F A d)) := by
  induction I using Finset.induction_on with
  | empty =>
      ext j
      rw [seeds_coeff,prod_empty]
      by_cases z : j=0
      · subst j;simp [gather,rooted_zero]
      have v : (gather (∅ : Finset (Finset α))).powersetCard j=∅ := by
        apply powersetCard_eq_empty.mpr
        simp [gather,Nat.pos_of_ne_zero z]
      rw [rootedAnchors,anchors,v,sum_empty,coeff_one,if_neg z]
  | @insert A I n ih =>
      have l := sub (mem_insert_self _ _)
      have t := (subset_insert A I).trans sub
      have x := p.lower_tip h l
      have y := p.lower h (t.trans p.to_arms)
      have w := p.grove.peel (sub.trans p.to_arms) n
      rw [show gather (insert A I)=A∪gather I from biUnion_insert,
        w.seeds_mul p.lay.empty x y,prod_insert n,seed_arm x (mem_big.mp l).2.1,ih t]

def deepProducts (d : Lengths α) (M : ℕ) (I : Finset (Finset α)) (j : ℕ) :=
  ∑ J ∈ I.powersetCard j,(∏ A ∈ J,deep d M A)*∏ A ∈ I\J,F A d

theorem Crown.products (p : Crown s W d m) (h : Ceiling s d M) (j : ℕ) :
    rootedAnchors s d M j=deepProducts d M (big s d m) j := by
  have e := p.seed_factors h (Finset.Subset.refl _)
  rw [p.total_set] at e
  rw [← seeds_coeff,e,deepProducts]
  erw [Finset.prod_add (fun A => Polynomial.C (deep d M A)*X)
    (fun A => Polynomial.C (F A d)) (big s d m),finsetSum_coeff,← sum_sizes]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,coeff_mul_C,coeff_C_mul_X_pow]
  simp [eq_comm,ite_mul]

theorem Crown.read_many (p : Crown s W d m) (h : Ceiling s d M)
    (le : 2≤j) (js : j≤s.card) (f : Probe) :
    nu s W (startTest s.card j M f)=f (deepProducts d M (big s d m) j) := by
  rw [start_obs _ _ _ js,h.matches p.lay le,p.products h]

end
end Splits

#print axioms Splits.extensions_one
#print axioms Splits.deep_nonzero
#print axioms Splits.Crown.attained
#print axioms Splits.Plot.seed_factors
#print axioms Splits.Crown.products
#print axioms Splits.Crown.read_many

