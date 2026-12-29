import Reduction

/-! Depth bounds and equality in the upper bound on a rooted span.
Two leaves in the same arm share its strictly positive stem. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

def Ceiling (s : Finset α) (d : Lengths α) (M : ℕ) :=
  ∀ i ∈ s,root s d {i}≤M

theorem root_step_le (s : Finset α) (d : Lengths α) (i : α) (A : Finset α) :
    root s d (insert i A)≤root s d {i}+root s d A := by
  rw [root,root,root,← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  simp only [disjoint_insert_left,disjoint_singleton_left]
  split_ifs <;> first | omega | tauto

theorem root_step_lt (e : B ∈ cuts s d) (ib : i ∈ B) (hit : ¬Disjoint A B) :
    root s d (insert i A)<root s d {i}+root s d A := by
  rw [root,root,root,← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨B,e,?_⟩
  · intro T _
    simp only [disjoint_insert_left,disjoint_singleton_left]
    split_ifs <;> first | omega | tauto
  · have := (mem_cuts.mp e).2
    simp [disjoint_insert_left,ib,hit,this]

theorem Ceiling.bound (p : Ceiling s d M) (x : A ⊆ s) :
    root s d A≤A.card*M := by
  induction A using Finset.induction_on with
  | empty => simp [root_empty]
  | @insert i A h ih =>
    rw [card_insert_of_notMem h,Nat.succ_mul,Nat.add_comm]
    exact (root_step_le _ _ _ _).trans
      (Nat.add_le_add (p i (x (mem_insert_self _ _))) (ih ((subset_insert i A).trans x)))

theorem Ceiling.below_top (p : Ceiling s d M) (b : B ∈ cuts s d)
    (sub : A ⊆ B) (k : 2≤A.card) : root s d A<A.card*M := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<A.card)
  have j := (mem_cuts.mp b).1
  have y : ¬Disjoint (A.erase i) B := by
    obtain ⟨w,hw⟩ := card_pos.mp (by rw [card_erase_of_mem hi];omega : 0<(A.erase i).card)
    exact not_disjoint_iff.mpr ⟨w,hw,sub (mem_of_mem_erase hw)⟩
  have x := root_step_lt b (sub hi) y
  rw [insert_erase hi] at x
  refine x.trans_le ((Nat.add_le_add (p _ (j (sub hi)))
    (p.bound ((erase_subset i A).trans (sub.trans j)))).trans_eq ?_)
  rw [Nat.add_comm,← Nat.succ_mul,card_erase_of_mem hi]
  congr 1;omega

theorem Ceiling.through (p : Ceiling s d M) (q : Layout s W d)
    (_sub : A ⊆ s) (k : 2≤A.card) (z : root s d A=A.card*M)
    (x : A ⊆ B) (y : B ⊆ s) : W B=root s d B := by
  apply q.through y
  exact fun C hc h => (p.below_top (mem_cuts.mpr ⟨arm_sub hc,arm_pos hc⟩)
    (x.trans h) k).ne z

theorem Apart.left_root (h : Apart A B d) (e : d ∅=0) (x : C ⊆ A) :
    root (A∪B) d C=root A d C := by
  simpa only [union_empty,root_empty,add_zero] using h.add e x (empty_subset _)

theorem Apart.right_root (h : Apart A B d) (e : d ∅=0) (x : C ⊆ B) :
    root (A∪B) d C=root B d C := by
  simpa only [empty_union,root_empty,zero_add] using h.add e (empty_subset _) x

theorem Plot.root_subset (p : Plot s W d m) (sub : I ⊆ arms s d) (x : C ⊆ gather I) :
    root s d C=root (gather I) d C := by
  have h := (p.neighbors sub).left_root p.lay.empty x
  rw [rest,union_sdiff_of_subset (gather_sub sub)] at h
  exact h

theorem Plot.root_tip (p : Plot s W d m) (h : A ∈ arms s d) (x : C ⊆ A) :
    root s d C=root A d C := by
  have e := (p.grove.beside h).left_root p.lay.empty x
  rw [union_sdiff_of_subset (arm_sub h)] at e
  exact e

theorem Plot.lower (p : Plot s W d m) (h : Ceiling s d M) (sub : I ⊆ arms s d) :
    Ceiling (gather I) d M := by
  intro i hi
  rw [← p.root_subset sub (singleton_subset_iff.mpr hi)]
  exact h _ (gather_sub sub hi)

theorem Plot.lower_tip (p : Plot s W d m) (h : Ceiling s d M) (x : A ∈ big s d m) :
    Ceiling A d M := by
  intro i hi
  rw [← p.root_tip (p.to_arms x) (singleton_subset_iff.mpr hi)]
  exact h _ ((mem_big.mp x).1 hi)

end
end Splits

#print axioms Splits.root_step_le
#print axioms Splits.root_step_lt
#print axioms Splits.Ceiling.bound
#print axioms Splits.Ceiling.below_top
#print axioms Splits.Ceiling.through
#print axioms Splits.Apart.left_root
#print axioms Splits.Apart.right_root
#print axioms Splits.Plot.root_subset
#print axioms Splits.Plot.root_tip
#print axioms Splits.Plot.lower
#print axioms Splits.Plot.lower_tip

