import Crown
import Pivot

/-! When all arms have m leaves and the prefix has more than m leaves,
a gain equal to the maximum depth singles out an untouched whole arm. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

theorem anchors_congr {U : Lengths α} (z : ∀ A ⊆ s,W A=U A) :
    anchors s W M j=anchors s U M j := by
  refine sum_congr rfl fun A hA => ?_
  have x := (mem_powersetCard.mp hA).1
  rw [z A x]
  split
  · rw [extensions,extensions,gen,gen]
    exact sum_congr rfl fun B hb =>
      by rw [z _ (union_subset x ((mem_powerset.mp hb).trans sdiff_subset))]
  · rfl

theorem Plot.add_arm (p : Plot s W d m) (n : m+m<s.card) (x : A ∈ big s d m)
    (h : B ⊆ A) : incSpan (s\A) W B=root A d B := by
  have a := (mem_big.mp x).1
  have c : m<(s\A).card := by rw [card_sdiff_of_subset a,(mem_big.mp x).2.2];omega
  have v := p.grove.beside (p.to_arms x)
  have w := v.add p.lay.empty h (Finset.Subset.refl _)
  have y := v.right_root p.lay.empty (Finset.Subset.refl _)
  rw [union_sdiff_of_subset a] at w y
  rw [incSpan,p.large (union_subset sdiff_subset (h.trans a))
    (c.trans_le (card_le_card subset_union_left)),p.large sdiff_subset c,union_comm,w,y,
    Nat.add_sub_cancel]

theorem Crown.off_gain (p : Crown s W d m) (n : m+m<s.card) (h : Ceiling s d M)
    (x : A ∈ s.powersetCard m) (off : A ∉ big s d m) (hi : i ∈ A) :
    incSpan (s\A) W {i}<M := by
  obtain ⟨a,c⟩ := mem_powersetCard.mp x
  obtain ⟨B,hb,z⟩ := p.grove.cover (a hi)
  have hit : ¬Disjoint (s\A) B := by
    intro dis
    rw [p.arms_eq] at hb
    have k : B ⊆ A := by
      intro j hj
      by_contra l
      exact disjoint_left.mp dis (mem_sdiff.mpr ⟨(mem_big.mp hb).1 hj,l⟩) hj
    have e := eq_of_subset_of_card_le k (c.le.trans_eq (mem_big.mp hb).2.2.symm)
    exact off (e ▸ hb)
  have b : B ∈ cuts s d := mem_cuts.mpr ⟨arm_sub hb,arm_pos hb⟩
  have t := root_step_lt b z hit
  have g := h _ (a hi)
  have y : m<(s\A).card := by rw [card_sdiff_of_subset a,c];omega
  rw [incSpan,p.large (union_subset sdiff_subset (singleton_subset_iff.mpr (a hi)))
    (y.trans_le (card_le_card subset_union_left)),p.large sdiff_subset y,union_comm,singleton_union]
  have f := root_mono s d (subset_insert i (s\A))
  omega

theorem Crown.gain_pivot (p : Crown s W d m) (n : m+m<s.card) (h : Ceiling s d M)
    (f : Probe) (g : Record → ℝ) :
    nu s W (pivotTest m M f s.card g)=
      ∑ A ∈ big s d m,f (deep d M A)*nu (s\A) W g := by
  rw [pivot_obs _ _ _ _ p.pos (by omega)]
  trans ∑ A ∈ big s d m,f (anchors A (incSpan (s\A) W) M 1)*nu (s\A) W g
  · symm
    refine sum_subset (fun A ha => mem_powersetCard.mpr
      ⟨(mem_big.mp ha).1,(mem_big.mp ha).2.2⟩) ?_
    intro A ha off
    have w : anchors A (incSpan (s\A) W) M 1=0 := by
      rw [anchors,powersetCard_one,sum_map]
      refine sum_eq_zero fun i hi => ?_
      exact if_neg (by rw [one_mul];exact (p.off_gain n h ha off hi).ne)
    rw [w,map_zero,zero_mul]
  · refine sum_congr rfl fun A ha => ?_
    rw [anchors_congr (fun B hB => p.add_arm n ha hB)]
    rfl

theorem Crown.mark_steps (p : Crown s W d m) (h : Ceiling s d M) (f : Probe) :
    Steps s W m (big s d m) (fun A => f (deep d M A)) (pivotTest m M f) := by
  intro J sub n g
  rw [(p.leftover sub).gain_pivot n (p.lower_rest h sub),p.remaining sub]

end
end Splits

#print axioms Splits.anchors_congr
#print axioms Splits.Plot.add_arm
#print axioms Splits.Crown.off_gain
#print axioms Splits.Crown.gain_pivot
#print axioms Splits.Crown.mark_steps

