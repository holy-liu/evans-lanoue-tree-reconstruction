import Bridge

/-! A collection of arms at a single vertex. The same downward
weights remain valid on any subcollection. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

structure Plot (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop where
  lay : Layout s W d
  bound : Bound s d m
  valid : ∃ u, Good s W u

def rest (s : Finset α) (J : Finset (Finset α)) := s\gather J

theorem Peak.plot (x : Peak s u m) (g : Good s W u) (c : Central s u) :
    Plot s W (short s u) m :=
  ⟨g.layout (g.centroid (by have := x.pos;have := x.minor;omega) c),x.bound,u,g⟩

theorem Plot.width (p : Plot s W d m) (a : A ⊆ s) (z : 0<d A) : A.card≤m := by
  obtain ⟨T,h,i⟩ := above a z
  exact (card_le_card i).trans (p.bound T h)

theorem Plot.large (p : Plot s W d m) (a : A ⊆ s) (z : m<A.card) : W A=root s d A :=
  p.lay.large a fun _ k => (p.bound _ k).trans_lt z

theorem Plot.off (p : Plot s W d m) (a : A ⊆ s) (z : m<A.card) : d A=0 :=
  Nat.eq_zero_of_not_pos fun k => z.not_ge (p.width a k)

theorem Plot.tops (p : Plot s W d m) :
    big s d m=(arms s d).filter fun A => A.card=m := by
  ext T
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨a,z,e⟩
    obtain ⟨b,hb,sub⟩ := above a z
    have w := eq_of_subset_of_card_le sub ((p.bound b hb).trans_eq e.symm)
    exact ⟨w.symm ▸ hb,e⟩
  · rintro ⟨x,y⟩;exact ⟨arm_sub x,arm_pos x,y⟩

theorem Plot.to_arms (p : Plot s W d m) : big s d m ⊆ Splits.arms s d := by
  rw [p.tops];exact filter_subset _ _

theorem Plot.grove (p : Plot s W d m) : Grove s d := p.lay.toGrove

theorem Plot.remainder (p : Plot s W d m) (sub : J ⊆ arms s d) :
    rest s J=gather (arms s d\J) := by
  ext i
  rw [rest,mem_sdiff]
  constructor
  · rintro ⟨hi,off⟩
    obtain ⟨a,ha,l⟩ := p.grove.cover hi
    exact in_gather.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun n => off (part n l)⟩,l⟩
  · intro g
    obtain ⟨a,ha,l⟩ := in_gather.mp g
    obtain ⟨w,n⟩ := mem_sdiff.mp ha
    refine ⟨arm_sub w l,fun k => n ((p.grove.arm_subset sub w).mp ?_)⟩
    exact (p.grove.gather_eq sub (arm_pos w) (arm_sub w)).mpr (not_disjoint_iff.mpr ⟨i,l,k⟩)

theorem Plot.on_set (p : Plot s W d m) (sub : J ⊆ arms s d) : Plot (gather J) W d m := by
  obtain ⟨u,k⟩ := p.valid
  refine ⟨p.lay.on_arms sub,?_,_,k.on_subset (gather_sub sub)⟩
  rw [Bound,p.grove.subforest sub]
  exact fun A ha => p.bound _ (sub ha)

theorem Plot.on_rest (p : Plot s W d m) (sub : J ⊆ big s d m) : Plot (rest s J) W d m := by
  rw [p.remainder (sub.trans p.to_arms)]
  exact p.on_set sdiff_subset

theorem Plot.remaining (p : Plot s W d m) (sub : J ⊆ big s d m) :
    big (rest s J) d m=big s d m\J := by
  rw [(p.on_rest sub).tops,p.tops,p.remainder (sub.trans p.to_arms),p.grove.subforest sdiff_subset]
  ext
  simp only [mem_filter,mem_sdiff]
  tauto

theorem Plot.picked_card (p : Plot s W d m) (sub : J ⊆ big s d m) :
    (gather J).card=J.card*m := by
  rw [p.grove.size (sub.trans p.to_arms)]
  trans ∑ _ ∈ J,m
  · exact sum_congr rfl fun _ h => (mem_big.mp (sub h)).2.2
  · simp

theorem Plot.pack (p : Plot s W d m) (sub : J ⊆ big s d m) : J.card*m≤s.card :=
  (p.picked_card sub).ge.trans (card_le_card (gather_sub (sub.trans p.to_arms)))

theorem Plot.left_size (p : Plot s W d m) (sub : J ⊆ big s d m) :
    (rest s J).card=s.card-J.card*m := by
  rw [rest,card_sdiff_of_subset (gather_sub (sub.trans p.to_arms)),p.picked_card sub]

theorem Plot.factor_out (p : Plot s W d m) (sub : J ⊆ arms s d) :
    F s d=F (rest s J) d*∏ C ∈ J,F C d := by
  rw [p.grove.expand,p.remainder sub,p.grove.product sdiff_subset,prod_sdiff sub]

theorem Plot.neighbors (p : Plot s W d m) (sub : J ⊆ arms s d) :
    Apart (gather J) (rest s J) d := by
  rw [p.remainder sub]
  exact p.grove.apart (union_subset sub sdiff_subset) disjoint_sdiff_self_right

theorem Plot.stable (p : Plot s W d m) (g : Good s W u) (sub : A ⊆ s) (pos : 0<A.card)
    (outside : m<(s\A).card) : u A=d A := by
  have x : Proper s A := ⟨card_pos.mp pos,sub,fun k => by
    rw [sdiff_eq_empty_iff_subset.mpr k,card_empty] at outside;omega⟩
  rw [(p.lay.project g).project _ x,p.off sdiff_subset outside,add_zero]

theorem Plot.sides (p : Plot s W d m) (g : Good s W u) (pos : 0<m) (n : m+m<s.card) :
    big s u m=big s d m := by
  ext T
  rw [mem_big,mem_big]
  by_cases h : T ⊆ s ∧ T.card=m
  · rw [p.stable g h.1 (pos.trans_eq h.2.symm) (by rw [card_sdiff_of_subset h.1,h.2];omega)]
  · tauto


end
end Splits

#print axioms Splits.Peak.plot
#print axioms Splits.Plot.width
#print axioms Splits.Plot.large
#print axioms Splits.Plot.off
#print axioms Splits.Plot.tops
#print axioms Splits.Plot.to_arms
#print axioms Splits.Plot.grove
#print axioms Splits.Plot.remainder
#print axioms Splits.Plot.on_set
#print axioms Splits.Plot.on_rest
#print axioms Splits.Plot.remaining
#print axioms Splits.Plot.picked_card
#print axioms Splits.Plot.pack
#print axioms Splits.Plot.left_size
#print axioms Splits.Plot.factor_out
#print axioms Splits.Plot.neighbors
#print axioms Splits.Plot.stable
#print axioms Splits.Plot.sides

