import TwoLargest

/-! Unoriented cuts on a retained forest. Downward and opposite
contributions are counted separately, even at a balanced edge. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch


theorem mix_as_sum (s : Finset α) (W d : Lengths α) (j : ℕ) (g : Record → ℝ) :
    mix s W d j g=∑ C ∈ big s d j,(d C:ℝ)*nu C W g := by
  exact sum_big s d j _ (by intro C _ _ z;simp [z])

theorem Apart.mix_add (z : Apart A B d) (pos : 0<j) (W : Lengths α) (g : Record → ℝ) :
    mix (A∪B) W d j g=mix A W d j g+mix B W d j g := by
  have v : big (A∪B) d j=big A d j∪big B d j := by
    ext T
    simp only [mem_big,mem_union]
    exact ⟨fun h => (z.2 _ h.1 h.2.1).imp (fun l => ⟨l,h.2⟩) (fun r => ⟨r,h.2⟩),
      fun h => h.elim (fun l => ⟨l.1.trans subset_union_left,l.2⟩)
        (fun r => ⟨r.1.trans subset_union_right,r.2⟩)⟩
  have e : Disjoint (big A d j) (big B d j) := by
    refine disjoint_left.mpr fun T x y => ?_
    obtain ⟨a,_,k⟩ := mem_big.mp x
    obtain ⟨u,hu⟩ := card_pos.mp (pos.trans_eq k.symm)
    exact disjoint_left.mp z.1 (a hu) ((mem_big.mp y).1 hu)
  rw [mix_as_sum,mix_as_sum,mix_as_sum,v,sum_union e]

theorem Plot.both_sides (p : Plot s W d m) (pos : 0<j) (kp : 0<k) (size : s.card=j+k)
    (g : Record → ℝ) :
    nu s W (cutTest (j+k) j (fun _ => g))=mix s W d j g+
      ∑ C ∈ big s d k,(d C:ℝ)*nu (s\C) W g := by
  obtain ⟨u,q⟩ := p.valid
  have v := p.lay.project q
  rw [← size,q.select _ pos (by omega),mix]
  trans ∑ C ∈ s.powersetCard j,((d C:ℝ)*nu C W g+(d (s\C):ℝ)*nu C W g)
  · refine sum_congr rfl fun C hc => ?_
    obtain ⟨a,b⟩ := mem_powersetCard.mp hc
    have pr : Proper s C := ⟨card_pos.mp (pos.trans_eq b.symm),a,
      fun h => by have := card_le_card h;omega⟩
    rw [v.project C pr,Nat.cast_add,add_mul]
  rw [sum_add_distrib]
  congr 1
  have e : s.card-k=j := by omega
  conv => lhs;rw [← e,complements s k (by omega)]
  refine Eq.trans ?_ (sum_big s d k (fun C => (d C:ℝ)*nu (s\C) W g)
    (by intro C _ _ z;simp [z]))
  exact sum_congr rfl fun C hc => by
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hc).1]

theorem Plot.mix_down (p : Plot s W d m) (sub : J ⊆ big s d m)
    (pos : 0<j) (g : Record → ℝ) :
    mix (retain s d m J) W d j g=
      mix (base s d m) W d j g+∑ C ∈ J,mix C W d j g := by
  have q := p.keep_plot J
  have h := q.to_arms
  rw [p.keep_big sub] at h
  have c := q.neighbors h
  have e : retain s d m J=gather J∪rest (retain s d m J) J :=
    (union_sdiff_of_subset (gather_sub h)).symm
  have v (I : Finset (Finset α)) (i : I ⊆ big s d m) :
      mix (gather I) W d j g=∑ C ∈ I,mix C W d j g := by
    induction I using Finset.induction_on with
    | empty =>
        have u : big (gather (∅ : Finset (Finset α))) d j=∅ := by
          apply eq_empty_of_forall_notMem
          intro T hT
          obtain ⟨a,_,b⟩ := mem_big.mp hT
          simp [gather] at a
          rw [a,card_empty] at b;omega
        rw [mix_as_sum,u,sum_empty,sum_empty]
    | @insert T I n ih =>
        rw [show gather (insert T I)=T∪gather I from biUnion_insert,
          (p.grove.peel (i.trans p.to_arms) n).mix_add pos,
          ih ((subset_insert _ _).trans i),sum_insert n]
  have w := c.mix_add pos W g
  rw [← e,keep_rest sub,v J sub,add_comm] at w
  exact w

theorem mix_whole (s : Finset α) (W d : Lengths α) (g : Record → ℝ) :
    mix s W d s.card g=(d s:ℝ)*nu s W g := by rw [mix,powersetCard_self,sum_singleton]

end
end Splits

#print axioms Splits.mix_as_sum
#print axioms Splits.Apart.mix_add
#print axioms Splits.Plot.both_sides
#print axioms Splits.Plot.mix_down
#print axioms Splits.mix_whole

