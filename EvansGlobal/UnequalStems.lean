import TwoLargest

/-! A common total and two different stems. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {l a b : ℕ}

theorem EvenEnds.base_same (k : EvenEnds s W d t V r m l) :
    (base s d m).card=(base t r m).card := by
  rw [k.p.base_card,k.q.base_card,k.size,k.card]

theorem EvenEnds.on_tip (k : EvenEnds s W d t V r m l)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : d A≠d B) (a : d A=r A') (b : d B=r B') :
    gen A W=gen A' V ∧ (F A d-F A' r).natDegree≤m-(base s d m).card := by
  have nx : byStem s d m (d A)={A} := x.filt d ne
  have ny : byStem t r m (d A)={A'} := by
    rw [a];exact y.filt r (by rw [← a,← b];exact ne)
  have g := k.gen_each (d A)
  rw [nx,ny,sum_singleton,sum_singleton] at g
  refine ⟨g,?_⟩
  by_cases z : F A d=F A' r
  · simp [z]
  have h := k.class_bound (d A)
  dsimp only at h
  rw [arm_zero,arm_zero,nx,ny,prod_singleton,prod_singleton,card_singleton,one_mul] at h
  specialize h z
  have := x.size k.p.toPlot
  omega

theorem EvenEnds.two_unequal (k : EvenEnds s W d t V r m l)
    (n : s.card<3*m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : d A≠d B) (a : d A=r A') (b : d B=r B') : F s d=F t r := by
  obtain ⟨fa,da⟩ := k.on_tip x y ne a b
  obtain ⟨fb,db⟩ := k.on_tip x.rev y.rev ne.symm b a
  have h := gen_eq k.size k.equal
  rw [x.ordinary k.p.toPlot,y.ordinary k.q.toPlot,fa,fb] at h
  have j := ordinary_eq k.p.toPlot k.q.toPlot k.size (Finset.Subset.refl _) (Finset.Subset.refl _)
    (k.p.all_eq k.q.toPlot k.p.pos k.size k.equal 1 (by rw [one_mul];exact k.p.many))
  rw [x.weighted k.p.toPlot,y.weighted k.q.toPlot,fa,fb,← a,← b] at j
  have z := x.size k.p.toPlot
  have o := k.p.many
  have same := k.base_same
  have yb := (natDegree_sub_le _ _).trans <| max_le (F_degree (base s d m) d).le
    ((F_degree (base t r m) r).le.trans same.ge)
  have yh := (natDegree_sub_le _ _).trans <| max_le (gen_degree (base s d m) W)
    ((gen_degree (base t r m) V).trans same.ge)
  obtain ⟨e,_,f,g⟩ := pair_recover (by omega : 0<(base s d m).card) (by omega : (base s d m).card≤m)
    ne.symm yb yh ((F_normal _ _).value.trans (F_normal _ _).value.symm) da db
    (by rw [spec,F_spec,same]) (by rw [spec,F_spec,(mem_big.mp y.fst).2.2])
    (by rw [spec,F_spec,(mem_big.mp x.snd).2.2]) (by rw [spec,F_spec,(mem_big.mp x.fst).2.2])
    (add_right_cancel h) (add_right_cancel j)
  rw [k.p.full_factor,k.q.full_factor,x.tops,y.tops,prod_pair x.ne,prod_pair y.ne,e,f,g]

theorem EvenEnds.distinct_stems (k : EvenEnds s W d t V r m l)
    (ne : a≠b) (ha : (byStem s d m a).Nonempty) (hb : (byStem s d m b).Nonempty) :
    F s d=F t r := by
  by_cases n : 3*m≤s.card
  · have d0 : Disjoint (byStem s d m a) (byStem s d m b) :=
      disjoint_left.mpr fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
    have v := k.p.pack (union_subset (byStem_sub s d m a) (byStem_sub s d m b))
    rw [card_union_of_disjoint d0,add_mul] at v
    by_cases y : 2*((byStem s d m a).card*m)≤s.card
    · exact k.small_class n a ha y
    · exact k.small_class n b hb (by omega)
  · have same := k.size
    have left : (byStem t r m a).Nonempty := card_pos.mp ((k.freq a) ▸ card_pos.mpr ha)
    have right : (byStem t r m b).Nonempty := card_pos.mp ((k.freq b) ▸ card_pos.mpr hb)
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    obtain ⟨A',hA'⟩ := left
    obtain ⟨B',hB'⟩ := right
    obtain ⟨x,e⟩ := mem_filter.mp hA
    obtain ⟨y,f⟩ := mem_filter.mp hB
    obtain ⟨x',e'⟩ := mem_filter.mp hA'
    obtain ⟨y',f'⟩ := mem_filter.mp hB'
    have h : d A≠d B := by rw [e,f];exact ne
    have h' : r A'≠r B' := by rw [e',f'];exact ne
    exact k.two_unequal (by omega) (k.p.pair (by omega) x y (fun z => h (congrArg d z)))
      (k.q.pair (by omega) x' y' (fun z => h' (congrArg r z))) h (e.trans e'.symm) (f.trans f'.symm)

end
end Splits

#print axioms Splits.EvenEnds.base_same
#print axioms Splits.EvenEnds.on_tip
#print axioms Splits.EvenEnds.two_unequal
#print axioms Splits.EvenEnds.distinct_stems

