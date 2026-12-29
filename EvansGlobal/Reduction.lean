import PositiveBase
import WholePair
import ClassCount

/-! Reduction to a vertex covered exactly by maximum arms with common
size, total and stem. No restriction on depth or internal edge values. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a b : ℕ}

theorem Comparison.missing (k : Comparison s W d t V r m)
    (x : A ∈ big s d m) (y : A' ∈ big t r m)
    (h : nu (s\A) W=nu (t\A') V) : gen (s\A) W=gen (t\A') V := by
  apply gen_eq _ h
  rw [card_sdiff_of_subset (mem_big.mp x).1,card_sdiff_of_subset (mem_big.mp y).1,
    (mem_big.mp x).2.2,(mem_big.mp y).2.2,k.size]

theorem Comparison.close_marks (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : whole W d A≠whole W d B)
    (a : whole W d A=whole V r A') (b : whole W d B=whole V r B') : F s d=F t r := by
  obtain ⟨da,ha⟩ := k.one_mark x y ne a b
  obtain ⟨db,hb⟩ := k.one_mark x.rev y.rev ne.symm b a
  have v := k.named_deck x y ha hb
  obtain ⟨base_eq,mul⟩ := v.base_poly
  rw [x.shifted_pair,y.shifted_pair] at mul
  have e := gen_eq v.same_size v.base_law
  have ja := k.missing x.fst y.fst ha
  have jb := k.missing x.snd y.snd hb
  rw [x.retained k.p.toPlot,y.retained k.q.toPlot,e,← base_eq,singleModel,singleModel] at ja
  rw [x.rev.retained k.p.toPlot,y.rev.retained k.q.toPlot,e,← base_eq,singleModel,singleModel] at jb
  have m0 := k.weighted_arm
  rw [x.tops,y.tops,sum_pair x.ne,sum_pair y.ne,← da,← db] at m0
  have c : (d A:P)*F A d+(d B:P)*F B d=(d A:P)*F A' r+(d B:P)*F B' r := by
    apply mul_left_cancel₀ (base_nz v.present)
    linear_combination (d A:P)*jb+(d B:P)*ja-m0
  have p := weighted_total k.p.pos (mem_big.mp x.fst).2.1 (mem_big.mp x.snd).2.1
    (by rw [F_spec,(mem_big.mp y.fst).2.2]) (by rw [F_spec,(mem_big.mp x.snd).2.2]) mul c
  rw [k.p.full_factor,k.q.full_factor,base_eq,x.tops,y.tops,prod_pair x.ne,prod_pair y.ne,p]

theorem Comparison.different_ends (k : Comparison s W d t V r m)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  by_cases n : 3*m≤s.card
  · exact k.two_values n ne i j
  have same := k.size
  obtain ⟨A',hA'⟩ := card_pos.mp ((k.visible a).mp i)
  obtain ⟨B',hB'⟩ := card_pos.mp ((k.visible b).mp j)
  obtain ⟨A,hA⟩ := card_pos.mp i
  obtain ⟨B,hB⟩ := card_pos.mp j
  obtain ⟨x,e⟩ := mem_filter.mp hA
  obtain ⟨y,f⟩ := mem_filter.mp hB
  obtain ⟨x',e'⟩ := mem_filter.mp hA'
  obtain ⟨y',f'⟩ := mem_filter.mp hB'
  have h : whole W d A≠whole W d B := by rw [e,f];exact ne
  have h' : whole V r A'≠whole V r B' := by rw [e',f'];exact ne
  exact k.close_marks (k.p.pair (by omega) x y (fun z => h (congrArg (whole W d) z)))
    (k.q.pair (by omega) x' y' (fun z => h' (congrArg (whole V r) z))) h
    (e.trans e'.symm) (f.trans f'.symm)

theorem Comparison.reduce (k : Comparison s W d t V r m) (ne : F s d≠F t r) :
    ∃ l a,UniformEnds s W d t V r m l a ∧ base s d m=∅ := by
  obtain ⟨A,hA⟩ := k.p.seen
  have i : 0<(ends s W d m (whole W d A)).card := card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  have q : EvenEnds s W d t V r m (whole W d A) := by
    refine ⟨k,?_,?_⟩
    · intro C hc
      by_contra h
      exact ne (k.different_ends h (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩) i)
    · intro C hc
      by_contra h
      exact ne (k.different_ends h ((k.visible _).mpr
        (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩)) i)
  have j : (byStem s d m (d A)).Nonempty := ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  have u : UniformEnds s W d t V r m (whole W d A) (d A) := by
    refine ⟨q,?_,?_⟩
    · intro C hc
      by_contra h
      exact ne (q.distinct_stems h ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩ j)
    · intro C hc
      by_contra h
      have g : (byStem s d m (r C)).Nonempty := by
        rw [← card_pos,q.freq]
        exact card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩
      exact ne (q.distinct_stems h g j)
  refine ⟨_,_,u,not_nonempty_iff_eq_empty.mp ?_⟩
  exact fun h => ne (u.positive_base (card_pos.mpr h))

end
end Splits

#print axioms Splits.Comparison.missing
#print axioms Splits.Comparison.close_marks
#print axioms Splits.Comparison.different_ends
#print axioms Splits.Comparison.reduce

