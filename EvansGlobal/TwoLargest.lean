import Retained

/-! Naming the two maximum arms is unambiguous when fewer than
three can fit and their marks differ. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

structure TopPair (s : Finset α) (d : Lengths α) (m : ℕ) (A B : Finset α) : Prop where
  ne : A≠B
  tops : big s d m={A,B}

theorem Plot.two_limit (p : Plot s W d m) (n : s.card<3*m) :
    (big s d m).card≤2 := by
  by_contra! l
  exact n.not_ge ((Nat.mul_le_mul_right m l).trans (p.pack (Finset.Subset.refl _)))

theorem Plot.pair (p : Plot s W d m) (n : s.card<3*m)
    (a : A ∈ big s d m) (b : B ∈ big s d m) (ne : A≠B) : TopPair s d m A B := by
  refine ⟨ne,(eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b)) ?_).symm⟩
  rw [card_pair ne]
  exact p.two_limit n

namespace TopPair
variable {a b : ℕ}

theorem rev (x : TopPair s d m A B) : TopPair s d m B A :=
  ⟨x.ne.symm,x.tops.trans (pair_comm _ _)⟩

theorem fst (x : TopPair s d m A B) : A ∈ big s d m := by
  rw [x.tops];exact mem_insert_self _ _

theorem snd (x : TopPair s d m A B) : B ∈ big s d m := x.rev.fst

theorem card (x : TopPair s d m A B) : (big s d m).card=2 := by
  rw [x.tops,card_pair x.ne]

theorem size (x : TopPair s d m A B) (p : Plot s W d m) :
    s.card=(base s d m).card+2*m := by
  exact p.base_total.trans (by rw [x.card])

theorem filt (x : TopPair s d m A B) (f : Finset α → ℕ) (ne : f A≠f B) :
    (big s d m).filter (fun C => f C=f A)={A} := by
  ext C
  simp only [x.tops,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|h,e⟩
    · exact h
    · subst C;exact (ne e.symm).elim
  · rintro rfl;exact ⟨.inl rfl,rfl⟩

theorem without (x : TopPair s d m A B) : s\A=retain s d m {B} := by
  have h : big s d m\{B}={A} := by
    rw [x.tops]
    ext C
    simp only [mem_sdiff,mem_singleton,mem_insert]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨.inl e,fun z => x.ne (e.symm.trans z)⟩⟩
  rw [retain,h]
  simp [rest,gather]

theorem ordinary (x : TopPair s d m A B) (p : Plot s W d m) :
    gen s W=pairModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d)+
      (gen A W+gen B W) := by
  have h := p.keep_two x.fst x.snd x.ne
  rw [← x.tops,retain_all] at h
  exact h

theorem retained (x : TopPair s d m A B) (p : Plot s W d m) :
    gen (s\A) W=singleModel (gen (base s d m) W) (F (base s d m) d) (F B d)+gen B W := by
  rw [x.without,p.keep_one x.snd]

theorem weighted (x : TopPair s d m A B) (p : Plot s W d m) :
    ordinaryAt s W d (big s d m) 1=
    choiceModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d) (d B) (d A)+
      ((d B:P)*gen A W+(d A:P)*gen B W) := by
  rw [ordinaryAt,powersetCard_one,sum_map,x.tops,sum_pair x.ne]
  simp [cost,rest,gather]
  rw [x.retained p,x.rev.retained p,choiceModel]
  ring
end TopPair

end
end Splits

#print axioms Splits.Plot.two_limit
#print axioms Splits.Plot.pair
#print axioms Splits.TopPair.rev
#print axioms Splits.TopPair.fst
#print axioms Splits.TopPair.snd
#print axioms Splits.TopPair.card
#print axioms Splits.TopPair.size
#print axioms Splits.TopPair.filt
#print axioms Splits.TopPair.without
#print axioms Splits.TopPair.ordinary
#print axioms Splits.TopPair.retained
#print axioms Splits.TopPair.weighted

