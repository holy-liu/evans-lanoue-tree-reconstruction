import Exceptional
import NestedCuts

/-! All nonexceptional deletions have the same loss in the comparison
tree. This remains true with the restoring subset observed. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {f : LossTest}

theorem Halves.skip (p : Halves s A B W u h m b) : Skip s u h b := by
  intro T a w
  by_cases l : T.card≤h
  · exact .inl l
  have n := p.full
  have j := p.gap
  have k := card_sdiff_of_subset a
  have r := card_le_card a
  have e := p.peak.maximal (s\T) (by rwa [p.tree.complement a]) (by omega)
  right
  omega

theorem Halves.ordinary (p : Halves s A B W u h m b) (sub : C ⊆ A)
    (le : m≤C.card) (off : C ∉ big A u m) :
    value A u C=W C := by
  symm
  refine p.join.left.through sub fun T hT k => ?_
  have e := p.bound T hT
  have eq := eq_of_subset_of_card_le k (e.trans le)
  subst T
  apply off
  rw [p.tops,mem_filter]
  exact ⟨hT,by omega⟩

theorem Halves.normal_center (p : Halves s A B W u h m b) (sub : D ⊆ A) (eq : D.card=b)
    (off : A\D ∉ big A u m) (f : LossTest) :
    lossMark s D W f=lossMark A D W f := by
  have free (P : Finset α) (pd : P ⊆ D) :
      value A u ((A\D)∪P)=W ((A\D)∪P) := by
    have c : (A\D).card=m := by
      rw [card_sdiff_of_subset sub,p.size,eq,← p.gap];omega
    have k : A\D ⊆ (A\D)∪P := subset_union_left
    refine p.ordinary (union_subset sdiff_subset (pd.trans sub))
      (c.ge.trans (card_le_card k)) fun z => off ?_
    exact (eq_of_subset_of_card_le k ((mem_big.mp z).2.2.le.trans c.ge)).symm ▸ z
  have lt := eq.trans_lt p.bt
  have bare := free ∅ (empty_subset D)
  rw [union_empty] at bare
  refine sum_congr rfl fun P hP => ?_
  have pd := mem_powerset.mp hP
  rw [p.length,p.lose_left sub lt,bare,p.restore sub lt pd,free P pd]
  congr 1 <;> omega

theorem Halves.normal_outer_length (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ s\C) (sz : D.card≤b) (off : ¬A\C ⊆ D) :
    W (s\D)=W ((s\C)\D)+(W C+u C) := by
  have dis : ∀ i, i∈C → i∉D := fun _ k y => (mem_sdiff.mp (sub y)).2 k
  have le : s\D=(C∪((A\C)\D))∪(B\D) := by
    ext i
    have j := dis i
    have l : i ∈ s ↔ i ∈ A ∨ i ∈ B := by rw [← mem_union,p.union]
    have k : i ∈ C → i ∈ A := fun r => (p.big_proper x).sub r
    simp only [mem_union,mem_sdiff,l]
    tauto
  have ri : (s\C)\D=((A\C)\D)∪(B\D) := by
    rw [p.outside x]
    ext
    simp only [mem_sdiff,mem_union]
    tauto
  have nx := Finset.sdiff_nonempty.mpr off
  have nb : (B\D).Nonempty := Finset.sdiff_nonempty.mpr (by
    intro r;have := card_le_card r;have := p.flip.size;have := p.bt;omega)
  have ls : (A\C)\D ⊆ A\C := sdiff_subset
  rw [le,ri,p.join.full _ (union_subset (p.big_proper x).sub (ls.trans sdiff_subset)) _
      sdiff_subset (nx.mono subset_union_right) nb,
    p.join.full _ (ls.trans sdiff_subset) _ sdiff_subset nx nb,p.with_branch x ls,p.within x ls]
  omega

theorem Halves.normal_outer (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ s\C) (eq : D.card=b) (off : D≠A\C) (f : LossTest) :
    lossMark s D W f=lossMark (s\C) D W f := by
  have n : ¬A\C ⊆ D := fun k => off (eq_of_subset_of_card_le k
    (eq.le.trans (p.res_size x).ge)).symm
  refine sum_congr rfl fun P hP => ?_
  have pd := mem_powerset.mp hP
  have ke (T : Finset α) (pt : P ⊆ T) : (T\D)∪P=T\(D\P) := by
    ext i
    have t : i∈P → i∈T := fun a => pt a
    simp only [mem_union,mem_sdiff]
    tauto
  have k : D\P ⊆ D := sdiff_subset
  rw [ke s (pd.trans (sub.trans sdiff_subset)),ke (s\C) (pd.trans sub),
    p.extra_length x,p.normal_outer_length x sub eq.le n,
    p.normal_outer_length x (k.trans sub) ((card_le_card k).trans eq.le) (fun l => n (l.trans k))]
  congr 1 <;> omega


end
end Splits

#print axioms Splits.Halves.skip
#print axioms Splits.Halves.ordinary
#print axioms Splits.Halves.normal_center
#print axioms Splits.Halves.normal_outer_length
#print axioms Splits.Halves.normal_outer

