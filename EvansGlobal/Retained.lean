import ClassCross
import PairJet

/-! Retaining a subset of the largest arms. The residual forest is
fixed in every term, with its original attachment point. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def base (s : Finset α) (d : Lengths α) (m : ℕ) := rest s (big s d m)
def retain (s : Finset α) (d : Lengths α) (m : ℕ) (I : Finset (Finset α)) :=
  rest s (big s d m\I)

theorem Plot.base_plot (p : Plot s W d m) : Plot (base s d m) W d m :=
  p.on_rest (Finset.Subset.refl _)

theorem Plot.base_card (p : Plot s W d m) :
    (base s d m).card=s.card-(big s d m).card*m := p.left_size (Finset.Subset.refl _)

theorem Plot.base_total (p : Plot s W d m) :
    s.card=(base s d m).card+(big s d m).card*m := by
  rw [p.base_card,Nat.sub_add_cancel (p.pack (Finset.Subset.refl _))]

theorem Plot.keep_plot (p : Plot s W d m) (I : Finset (Finset α)) :
    Plot (retain s d m I) W d m := p.on_rest sdiff_subset

theorem Plot.keep_big (p : Plot s W d m) (sub : I ⊆ big s d m) :
    big (retain s d m I) d m=I := by
  rw [retain,p.remaining sdiff_subset,Finset.sdiff_sdiff_eq_self sub]

theorem retain_all (s : Finset α) (d : Lengths α) (m : ℕ) :
    retain s d m (big s d m)=s := by rw [retain,Finset.sdiff_self,rest_empty]

theorem keep_rest {I : Finset (Finset α)} (sub : I ⊆ big s d m) :
    rest (retain s d m I) I=base s d m := by
  rw [retain,← rest_union,sdiff_union_of_subset sub,base]

theorem Plot.keep_base (p : Plot s W d m) (sub : I ⊆ big s d m) :
    base (retain s d m I) d m=base s d m := by
  rw [base,p.keep_big sub,keep_rest sub]

theorem Plot.keep_card (p : Plot s W d m) (sub : I ⊆ big s d m) :
    (retain s d m I).card=(base s d m).card+I.card*m := by
  have e := (p.keep_plot I).base_total
  rw [p.keep_base sub,p.keep_big sub] at e
  exact e

theorem Plot.keep_factor (p : Plot s W d m) (sub : I ⊆ big s d m) :
    F (retain s d m I) d=F (base s d m) d*∏ A ∈ I,F A d := by
  have j := p.keep_plot I
  have k := j.to_arms
  rw [p.keep_big sub] at k
  rw [j.factor_out k,keep_rest sub]

theorem Plot.keep_corr (p : Plot s W d m) (sub : I ⊆ big s d m) :
    correction (retain s d m I) W d=correction (base s d m) W d+
      ∑ A ∈ I,correction A W d := by
  have j := p.keep_plot I
  have k := j.to_arms
  rw [p.keep_big sub] at k
  have c := j.neighbors k
  have e : retain s d m I=gather I∪rest (retain s d m I) I :=
    (union_sdiff_of_subset (gather_sub k)).symm
  have h := j.lay.add e c
  rw [keep_rest sub,j.lay.corrections k,add_comm] at h
  exact h

theorem Plot.keep_gen (p : Plot s W d m) (sub : I ⊆ big s d m) :
    gen (retain s d m I) W=gen (base s d m) W-F (base s d m) d+
        F (base s d m) d*(∏ A ∈ I,F A d)-(∑ A ∈ I,F A d)+(∑ A ∈ I,gen A W) := by
  have k := p.keep_corr sub
  simp only [correction,p.keep_factor sub,sum_sub_distrib] at k
  linear_combination -k

theorem Plot.keep_one (p : Plot s W d m) (h : A ∈ big s d m) :
    gen (retain s d m {A}) W=singleModel (gen (base s d m) W) (F (base s d m) d) (F A d)+gen A W := by
  rw [p.keep_gen (singleton_subset_iff.mpr h),prod_singleton,sum_singleton,sum_singleton,singleModel]

theorem Plot.keep_two (p : Plot s W d m) (a : A ∈ big s d m) (b : B ∈ big s d m) (n : A≠B) :
    gen (retain s d m {A,B}) W=pairModel (gen (base s d m) W) (F (base s d m) d) (F A d) (F B d)+
      (gen A W+gen B W) := by
  rw [p.keep_gen (insert_subset a (singleton_subset_iff.mpr b)),prod_pair n,
    sum_pair n,sum_pair n,pairModel]

theorem Plot.full_factor (p : Plot s W d m) :
    F s d=F (base s d m) d*∏ C ∈ big s d m,F C d := p.factor_out p.to_arms

theorem Plot.full_gen (p : Plot s W d m) :
    gen s W=gen (base s d m) W-F (base s d m) d+F s d-
      (∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  have k := p.keep_gen (Finset.Subset.refl _)
  rw [retain_all,← p.full_factor] at k
  exact k

end
end Splits

#print axioms Splits.Plot.base_plot
#print axioms Splits.Plot.base_card
#print axioms Splits.Plot.base_total
#print axioms Splits.Plot.keep_plot
#print axioms Splits.Plot.keep_big
#print axioms Splits.retain_all
#print axioms Splits.keep_rest
#print axioms Splits.Plot.keep_base
#print axioms Splits.Plot.keep_card
#print axioms Splits.Plot.keep_factor
#print axioms Splits.Plot.keep_corr
#print axioms Splits.Plot.keep_gen
#print axioms Splits.Plot.keep_one
#print axioms Splits.Plot.keep_two
#print axioms Splits.Plot.full_factor
#print axioms Splits.Plot.full_gen

