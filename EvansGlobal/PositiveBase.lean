import PairDeck
import UnequalStems

/-! The residual forest with at least one leaf. The case with exactly
one largest arm uses the strict degree gap on that forest. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {l a : ℕ}

theorem Plot.base_short (p : Plot s W d m) :
    (F (base s d m) d-gen (base s d m) W).natDegree≤m-1 := by
  apply p.base_plot.lay.short
  intro A ha
  have eq : big (base s d m) d m=∅ := by rw [base,p.remaining (Finset.Subset.refl _),Finset.sdiff_self]
  have h := p.base_plot.bound A ha
  have n : A.card≠m := by
    intro e
    have a := mem_big.mpr ⟨arm_sub ha,arm_pos ha,e⟩
    rw [eq] at a
    exact notMem_empty A a
  omega

theorem base_nz (h : 0<(base s d m).card) : F (base s d m) d-1≠0 := by
  intro z
  have e := F_degree (base s d m) d
  rw [sub_eq_zero.mp z,natDegree_one] at e
  omega

theorem Plot.lone (p : Plot s W d m) (z : big s d m={A}) :
    gen s W=gen (base s d m) W+gen A W-1+(F (base s d m) d-1)*(F A d-1) := by
  have h := p.full_gen
  rw [p.full_factor,z,prod_singleton,sum_singleton,sum_singleton] at h
  rw [h]
  ring

theorem EvenEnds.lone (k : EvenEnds s W d t V r m l) (one : (big s d m).card=1) :
    F s d=F t r := by
  have z := k.p.base_total
  rw [one,one_mul] at z
  have sz := k.p.many
  have lt : m<(base s d m).card := by omega
  have e := k.p.all_eq k.q.toPlot k.p.pos k.size k.equal (big s d m).card
    (by rw [one,one_mul];exact sz)
  have ea : ensemble s W (big s d m) (stems d) (big s d m).card=
      ensemble t V (big t r m) (stems r) (big t r m).card := by
    rw [e,k.card]
  have u := gen_eq k.base_same (law_removed (Finset.Subset.refl _) (Finset.Subset.refl _) ea)
  have size := k.base_same
  obtain ⟨A,hA⟩ := card_eq_one.mp one
  obtain ⟨B,hB⟩ := card_eq_one.mp (k.card.symm.trans one)
  have h := k.all_gen
  rw [hA,hB,sum_singleton,sum_singleton] at h
  have same := gen_eq k.size k.equal
  rw [k.p.lone hA,k.q.lone hB,u,h] at same
  have b := (natDegree_sub_le _ _).trans (max_le k.p.base_short k.q.base_short)
  rw [u,sub_sub_sub_cancel_right] at b
  have g := k.p.pos
  have a : A∈big s d m := hA.symm ▸ mem_singleton_self A
  have v := single_recover (F (base s d m) d-1) (F A d-1)
    (F (base t r m) r-1) (F B r-1) lt
    (by rw [Polynomial.map_sub,Polynomial.map_one,F_spec,size])
    (by rw [Polynomial.map_sub,Polynomial.map_one,F_spec,(mem_big.mp a).2.2])
    (by rw [sub_sub_sub_cancel_right];omega) (add_left_cancel same)
  exact k.resting (Finset.Subset.refl _) (Finset.Subset.refl _) lt.le (sub_left_inj.mp v.1)

theorem Plot.sum_one (p : Plot s W d m) :
    uSum s W d m 1=(big s d m).card*(gen (base s d m) W-F (base s d m) d)+
      (F (base s d m) d-1)*(∑ A ∈ big s d m,F A d)+(∑ A ∈ big s d m,gen A W) := by
  rw [uSum_single,sum_congr rfl (fun A h => p.keep_one h)]
  simp only [singleModel,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

theorem EvenEnds.finish (k : EvenEnds s W d t V r m l)
    (base_eq : F (base s d m) d=F (base t r m) r)
    (observed : gen (base s d m) W=gen (base t r m) V)
    (sum : (∑ A ∈ big s d m,F A d)=∑ A ∈ big t r m,F A r) : F s d=F t r := by
  have h := gen_eq k.size k.equal
  rw [k.p.full_gen,k.q.full_gen,base_eq,observed,sum,k.all_gen] at h
  exact add_left_cancel (sub_left_inj.mp (add_right_cancel h))

theorem UniformEnds.positive_base (k : UniformEnds s W d t V r m l a)
    (pos : 0<(base s d m).card) : F s d=F t r := by
  by_cases one : (big s d m).card=1
  · exact k.lone one
  have many : 2≤(big s d m).card := by have := card_pos.mpr k.p.seen;omega
  have y : PairDeck s W d t V r m := ⟨k.toComparison,k.card,many,pos,
    k.bundle_eq (by omega) (by omega),k.bundle_eq many (by omega)⟩
  have e := gen_eq k.base_same y.base_law
  have z := y.base_poly.1
  apply k.finish z e
  have h := equal_sum k.p.toPlot k.q.toPlot k.base_same y.one
  rw [k.p.sum_one,k.q.sum_one,k.all_gen,k.card,e,← z] at h
  exact mul_left_cancel₀ (base_nz pos) (add_left_cancel (add_right_cancel h))

end
end Splits

#print axioms Splits.Plot.base_short
#print axioms Splits.base_nz
#print axioms Splits.Plot.lone
#print axioms Splits.EvenEnds.lone
#print axioms Splits.Plot.sum_one
#print axioms Splits.EvenEnds.finish
#print axioms Splits.UniformEnds.positive_base

