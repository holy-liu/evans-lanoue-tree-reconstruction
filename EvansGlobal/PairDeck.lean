import BaseCut
import Bundles

/-! Joint observations with one and with two surviving arms. The
operators act on the sums of laws. They never presuppose individual
matching of any of the retained subforests. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {l : ℕ}

structure PairDeck (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m : ℕ) : Prop extends Comparison s W d t V r m where
  count : (big s d m).card=(big t r m).card
  many : 2≤(big s d m).card
  present : 0<(base s d m).card
  one : bundle s W d m 1=bundle t V r m 1
  two : bundle s W d m 2=bundle t V r m 2

theorem PairDeck.same_size (k : PairDeck s W d t V r m) :
    (base s d m).card=(base t r m).card := by
  rw [k.p.base_card,k.q.base_card,k.size,k.count]

def massPairs (s : Finset α) (d : Lengths α) (m : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard 2,baseWeight s d m I

theorem massPairs_pos (h : 2≤(big s d m).card) : 0<massPairs s d m :=
  sum_pos (fun _ hi => baseWeight_pos (mem_powersetCard.mp hi).1
    (mem_powersetCard.mp hi).2) (powersetCard_nonempty.mpr h)

theorem Plot.combined (p : Plot s W d m) (pos : 0<m) (size : (base s d m).card=l)
    (lp : 0<l) (g : Record → ℝ) :
    (((big s d m).card-1).choose 1:ℝ)*bundle s W d m 1 (sampleBase 1 l m g)-
      bundle s W d m 2 (sampleBase 2 l m g)=massPairs s d m*nu (base s d m) W g := by
  rw [bundle_single,← appearance (big s d m) 1 (fun A =>
    nu (retain s d m {A}) W (sampleBase 1 l m g)),bundle,← sum_sub_distrib,massPairs,sum_mul]
  exact sum_congr rfl fun I hI =>
    p.base_cut pos size lp (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hI).2 g

theorem PairDeck.base_law (k : PairDeck s W d t V r m) :
    nu (base s d m) W=nu (base t r m) V := by
  apply fixed_law (b:=massPairs t r m) (massPairs_pos k.many)
  intro g
  rw [← k.p.combined k.p.pos rfl k.present,← k.q.combined k.q.pos k.same_size.symm k.present,
    k.count,k.one,k.two]

def pairsPoly (s : Finset α) (d : Lengths α) (m : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard 2,shifted d I

theorem Plot.combined_poly (p : Plot s W d m) :
    uSum s W d m 2-(((big s d m).card-1).choose 1:P)*uSum s W d m 1+
      ((big s d m).card.choose 2:P)*gen (base s d m) W=F (base s d m) d*pairsPoly s d m := by
  rw [uSum_single,← appearance (big s d m) 1 (fun A => gen (retain s d m {A}) W),uSum,
    ← sum_sub_distrib,← card_powersetCard,← nsmul_eq_mul,← sum_const,← sum_add_distrib,
    pairsPoly,mul_sum]
  exact sum_congr rfl fun I hI =>
    p.base_difference (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hI).2

theorem pairs_spec (s : Finset α) (d : Lengths α) (m : ℕ) :
    (pairsPoly s d m).map constantCoeff=
      ((big s d m).card.choose 2:K)*((X^m-1)*(X^m-1)) := by
  rw [pairsPoly,Polynomial.map_sum,← card_powersetCard,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun I hI => ?_
  rw [shifted_spec (mem_powersetCard.mp hI).1,(mem_powersetCard.mp hI).2,pow_two]

theorem PairDeck.base_poly (k : PairDeck s W d t V r m) :
    F (base s d m) d=F (base t r m) r ∧ pairsPoly s d m=pairsPoly t r m := by
  have z := k.same_size
  have e := gen_eq z k.base_law
  have x := equal_sum k.p.toPlot k.q.toPlot z k.one
  have y := equal_sum k.p.toPlot k.q.toPlot z k.two
  have h : F (base s d m) d*pairsPoly s d m=F (base t r m) r*pairsPoly t r m := by
    rw [← k.p.combined_poly,← k.q.combined_poly,x,y,e,k.count]
  have n := Nat.choose_pos k.many
  have h' := congrArg (byMass ((big s d m).card.choose 2)) h
  simp only [byMass] at h'
  rw [mul_left_comm,mul_left_comm _ (F (base t r m) r)] at h'
  obtain ⟨g,_⟩ := residual_recover (F (base s d m) d) (byMass _ (pairsPoly s d m))
    (F (base t r m) r) (byMass _ (pairsPoly t r m)) k.p.pos
    (F_spec _ _) (byMass_spec n (pairs_spec _ _ _))
    ((natDegree_sub_le _ _).trans (max_le ((F_degree _ _).le.trans_eq z) (F_degree _ _).le))
    (by rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]) h'
  rw [g] at h
  exact ⟨g,mul_left_cancel₀ (F_nz _ _) h⟩

end
end Splits

#print axioms Splits.PairDeck.same_size
#print axioms Splits.massPairs_pos
#print axioms Splits.Plot.combined
#print axioms Splits.PairDeck.base_law
#print axioms Splits.Plot.combined_poly
#print axioms Splits.pairs_spec
#print axioms Splits.PairDeck.base_poly

