import WholeLength
import NestedCuts

/-! Cut after retaining an arbitrary sample of more than twice the
largest arm size. Every observed m-side is an untouched original arm. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

theorem Plot.untouched (p : Plot s W d m) (q : Good s W u) (pos : 0<m)
    (sub : A ⊆ s) (large : m+m<A.card) (g : Record → ℝ) :
    mix A W (restrict s u A) m g=
      ∑ C ∈ big s d m, if C ⊆ A then (d C:ℝ)*nu C W g else 0 := by
  have n := large.trans_le (card_le_card sub)
  rw [cut_on_sub q sub m pos (by omega)]
  have h : big s d m ⊆ s.powerset := fun _ hc => mem_powerset.mpr (mem_big.mp hc).1
  have z (T : Finset α) (ht : T ∈ s.powerset) (off : T ∉ big s d m) :
      (if (T∩A).card=m then (u T:ℝ)*nu (T∩A) W g else 0)=0 := by
    split
    · rename_i i
      have ts := mem_powerset.mp ht
      have l := card_le_card (show T∩A ⊆ T from inter_subset_left)
      have e := card_sdiff_add_card_inter A T
      rw [inter_comm,i] at e
      have w := card_le_card (show A\T ⊆ s\T from sdiff_subset_sdiff sub (Finset.Subset.refl _))
      have a := p.stable q ts (by omega) (by omega)
      have f : d T=0 := by
        by_contra k
        have r := p.width ts (Nat.pos_of_ne_zero k)
        exact off (mem_big.mpr ⟨ts,Nat.pos_of_ne_zero k,by omega⟩)
      simp [a,f]
    · rfl
  rw [← sum_subset h z]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨k,_,i⟩ := mem_big.mp hc
  rw [p.stable q k (by omega) (by rw [card_sdiff_of_subset k,i];omega)]
  by_cases l : C ⊆ A
  · rw [inter_eq_left.mpr l,if_pos l,if_pos i]
  · have j : (C∩A).card≠m := by
      intro j'
      have y := eq_of_subset_of_card_le (show C∩A ⊆ C from inter_subset_left) (by omega)
      exact l (inter_eq_left.mp y)
    rw [if_neg l,if_neg j]

def prefixTest (n j : ℕ) (g : Record → ℝ) : Record → ℝ :=
  fun r => (n.choose j:ℝ)*g (cutRecord j r)

theorem all_prefixes (s : Finset α) (W : Lengths α) (le : j≤s.card) (g : Record → ℝ) :
    nu s W (prefixTest s.card j g)=∑ A ∈ s.powersetCard j,nu A W g := by
  have r := prefix_average s W le (fun _ => 1) g (fun _ => 1) (by
    intro A sub k l hl
    rw [sum_const,nsmul_eq_mul,UniformOrders.card,card_sdiff_of_subset sub,k])
  simp only [mul_one,one_mul] at r
  exact r

def survivors (n m l a k : ℕ) (f : ℕ → ℝ) :=
  prefixTest n (m+k) (cutTest (m+k) m (fun z r => checkAt a (l-⌊r m⌋₊)*f (⌊z⌋₊-l)))

variable {l a : ℕ}

theorem Plot.untouched_value (p : Plot s W d m) (q : Good s W u) (pos : 0<m)
    (sub : A ⊆ s) (large : m+m<A.card) (z : Level s W d m l) (a : ℕ) (f : ℕ → ℝ) :
    nu A W (cutTest A.card m (fun t r => checkAt a (l-⌊r m⌋₊)*f (⌊t⌋₊-l))) =
      ∑ C ∈ byStem s d m a, if C ⊆ A then (d C:ℝ)*f (W A-l) else 0 := by
  rw [(q.on_subset sub).tagged m pos (by omega),p.untouched q pos sub large,byStem,sum_filter]
  refine sum_congr rfl fun C hc => ?_
  have r := nu_value C W (fun i => checkAt a (l-i)) (fun _ => f (W A-l))
  rw [(mem_big.mp hc).2.2,nu_const,← z.stem hc] at r
  rw [Nat.floor_natCast,r,checkAt]
  split_ifs <;> simp

theorem include_sum {R : Type} [AddCommMonoid R] (k : ℕ) (sub : C ⊆ s) (e : C.card=m)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard (m+k),if C ⊆ A then f A else 0)=
      ∑ B ∈ (s\C).powersetCard k,f (C∪B) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun B _ => C∪B) (fun T _ => T\C) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hb
    obtain ⟨b,d⟩ := mem_powersetCard.mp hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset sub (b.trans sdiff_subset),
      by rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right b),e,d]⟩,subset_union_left⟩
  · intro T ht
    obtain ⟨hT,k'⟩ := mem_filter.mp ht
    obtain ⟨g,y⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff g (Finset.Subset.refl _),by
      rw [card_sdiff_of_subset k',y,e,Nat.add_sub_cancel_left]⟩
  · intro B hb
    have b := (mem_powersetCard.mp hb).1
    ext i
    have n : i∈B → i∉C := fun h => (mem_sdiff.mp (b h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  · intro T ht;exact union_sdiff_of_subset (mem_filter.mp ht).2

theorem Plot.retained (p : Plot s W d m) (pos : 0<m)
    (z : Level s W d m l) (a : ℕ) (f : ℕ → ℝ) (h : m<k) (le : m+k≤s.card) :
    nu s W (survivors s.card m l a k f)=
      ∑ C ∈ byStem s d m a,(d C:ℝ)*∑ B ∈ (s\C).powersetCard k, f (root (s\C) d B) := by
  obtain ⟨u,q⟩ := p.valid
  rw [survivors,all_prefixes s W le]
  trans ∑ A ∈ s.powersetCard (m+k),∑ C ∈ byStem s d m a,
    if C ⊆ A then (d C:ℝ)*f (W A-l) else 0
  · refine sum_congr rfl fun A ha => ?_
    obtain ⟨i,j⟩ := mem_powersetCard.mp ha
    have r := p.untouched_value q pos i (by omega) z a f
    rwa [j] at r
  rw [sum_comm]
  refine sum_congr rfl fun C hc => ?_
  have x := (mem_filter.mp hc).1
  obtain ⟨i,_,j⟩ := mem_big.mp x
  rw [include_sum _ i j (fun A => (d C:ℝ)*f (W A-l)),mul_sum]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hb
  have y : W C+d C=l := z C x
  rw [p.lay.ordinary_whole_left (p.to_arms x) sub (card_pos.mp (by omega)),y,Nat.add_sub_cancel_left]


end
end Splits

#print axioms Splits.Plot.untouched
#print axioms Splits.all_prefixes
#print axioms Splits.Plot.untouched_value
#print axioms Splits.include_sum
#print axioms Splits.Plot.retained

