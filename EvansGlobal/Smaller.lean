import Crown
import Relabel

/-! Restoring the marked center on a smaller subforest. With two
arms the split is balanced, but the two stems have the specified
common length. This formula also covers that case. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

theorem Crown.restore_weight (p : Crown s W d m) (g : Good s W u) (w : Flat s d m a)
    (le : m+m≤s.card) (x : A ⊆ s) :
    d A=if A.card<m then u A else if A.card=m ∧ 0<u A then a else 0 := by
  have pm := p.pos
  by_cases ca : A.card=0
  · rw [card_eq_zero.mp ca,p.lay.empty,g.zero,card_empty,if_pos pm]
  have small : 0<A.card := Nat.pos_of_ne_zero ca
  by_cases l : A.card<m
  · rw [if_pos l,p.stable g x small (by rw [card_sdiff_of_subset x];omega)]
  rw [if_neg l]
  by_cases k : A.card=m
  · have e : Proper s A := ⟨card_pos.mp small,x,fun h => by have := card_le_card h;omega⟩
    have z := (p.lay.project g).project _ e
    by_cases v : 0<d A
    · rw [if_pos ⟨k,by omega⟩]
      exact w A (mem_big.mpr ⟨x,v,k⟩)
    · have h : d (s\A)=0 := by
        by_contra l'
        have y := p.width sdiff_subset (Nat.pos_of_ne_zero l')
        rw [card_sdiff_of_subset x] at y
        have t := mem_big.mpr
          (show s\A ⊆ s ∧ 0<d (s\A) ∧ (s\A).card=m from
            ⟨sdiff_subset,Nat.pos_of_ne_zero l',by rw [card_sdiff_of_subset x];omega⟩)
        obtain ⟨i,hi⟩ := card_pos.mp small
        obtain ⟨B,hb,xB⟩ := p.grove.cover (x hi)
        have d0 : B≠s\A := fun eq => (mem_sdiff.mp (eq ▸ xB : i ∈ s\A)).2 hi
        have sub : B ⊆ A := by
          intro j hj
          by_contra q
          exact disjoint_left.mp (p.grove.disj hb (p.to_arms t) d0) hj
            (mem_sdiff.mpr ⟨arm_sub hb hj,q⟩)
        have c : B ∈ big s d m := p.arms_eq ▸ hb
        have f := eq_of_subset_of_card_le sub (k.le.trans_eq (mem_big.mp c).2.2.symm)
        exact v (f ▸ arm_pos hb)
      rw [if_neg (fun g => by have := g.2;omega)]
      omega
  · rw [if_neg (fun h => k h.1),p.off x (by omega)]

theorem Crown.unrooted_eq (p : Crown s W d m) (q : Crown t V r m)
    (w : Flat s d m a) (z : Flat t r m a)
    (g : Good s W u) (h : Good t V v) (le : m+m≤s.card) (same : Same s u t v) :
    F s d=F t r := by
  obtain ⟨f,e⟩ := same
  have j : MapOn s d t r f := by
    refine ⟨e.inj,e.onto,?_⟩
    intro A x
    rw [p.restore_weight g w le x,q.restore_weight h z (le.trans_eq e.size) (e.on_sub x),
      e.eq _ x,e.size_sub x]
  exact j.F_eq

theorem Homogeneous.smaller [Nonempty α] [Nonempty β]
    (k : Homogeneous s W d t V r m l a)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m) (c : I.card=I'.card)
    (lo : 2≤I.card) (hi : I.card<(big s d m).card)
    (eq : nu (retain s d m I) W=nu (retain t r m I') V)
    (ih : ∀ n,2≤n → n<s.card → Recover n) :
    F s d=F t r := by
  have p := k.x.portion sub
  have q := k.y.portion sub'
  have x := p.size
  have y := q.size
  rw [k.p.keep_big sub] at x
  rw [k.q.keep_big sub',← c] at y
  have n := Nat.mul_lt_mul_of_pos_right hi k.p.pos
  rw [← k.x.size] at n
  have l0 := Nat.mul_le_mul_right m lo
  have g0 := k.p.pos
  obtain ⟨u,g⟩ := p.valid
  obtain ⟨v,h⟩ := q.valid
  have j := ih _ (by omega) n g h x y ((same_nu (x.trans y.symm)).mpr eq)
  have w : Flat (retain s d m I) d m a := by
    rw [Flat,k.p.keep_big sub]
    exact fun A ha => k.left_flat A (sub ha)
  have z : Flat (retain t r m I') r m a := by
    rw [Flat,k.q.keep_big sub']
    exact fun A ha => k.right_flat A (sub' ha)
  have f := p.unrooted_eq q w z g h (by omega) j
  rw [p.product,q.product,k.p.keep_big sub,k.q.keep_big sub'] at f
  exact k.subclass sub sub' (card_pos.mp (by omega)) f

end
end Splits

#print axioms Splits.Crown.restore_weight
#print axioms Splits.Crown.unrooted_eq
#print axioms Splits.Homogeneous.smaller

