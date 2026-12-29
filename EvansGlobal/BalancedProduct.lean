import CutLaw
import ObserveGen
import Centroid
import GlobalProduct

/-! All balanced trees give the edge length, the sum of the two
ordinary half laws and the product of their nonempty rooted polynomials.
These conclusions concern the original law on the full leaf set. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Polynomial RootBranch
variable {c : Finset β}

theorem Good.half_card (p : Good s W u) (x : Balanced s u a) :
    (s\a).card=a.card := by
  have h := (p.bisect x).2
  have r := x.2
  omega

theorem Good.half_ne (p : Good s W u) (x : Balanced s u a) : a≠s\a := by
  obtain ⟨i,hi⟩ := (p.proper x.1).1
  intro t
  have k : i ∈ s\a := by rw [← t];exact hi
  exact (mem_sdiff.mp k).2 hi

theorem Good.halves {R : Type} [AddCommMonoid R] (p : Good s W u) (x : Balanced s u a)
    (f : Finset α → R) (fz : ∀ B ⊆ s,u B=0 → f B=0) :
    (∑ A ∈ s.powersetCard a.card, f A)=f a+f (s\a) := by
  have hs : {a,s\a} ⊆ s.powersetCard a.card := by
    intro b hb
    rcases mem_insert.mp hb with i|i
    · rw [i];exact mem_powersetCard.mpr ⟨(p.proper x.1).sub,rfl⟩
    · rw [mem_singleton.mp i];exact mem_powersetCard.mpr ⟨sdiff_subset,p.half_card x⟩
  rw [← sum_pair (p.half_ne x)]
  symm
  refine sum_subset hs ?_
  intro b hb z
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hb
  refine fz b sub ?_
  by_contra n
  have y : Balanced s u b := ⟨Nat.pos_of_ne_zero n,by rw [k,x.2]⟩
  exact z (by simpa using p.unique_half x y)

theorem Good.edge_length (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) : u a=v c := by
  have r := p.proper x.1
  have m := p.mass_eq q n same _ (card_pos.mpr r.1) r.lt.le
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  rw [p.halves x u (fun _ _ z => z),eq,q.halves y v (fun _ _ z => z),
      p.complement r.sub,q.complement (q.proper y.1).sub] at m
  omega

theorem Good.edge_law (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) :
    nu a W+nu (s\a) W=nu c V+nu (t\c) V := by
  funext f
  have r := p.proper x.1
  have z := congrFun (p.transfer q n same _ (card_pos.mpr r.1) r.lt.le) f
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  unfold mix at z
  rw [p.halves x _ (fun _ _ h => by simp [h]),eq,q.halves y _ (fun _ _ h => by simp [h]),
      p.complement r.sub,q.complement (q.proper y.1).sub,← p.edge_length q n same x y,
      ← mul_add,← mul_add] at z
  exact mul_left_cancel₀ (show (u a:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr x.1.ne') z

theorem Good.edge_layout (g : Good s W u) (n : 2<s.card) (m : Balanced s u a) :
    Layout a W u ∧ Layout (s\a) W (strip (s\a) u) := by
  have p := g.layout (g.balanced_root n m)
  obtain ⟨x,y⟩ := p.apart (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m)
  exact ⟨x.congr (fun _ h => facing_left m h),y.congr (fun _ h => g.facing_right m h)⟩

def halfProd (s : Finset α) (u : Lengths α) (a : Finset α) :=
  (child a u-1)*(child (s\a) u-1)

theorem Good.edge_gen (g : Good s W u) (n : 2<s.card) (m : Balanced s u a) :
    gen s W=gen a W+gen (s\a) W-1+Z (u a)*halfProd s u a := by
  have p := g.layout (g.balanced_root n m)
  have eq := p.two (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m)
  rw [F_congr (s:=a) (fun _ ha => facing_left m ha),
      F_congr (s:=s\a) (fun _ ha => g.facing_right m ha),F_stem _ _ m.1,stem,RootBranch.edge,
      Nat.sub_add_cancel m.1] at eq
  rw [eq]
  unfold halfProd Z child
  ring

theorem Good.edge_product (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c) :
    halfProd s u a=halfProd t v c := by
  have eq : a.card=c.card := by have := x.2;have := y.2;omega
  have z := gen_eq n same
  have b := gen_pair _ rfl (p.half_card x) eq.symm ((q.half_card y).trans eq.symm)
    (p.edge_law q n same x y)
  rw [p.edge_gen k x,q.edge_gen (k.trans_eq n) y,b,p.edge_length q n same x y] at z
  exact mul_left_cancel₀ (Z_ne _) (add_left_cancel z)

theorem Good.edge_finish [Nonempty β] (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c)
    (sum : child a u+child (s\a) u=child c v+child (t\c) v) : Same s u t v :=
  edge_sum_product p q k (k.trans_eq n) x y (p.edge_length q n same x y) sum
    (p.edge_product q n same k x y)

end
end Splits

#print axioms Splits.Good.half_card
#print axioms Splits.Good.half_ne
#print axioms Splits.Good.halves
#print axioms Splits.Good.edge_length
#print axioms Splits.Good.edge_law
#print axioms Splits.Good.edge_layout
#print axioms Splits.Good.edge_gen
#print axioms Splits.Good.edge_product
#print axioms Splits.Good.edge_finish

