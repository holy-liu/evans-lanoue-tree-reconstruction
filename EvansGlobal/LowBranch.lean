import JointPositions
import Reflection

/-! Complete reconstruction in the induction step when no strict
side has more than a quarter of the original leaves. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable [Nonempty α] [Nonempty β]

theorem Paired.low (k : Paired s A B W u t A' B' V v h m b)
    (low : m≤b) (ih : Recover h) : Same s u t v := by
  obtain ⟨f,a⟩ := k.p.small_map k.q ih k.left
  have g := k.p.placed low
  by_cases c : Central A (restrict s u A)
  · exact k.p.by_one k.q k.same (g.common_center (k.q.placed low) c k.left a)
  unfold Central at c
  push Not at c
  obtain ⟨C,x⟩ := c
  by_cases eq : nu A W=nu B W
  · obtain ⟨i,hi⟩ := g.coordinates g x (MapOn.self _ _)
    obtain ⟨i',hi'⟩ := g.coordinates (k.q.placed low) x a
    obtain ⟨_,d⟩ := k.p.small_map k.p.flip ih eq
    obtain ⟨_,e⟩ := k.p.small_map k.q.flip ih (eq.trans k.right)
    obtain ⟨j,hj⟩ := g.coordinates (k.p.flip.placed low) x d
    obtain ⟨j',hj'⟩ := g.coordinates (k.q.flip.placed low) x e
    exact k.on_diagonal eq (g.good.proper x.1).opp.1 hi hj hi' hj'
  · exact k.p.by_one k.q k.same (k.off_diagonal low eq x a)

theorem balanced_step (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (g : Halves s A B W u h m b) (ih : Recover h)
    (high : ∀ A' B', Paired s A B W u t A' B' V v h m b → b<m → Same s u t v) :
    Same s u t v := by
  by_cases z : Splits.D A u=Splits.D B u
  · rw [g.right] at z
    exact p.equal_depths q n same g.many g.edge z
  obtain ⟨a,e,dx,dy⟩ := p.match_depths q n same g.many g.edge
  have x := g.peak.transfer p q n same
  have sz : a.card=h := by have := g.full;have := e.2;omega
  have f : Halves t a (t\a) V v h m b := ⟨q,e,rfl,x,sz,g.gap⟩
  have j := p.match_records q n same g.many g.edge e dx dy (by rw [← g.right];exact z)
  rw [← g.right] at dy j
  have k : Paired s A B W u t a (t\a) V v h m b := ⟨g,f,same,dx,dy,z,j.1,j.2⟩
  rcases le_or_gt m b with l|l
  · exact k.low l ih
  · exact high _ _ k l


end
end Splits

#print axioms Splits.Paired.low
#print axioms Splits.balanced_step

