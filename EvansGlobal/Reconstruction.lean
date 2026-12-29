import VertexStep
import BalancedStep
import Recovery

/-! Closure of the induction. At a unique centroid use the vertex
argument, which may call induction on a proper class of arms. At a
balanced edge the only recursive call is on half the leaves. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


theorem Good.vertex_step [Nonempty α] [Nonempty β] (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) (c : Central s u)
    (many : 2<s.card) (ih : ∀ j,2≤j → j<s.card → Recover j) : Same s u t v := by
  obtain ⟨m,x⟩ := p.peak many
  have y := x.transfer p q n same
  have h := p.central_transfer q n same c
  have k : Comparison s W (short s u) t V (short t v) m :=
    ⟨x.centered p c,y.centered q h,n,same⟩
  exact center_unique p q many (many.trans_eq n) c h (k.unique ih)

theorem reconstruct (n : ℕ) (le : 2≤n) : Recover n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le.eq_or_lt with e|e
    · rw [← e];exact recover_two
    intro X Y _ _ _ _ s t W u V v p q cs ct law_eq
    have k := cs.trans ct.symm
    have z := (same_nu k).mp law_eq
    have l := e.trans_eq cs.symm
    by_cases c : Central s u
    · exact p.vertex_step q k z c l (by rw [cs];exact fun j lo hi => ih j hi lo)
    · obtain ⟨A,h⟩ := not_forall.mp c
      have hA := not_not.mp h
      have w := hA.2
      exact p.balanced_step q k z hA l (ih _ (by omega) (by omega))

end
end Splits

namespace ELModel

theorem reconstruction : RealCase := from_splits Splits.reconstruct

end ELModel

#print axioms Splits.Good.vertex_step
#print axioms Splits.reconstruct
#print axioms ELModel.reconstruction

