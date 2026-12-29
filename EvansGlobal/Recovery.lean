import GraphSystem
import Comparison

/-! The reduction from real graph laws to reconstruction of finite split systems. -/
open Finset Splits
namespace ELModel

theorem from_splits (recover : ∀ n, 2 ≤ n → Recover n) : RealCase := by
  apply reduction.mpr
  intro V _ _ G _ ℓ W _ _ H _ m _ _ g h p
  obtain ⟨n,r⟩ := extract _ _ _ _ g h p
  have : Nonempty (Leaf G) := Fintype.card_pos_iff.mp ((by decide : 0<2).trans_le g.2.1)
  have : Nonempty (Leaf H) := Fintype.card_pos_iff.mp ((by decide : 0<2).trans_le h.2.1)
  have t := recover _ g.2.1 (graph_good g) (graph_good h)
    card_univ (card_univ.trans n.symm) (by unfold law; rw [real_spans,real_spans];exact r)
  obtain ⟨σ,hσ⟩ := t.equiv
  exact rigid_of_weights g h σ hσ

end ELModel
#print axioms ELModel.from_splits

