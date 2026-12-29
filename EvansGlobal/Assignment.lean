import JointLabel
import DepthMix
import ExteriorDegree

/-! Final assignment in the equal-stem case. Either depth marks label
the two exteriors or their cross terms have different second rows. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open Polynomial RootBranch
variable (k : Doubles s A B C D W u t A' B' C' D' V v h m b)

include k

theorem Doubles.score (eq : Splits.D C u=Splits.D D u) :
    profile (A\C) u*Splits.D B u≠profile (B\D) u*Splits.D A u := by
  refine JointProduct.equal_mark _ _ _ _ (X^(u C)*Splits.D C u) k.k.ne
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (D_ne_zero (k.x.tree.proper k.x.st).1 u))
    k.x.partition_depth ?_
  rw [k.st,eq,k.y.partition_depth]

theorem Doubles.indexed [Nonempty β] (eq : Splits.D C u=Splits.D D u) :
    F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v := by
  rcases k.pair with z|⟨l,r⟩
  · exact z
  have j := congrArg (fun P => row P 1) r
  simp only [row_F] at j
  have h := k.k.ne
  rw [k.x.partition_depth,k.y.partition_depth,k.st,eq,k.res_depth,j] at h
  exact (h rfl).elim

theorem Doubles.finish [Nonempty β] : Same s u t v := by
  by_cases z : Splits.D C u=Splits.D D u
  · obtain ⟨l,r⟩ := k.indexed z
    have w := k.cross_sum
    unfold crossing at w
    rw [← l,← r] at w
    have tag : row ((F (A\C) u-1)*(child B u-1)) 2≠row ((F (B\D) u-1)*(child A' v-1)) 2 := by
      rw [child,child,row_nonempty2,row_nonempty2]
      change profile (A\C) u*Splits.D B u≠profile (B\D) u*Splits.D A' v
      rw [← k.k.dx]
      exact k.score z
    have h' := JointProduct.scored (fun P => row P 2) _ _ _ _ _ _
      (nonunit (k.x.res_nonempty k.x.mem) u) (nonunit (k.y.res_nonempty k.y.mem) u)
      (k.x.product k.a.toHalves k.k.same) w tag
    exact k.x.by_one k.a.toHalves k.k.same (sub_left_inj.mp h'.1)
  · have h' := k.x.exterior_law k.y k.a k.d k.k.same k.st k.eq k.eq'
      k.cut_depth k.flip.cut_depth z
    exact k.x.labelled k.a k.k.same k.k.right h'


end
end Splits

#print axioms Splits.Doubles.score
#print axioms Splits.Doubles.indexed
#print axioms Splits.Doubles.finish

