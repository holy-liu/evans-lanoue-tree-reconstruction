import Mathlib.Algebra.Algebra.Rat
import ShiftedTest
import Distinct
import MarkCarriers

/-! The signed observation of every mixed product of at least two
arms, with a rational removal parameter. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

variable {f : Label}

def armPart (d : Lengths α) (A : Finset α) := F A d-1
def tagP (d : Lengths α) (M : ℕ) (f : Label) (A : Finset α) :=
  scalar (label d M f A)

theorem scalar_map (x : ℚ) : scalar x=algebraMap ℚ P x := by
  simp [scalar,Polynomial.algebraMap_apply]

theorem probe_rat (g : Probe) (x : ℚ) (A : P) :
    g (scalar x*A)=(x:ℝ)*g A := by
  rw [scalar_map,← Algebra.smul_def,map_rat_smul]
  exact Rat.smul_def _ _

theorem probe_marks (d : Lengths α) (M : ℕ) (f : Label) (v : ℚ) (J : Finset (Finset α))
    (g : Probe) (A : P) :
    g ((∏ i ∈ J,(scalar v-tagP d M f i))*A)=(∏ i ∈ J,labelWeight d M f v i)*g A := by
  have z : (∏ i ∈ J,(scalar v-tagP d M f i))=
      scalar (∏ i ∈ J,(v-f (deep d M i))) := by
    simp only [tagP,label,scalar_map,map_prod,map_sub]
  rw [z,probe_rat]
  simp [labelWeight,Rat.cast_prod]

theorem Crown.marked_obs (p : Crown s W d m) (z : Flat s d m a)
    (M : ℕ) (f : Label) (v : ℚ) (le : j+2≤(big s d m).card) (g : Probe) :
    ensemble s W (big s d m) (labelWeight d M f v) j
      (shiftedTest ((big s d m).card-j) m a g)=
    g (MarkCarriers.marked (big s d m) j (armPart d) (tagP d M f) (scalar v)) := by
  rw [ensemble,MarkCarriers.marked,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨x,k⟩ := mem_powersetCard.mp hJ
  have q := p.leftover x
  have h : Flat (rest s J) d m a := by
    rw [Flat,p.remaining x]
    exact fun C h => z C (mem_sdiff.mp h).1
  have eq : (big (rest s J) d m).card=(big s d m).card-j := by
    rw [p.remaining x,card_sdiff_of_subset x,k]
  rw [q.observe_shift h eq (by omega),p.remaining x,MarkCarriers.term,probe_marks]
  rfl

theorem Highest.marked_eq (k : Highest s W d t V r m l a M) (f : Label) (v : ℚ)
    (le : j+2≤(big s d m).card) :
    MarkCarriers.marked (big s d m) j (armPart d) (tagP d M f) (scalar v)=
      MarkCarriers.marked (big t r m) j (armPart r) (tagP r M f) (scalar v) := by
  apply probes
  intro g
  rw [← k.x.marked_obs k.left_flat _ _ _ le,
    ← k.y.marked_obs k.right_flat _ _ _ (le.trans_eq k.card),k.signed f v j le,k.card]

theorem Highest.total_parts (k : Highest s W d t V r m l a M) :
    (∏ A ∈ big s d m,armPart d A)=∏ A ∈ big t r m,armPart r A := by
  change shifted d (big s d m)=shifted r (big t r m)
  apply probes
  intro g
  have h := k.three
  rw [← k.x.observe_shift k.left_flat rfl (by omega),
    ← k.y.observe_shift k.right_flat rfl (by rw [← k.card];omega),k.card,k.equal]

end
end Splits

#print axioms Splits.scalar_map
#print axioms Splits.probe_rat
#print axioms Splits.probe_marks
#print axioms Splits.Crown.marked_obs
#print axioms Splits.Highest.marked_eq
#print axioms Splits.Highest.total_parts

