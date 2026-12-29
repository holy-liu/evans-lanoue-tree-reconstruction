import Differential
import Penultimate
import UniformCost

/-! Rigidity for a class of equal stems. The full product and the
response of a class are compared only in observed rows. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a l : ℕ}

theorem EvenEnds.cross (k : EvenEnds s W d t V r m l) (a : ℕ) :
    let A := armPoly d (byStem s d m a)
    let B := armPoly r (byStem t r m a)
    let c := (byStem s d m a).card*m
    ∀ j,(crossDelta A B).coeff j≠0 →
      ((crossDelta A B).coeff j).natDegree+s.card≤c+(m+c) := by
  dsimp only
  refine cross_degree (response_identity s d m a) (response_identity t r m a)
    (fun j => (k.p.sweep_size j).trans (Nat.sub_le _ _))
    (fun j => (k.p.response_size a j).trans (Nat.sub_le _ _)) ?_ ?_
    k.sweep_short (k.response_short a) (k.p.arm_size (byStem_sub _ _ _ _)) ?_
  · rw [k.p.sweep_zero k.p.to_arms,F_degree]
  · rw [k.p.sweep_zero k.p.to_arms]
    exact F_nz _ _
  · rw [k.freq a]
    exact k.q.arm_size (byStem_sub _ _ _ _)

theorem EvenEnds.class_bound (k : EvenEnds s W d t V r m l) (a : ℕ) :
    let A := (armPoly d (byStem s d m a)).coeff 0
    let B := (armPoly r (byStem t r m a)).coeff 0
    let c := (byStem s d m a).card*m
    A≠B → (A-B).natDegree+s.card≤c+(m+c) := by
  intro A B c z
  have hp := cost_pos (byStem_sub t r m a)
  have e := k.cross a (byStem s d m a).card
  rw [cross_coeff,arm_last,k.freq a,arm_last,k.top_weights a,← mul_sub] at e
  have h := e (mul_ne_zero (by exact_mod_cast hp.ne') (sub_ne_zero.mpr (Ne.symm z)))
  rw [degree_times_nat hp,← neg_sub,natDegree_neg,← k.freq a] at h
  exact h

theorem EvenEnds.small_class (k : EvenEnds s W d t V r m l) (n : 3*m≤s.card)
    (a : ℕ) (ha : (byStem s d m a).Nonempty)
    (half : 2*((byStem s d m a).card*m)≤s.card) : F s d=F t r := by
  have sub := byStem_sub s d m a
  have sub' := byStem_sub t r m a
  have norm := (k.p.arm_norm sub).trans (k.q.arm_norm sub').symm
  apply k.subclass sub sub' ha
  rw [← arm_zero,← arm_zero]
  have pos := card_pos.mpr ha
  have pos' := pos
  rw [k.freq a] at pos'
  have hb := card_pos.mp pos'
  have g := k.class_bound a
  dsimp only at g
  by_cases one : (byStem s d m a).card=1
  · by_contra z
    have x := positive_difference norm z
    specialize g z
    rw [one,one_mul] at g
    omega
  have y := k.cross a ((byStem s d m a).card-1)
  have h : ((crossDelta (armPoly d (byStem s d m a)) (armPoly r (byStem t r m a))).coeff
      ((byStem s d m a).card-1)).natDegree≤m := by
    by_cases z : (crossDelta (armPoly d (byStem s d m a)) (armPoly r (byStem t r m a))).coeff
        ((byStem s d m a).card-1)=0
    · simp [z]
    · specialize y z;omega
  rw [cross_coeff,arm_penultimate d ha,k.freq a,arm_penultimate r hb] at h
  refine penultimate_unique k.p.pos ?_ ?_ h norm ?_ (oneAt_size sub' hb)
  · rw [k.q.arm_degree sub',← k.freq a,← two_mul]
    exact Nat.mul_le_mul_right m (by omega)
  · by_cases z : (armPoly d (byStem s d m a)).coeff 0=(armPoly r (byStem t r m a)).coeff 0
    · simp [z]
    · specialize g z;omega
  · rw [oneAt_one d ha,oneAt_one r hb,k.one_weights,k.freq]

end
end Splits

#print axioms Splits.EvenEnds.cross
#print axioms Splits.EvenEnds.class_bound
#print axioms Splits.EvenEnds.small_class

