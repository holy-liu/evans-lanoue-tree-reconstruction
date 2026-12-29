import Ensemble
import SwapLift

/-! Retaining one member of a class. Dividing out an observed positive
mass is carried out over the rational coefficient ring. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def scalar (q : ℚ) : P := Polynomial.C (Polynomial.C q)
def byMass (n : ℕ) (H : P) : P := scalar ((n:ℚ)⁻¹)*H

theorem scalar_cast (n : ℕ) : scalar (n:ℚ)=(n:P) := by simp [scalar]
theorem scalar_ne {q : ℚ} (p : q≠0) : scalar q≠0 := C_ne_zero.mpr (C_ne_zero.mpr p)
theorem scalar_mul (p q : ℚ) : scalar p*scalar q=scalar (p*q) := by simp [scalar]
theorem scalar_spec (p : ℚ) : (scalar p).map constantCoeff=Polynomial.C p := by
  simp [scalar,Polynomial.map_C,constantCoeff_apply,coeff_zero_eq_eval_zero]

theorem scale_byMass {n : ℕ} (z : 0<n) (L : P) : (n:P)*byMass n L=L := by
  rw [byMass,← scalar_cast,← mul_assoc,scalar_mul,mul_inv_cancel₀ (by exact_mod_cast z.ne')]
  simp [scalar]

theorem byMass_scale {n : ℕ} (z : 0<n) (L : P) : byMass n ((n:P)*L)=L := by
  rw [byMass,mul_left_comm];exact scale_byMass z L

theorem byMass_degree (n : ℕ) (L : P) : (byMass n L).natDegree≤L.natDegree := by
  apply natDegree_mul_le.trans
  simp [scalar]

theorem byMass_short {U V : P} (n : ℕ) (z : (U-V).natDegree≤m) :
    (byMass n U-byMass n V).natDegree≤m := by
  rw [byMass,byMass,← mul_sub]
  exact (byMass_degree n _).trans z

theorem byMass_spec {n : ℕ} (z : 0<n) {L : P} {R : K}
    (h : L.map constantCoeff=(n:K)*R) : (byMass n L).map constantCoeff=R := by
  have g := congrArg (fun B : P => B.map constantCoeff) (scale_byMass z L)
  simp only [Polynomial.map_mul,Polynomial.map_natCast,h] at g
  exact mul_left_cancel₀ (by exact_mod_cast z.ne' : (n:K)≠0) g

theorem byMass_one {n : ℕ} (z : 0<n) {L : P} (h : L.eval 1=(n:K)) :
    (byMass n L).eval 1=1 := by
  have g := congrArg (fun B : P => B.eval 1) (scale_byMass z L)
  simp only [eval_mul,eval_natCast,h] at g
  exact mul_left_cancel₀ (by exact_mod_cast z.ne' : (n:K)≠0) (g.trans (mul_one _).symm)

theorem omit_one {R : Type} [AddCommMonoid R] (s : Finset α) (h : s.Nonempty)
    (f : Finset α → R) : (∑ T ∈ s.powersetCard (s.card-1),f T)=∑ i ∈ s,f (s.erase i) := by
  rw [complements s 1 (card_pos.mpr h),powersetCard_one,sum_map]
  exact sum_congr rfl fun i _ => by simp [sdiff_singleton_eq_erase]

theorem Plot.apart_one (p : Plot s W d m) (sub : I ⊆ arms s d) (a : C ∈ I) :
    Apart C (rest s I) d := by
  refine ⟨(p.neighbors sub).1.mono_left (part a),?_⟩
  intro T k z
  have i := k.trans (union_subset (arm_sub (sub a)) (rest_sub _ _))
  by_cases n : Disjoint C T
  · exact .inr fun _ ht => (mem_union.mp (k ht)).resolve_left (fun r => disjoint_left.mp n r ht)
  · exact .inl (p.grove.exhaust (sub a) z i n)

theorem Plot.put_back (p : Plot s W d m) (sub : I ⊆ arms s d) (a : C ∈ I) :
    rest s (I.erase C)=C∪rest s I :=
  rest_change s I a (arm_sub (sub a)) fun _ hT => p.grove.disj (sub a) (sub hT)

def oneAt (I : Finset (Finset α)) (d : Lengths α) :=
  ∑ C ∈ I,(cost d (I.erase C):P)*F C d

def averageOne (I : Finset (Finset α)) (d : Lengths α) :=
  byMass (weightAt I d (I.card-1)) (oneAt I d)

theorem Plot.one_retained (p : Plot s W d m) (sub : I ⊆ big s d m) (k : I.Nonempty) :
    rootedAt s d I (I.card-1)=F (rest s I) d*oneAt I d := by
  rw [rootedAt,omit_one I k,oneAt,mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [p.put_back (sub.trans p.to_arms) hC,(p.apart_one (sub.trans p.to_arms) hC).F_mul p.lay.empty]
  ring

theorem average_spec (sub : I ⊆ big s d m) (k : I.Nonempty) :
    (averageOne I d).map constantCoeff=X^m := by
  apply byMass_spec ((weight_pos sub).mpr (Nat.sub_le _ 1))
  rw [oneAt,Polynomial.map_sum,weightAt,omit_one I k,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun C hC => ?_
  rw [Polynomial.map_mul,Polynomial.map_natCast,F_spec,(mem_big.mp (sub hC)).2.2]

theorem average_one (sub : I ⊆ big s d m) (k : I.Nonempty) :
    (averageOne I d).eval 1=1 := by
  apply byMass_one ((weight_pos sub).mpr (Nat.sub_le _ 1))
  rw [oneAt,eval_finsetSum,weightAt,omit_one I k,Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_natCast,(F_normal _ _).value,mul_one]

theorem Plot.scaled_average (p : Plot s W d m) (sub : I ⊆ big s d m) (k : I.Nonempty) :
    byMass (weightAt I d (I.card-1)) (rootedAt s d I (I.card-1))=
      F (rest s I) d*averageOne I d := by
  rw [p.one_retained sub k,averageOne,byMass,byMass,mul_left_comm]

theorem all_removed (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (g : Record → ℝ) :
    ensemble s W I (stems d) I.card g=(cost d I:ℝ)*nu (rest s I) W g := by
  rw [ensemble_stems,powersetCard_self,sum_singleton]

theorem law_removed (_sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I'.card) :
    nu (rest s I) W=nu (rest t I') V := by
  have g := congrFun e (fun _ => 1)
  rw [all_removed,all_removed,nu_mass,nu_mass,mul_one,mul_one] at g
  funext f
  have z := congrFun e f
  rw [all_removed,all_removed,g] at z
  exact mul_left_cancel₀ (by exact_mod_cast (cost_pos sub').ne' : (cost r I':ℝ)≠0) z


end
end Splits

#print axioms Splits.scalar_cast
#print axioms Splits.scalar_ne
#print axioms Splits.scalar_mul
#print axioms Splits.scalar_spec
#print axioms Splits.scale_byMass
#print axioms Splits.byMass_scale
#print axioms Splits.byMass_degree
#print axioms Splits.byMass_short
#print axioms Splits.byMass_spec
#print axioms Splits.byMass_one
#print axioms Splits.omit_one
#print axioms Splits.Plot.apart_one
#print axioms Splits.Plot.put_back
#print axioms Splits.Plot.one_retained
#print axioms Splits.average_spec
#print axioms Splits.average_one
#print axioms Splits.Plot.scaled_average
#print axioms Splits.all_removed
#print axioms Splits.law_removed

