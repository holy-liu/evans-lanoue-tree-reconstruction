import Layout
import GrovePoly
import GlobalLift

/-! Global product constraints. At a root, every mixed sample is rooted.
The correction for forgetting a root is additive over branches. -/

open Finset Polynomial RootBranch
namespace Splits
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}


def correction (s : Finset α) (W d : Lengths α) := F s d-gen s W

theorem Layout.zero (p : Layout s W d) : W ∅=0 := by
  rw [p.eq _ (empty_subset _),plain_empty]

theorem Layout.add (p : Layout s W d) (eq : s=a∪b) (c : Apart a b d) :
    correction s W d=correction a W d+correction b W d := by
  subst s
  let f (A : Finset α) (B : Finset α) :=
    term (root A d B) B.card-term (W B) B.card
  have z (A : Finset α) : f A ∅=0 := by simp [f,p.zero,root_empty]
  have diff (A : Finset α) : correction A W d=∑ B ∈ A.powerset,f A B := by
    rw [correction,F,gen,gen,← sum_sub_distrib]
  have h (x : Finset α) (hx : x ⊆ a) (y : Finset α) (hy : y ⊆ b) :
      f (a∪b) (x∪y)=(if y=∅ then f a x else 0)+(if x=∅ then f b y else 0) := by
    rcases x.eq_empty_or_nonempty with k|nx
    · rw [k,empty_union,z,if_pos rfl,ite_self,zero_add]
      have t := c.add p.empty (empty_subset _) hy
      rw [empty_union,root_empty,zero_add] at t
      simp [f,t]
    rcases y.eq_empty_or_nonempty with k|ny
    · rw [k,union_empty,z,if_pos rfl,ite_self,add_zero]
      have t := c.add p.empty hx (empty_subset _)
      rw [union_empty,root_empty,add_zero] at t
      simp [f,t]
    simp only [f,c.add p.empty hx hy,p.cross rfl c hx hy nx ny,sub_self,if_neg nx.ne_empty,
      if_neg ny.ne_empty,add_zero]
  rw [diff,diff,diff,sum_pairs c.1]
  trans ∑ x ∈ a.powerset, ∑ y ∈ b.powerset,
    ((if y=∅ then f a x else 0)+(if x=∅ then f b y else 0))
  · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      h _ (mem_powerset.mp hx) _ (mem_powerset.mp hy)
  simp_rw [sum_add_distrib]
  congr 1
  · simp
  · rw [sum_comm];simp

theorem Layout.corrections (p : Layout s W d) {B : Finset (Finset α)}
    (sub : B ⊆ arms s d) : correction (gather B) W d=∑ a ∈ B,correction a W d := by
  induction B using Finset.induction_on with
  | empty => simp [correction,gather,gen,term,p.zero]
  | @insert a B n ih =>
    have l : B ⊆ arms s d := (subset_insert a B).trans sub
    rw [(p.on_arms sub).add (a:=a) (b:=gather B) biUnion_insert (p.toGrove.peel sub n),
      ih l,sum_insert n]

theorem Layout.aggregate (p : Layout s W d) :
    F s d=gen s W+∑ a ∈ arms s d,correction a W d := by
  rw [← p.corrections (Finset.Subset.refl _),p.toGrove.union_arms,correction]
  ring

theorem Layout.two (p : Layout s W d) (eq : s=a∪b) (c : Apart a b d) :
    gen s W = gen a W + gen b W - 1 + (F a d-1)*(F b d-1) := by
  have x := p.add eq c
  have t : F s d=F a d*F b d := by rw [eq,c.F_mul p.empty]
  unfold correction at x
  rw [t] at x
  linear_combination -x

def Bound (s : Finset α) (d : Lengths α) (m : ℕ) := ∀ a ∈ arms s d, a.card ≤ m

theorem Layout.short (p : Layout s W d) {m : ℕ} (size : Bound s d m) :
    (F s d-gen s W).natDegree ≤ m := by
  apply gen_short
  exact fun A hA z => (p.large hA fun B hB => (size B hB).trans_lt z).symm

theorem vanish {A H : P} (dv : A ∣ H) (deg : H.natDegree ≤ A.natDegree)
    (norm : A.eval 1=1) (zero : H.eval 1=0) : H=0 := by
  obtain ⟨B,rfl⟩ := dv
  rw [eval_mul,norm,one_mul] at zero
  by_cases z : B=0
  · rw [z,mul_zero]
  have n : A≠0 := by rintro rfl;simp at norm
  rw [natDegree_mul n z] at deg
  have e := eq_C_of_natDegree_eq_zero (p:=B) (by omega)
  rw [e,eval_C] at zero
  rw [e,zero,map_zero,mul_zero]

theorem common_factor {t : Finset β} {V r : Lengths β} (p : Layout s W d)
    (q : Layout t V r) {m : ℕ} (sm : Bound s d m) (tm : Bound t r m)
    (eq : gen s W=gen t V) (A : P) (size : m ≤ A.natDegree)
    (one : A.eval 1=1) (l : A ∣ F s d) (j : A ∣ F t r) : F s d=F t r := by
  apply sub_eq_zero.mp
  refine vanish (dvd_sub l j) ?_ one ?_
  · have h := p.short sm
    rw [eq] at h
    rw [show F s d-F t r=(F s d-gen t V)-(F t r-gen t V) by ring]
    exact (natDegree_sub_le _ _).trans (max_le (h.trans size) ((q.short tm).trans size))
  · rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]

end
end Splits

#print axioms Splits.Layout.zero
#print axioms Splits.Layout.add
#print axioms Splits.Layout.corrections
#print axioms Splits.Layout.aggregate
#print axioms Splits.Layout.two
#print axioms Splits.Layout.short
#print axioms Splits.vanish
#print axioms Splits.common_factor

