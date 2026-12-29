import Major

/-! Ordinary subset polynomial across any bridge. The endpoint weights
may include stems, even on both sides at once. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open RootBranch Polynomial

def partTerm (W : Lengths α) (A : Finset α) := if A=∅ then 0 else term (W A) A.card

theorem partial_sum (s : Finset α) (z : W ∅=0) :
    (∑ A ∈ s.powerset,partTerm W A)=gen s W-1 := by
  have k : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  rw [gen,← sum_erase_add _ _ k,← sum_erase_add s.powerset (fun A => term (W A) A.card) k,
    z,card_empty,show term 0 0=1 by simp [term],add_sub_cancel_right]
  rw [show partTerm W ∅=0 by simp [partTerm],add_zero]
  refine sum_congr rfl fun T ht => ?_
  rw [partTerm,if_neg (mem_erase.mp ht).1]

theorem bridge_gen {r : Lengths α} {e : ℕ} (dis : Disjoint A B) (z : W ∅=0) (l : u ∅=0)
    (d : r ∅=0) (cross : ∀ X ⊆ A,∀ Y ⊆ B,X.Nonempty → Y.Nonempty → W (X∪Y)=u X+e+r Y) :
    gen (A∪B) W=gen A W+gen B W-1+Z e*((gen A u-1)*(gen B r-1)) := by
  have k (X : Finset α) (hx : X ⊆ A) (Y : Finset α) (hy : Y ⊆ B) :
      term (W (X∪Y)) (X∪Y).card=(if Y=∅ then term (W X) X.card else 0)+
        (if X=∅ then partTerm W Y else 0)+Z e*(partTerm u X*partTerm r Y) := by
    rcases X.eq_empty_or_nonempty with a|nx
    · subst X
      by_cases b : Y=∅ <;> simp [partTerm,b]
    rcases Y.eq_empty_or_nonempty with b|ny
    · simp [b,partTerm]
    simp only [partTerm,if_neg nx.ne_empty,if_neg ny.ne_empty,cross X hx Y hy nx ny,
      card_union_of_disjoint (dis.mono hx hy),zero_add]
    rw [term_add,term,term,term,Z_add]
    ring
  conv => lhs;rw [gen,sum_pairs dis]
  trans ∑ X ∈ A.powerset,∑ Y ∈ B.powerset,((if Y=∅ then term (W X) X.card else 0)+
        (if X=∅ then partTerm W Y else 0)+Z e*(partTerm u X*partTerm r Y))
  · exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy =>
      k _ (mem_powerset.mp hx) _ (mem_powerset.mp hy)
  simp_rw [sum_add_distrib]
  rw [sum_comm (s:=A.powerset) (t:=B.powerset) (f:=fun X Y => if X=∅ then partTerm W Y else 0)]
  simp only [sum_ite_eq',mem_powerset,empty_subset,if_true,← mul_sum,← sum_mul,partial_sum _ z,
    partial_sum _ l,partial_sum _ d]
  rw [← add_sub_assoc]
  rfl

theorem Major.exterior (x : Major s A B C W u h m b) :
    gen (s\C) W=gen (A\C) W+gen B W-1+Z (u A)*((F (A\C) u-1)*(child B u-1)) := by
  rw [x.outside x.mem]
  refine bridge_gen (x.dis.mono_left sdiff_subset) x.layout.zero (root_empty _ _) (root_empty _ _)
    (fun P hP Q hQ pn qn => ?_)
  rw [x.join.full _ (hP.trans sdiff_subset) _ hQ pn qn,x.within x.mem hP]
  rfl

theorem Major.internal (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    gen ((A\C)∪(B\D)) W=gen (A\C) W+gen (B\D) W-1+
      Z (u A)*((F (A\C) u-1)*(F (B\D) u-1)) := by
  refine bridge_gen (x.dis.mono sdiff_subset sdiff_subset) x.layout.zero
    (root_empty _ _) (root_empty _ _) (fun P hP Q hQ pn qn => ?_)
  rw [x.join.full _ (hP.trans sdiff_subset) _ (hQ.trans sdiff_subset) pn qn,
    x.within x.mem hP,y.within y.mem hQ]

theorem Major.same_exterior [Nonempty β]
    (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V) (sm : F (A\C) u=F (A'\C') v)
    (ex : gen (s\C) W=gen (t\C') V) : Same s u t v := by
  have z := (x.residual x.mem).from_root (a.residual a.mem) sm
  have k := gen_eq (x.flip.size.trans a.flip.size.symm) right
  rw [x.exterior,a.exterior,← z,← k,← sm,← x.end_length a.toHalves same] at ex
  apply x.flip.by_one a.flip same
  exact sub_left_inj.mp (mul_left_cancel₀ (nonunit (x.res_nonempty x.mem) u)
    (mul_left_cancel₀ (Z_ne _) (add_left_cancel ex)))

theorem Major.single [Nonempty β] (x : Major s A B C W u h m b)
    (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (right : nu B W=nu B' V)
    (off : big B u m=∅) (off' : big B' v m=∅) (sm : F (A\C) u=F (A'\C') v) :
    Same s u t v := by
  have k (g : Record → ℝ) := congrFun (x.mix_eq a.toHalves same) g
  simp only [x.only_out off,a.only_out off'] at k
  have z := k (fun _ => 1)
  simp only [nu_mass,mul_one] at z
  have l : (u C:ℝ)≠0 := by exact_mod_cast x.st.ne'
  have h : nu (s\C) W=nu (t\C') V := by
    funext g
    exact mul_left_cancel₀ l ((k g).trans (by rw [z]))
  exact x.same_exterior a same right sm (gen_eq (x.out_size.trans a.out_size.symm) h)


end
end Splits

#print axioms Splits.partial_sum
#print axioms Splits.bridge_gen
#print axioms Splits.Major.exterior
#print axioms Splits.Major.internal
#print axioms Splits.Major.same_exterior
#print axioms Splits.Major.single

