import Grove
import RootForest

/-! Subset polynomials in Y=1+x with coefficients in Q[t], t=z-1. -/

open Finset Polynomial RootBranch
namespace Splits
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}


def Z (n : ℕ) : P := C ((1+X)^n)

def term (n k : ℕ) : P := Z n * (X-1)^k

def gen (s : Finset α) (W : Lengths α) : P := ∑ A ∈ s.powerset, term (W A) A.card

@[simp] theorem Z_zero : Z 0=1 := by simp [Z]
theorem Z_add (n m : ℕ) : Z (n+m)=Z n*Z m := by simp [Z,pow_add]
theorem Z_ne (n : ℕ) : Z n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => exact C_ne_zero.mpr (edge_ne n)
theorem Z_shape (n : ℕ) : (Z n).map constantCoeff=X^0 := by
  simp [Z,Polynomial.map_C,constantCoeff_apply,coeff_zero_eq_eval_zero]

theorem term_add (n m k l : ℕ) : term (n+m) (k+l)=term n k*term m l := by
  simp only [term,Z_add,pow_add]
  ring

theorem term_degree (n k : ℕ) : (term n k).natDegree=k := by
  rw [term,Z,natDegree_C_mul (show ((1:K)+X)^n≠0 from fun h => Z_ne n (by simp [Z,h])),
    natDegree_pow,show ((X:P)-1).natDegree=1 from by simpa using natDegree_X_sub_C (1:K),mul_one]

omit [DecidableEq α] in
theorem gen_degree (s : Finset α) (W : Lengths α) : (gen s W).natDegree ≤ s.card := by
  apply natDegree_sum_le_of_forall_le
  intro A hA
  rw [term_degree]
  exact card_le_card (mem_powerset.mp hA)

omit [DecidableEq α] in
theorem gen_eval (s : Finset α) (W : Lengths α) (h : W ∅=0) : (gen s W).eval 1=1 := by
  rw [gen,eval_finsetSum,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [term,h]
  · intro A _ ne
    simp [term,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne))]

omit [DecidableEq α] in
theorem gen_spec (s : Finset α) (W : Lengths α) :
    (gen s W).map constantCoeff=X^s.card := by
  classical
  have r := Finset.prod_add (fun _ : α => (X:ℚ[X])-1) (fun _ => (1:ℚ[X])) s
  simp only [sub_add_cancel,prod_const] at r
  rw [gen,Polynomial.map_sum,r]
  refine sum_congr rfl fun A _ => ?_
  simp [term,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Z_shape]

omit [DecidableEq α] in
theorem gen_exact (s : Finset α) (W : Lengths α) : (gen s W).natDegree=s.card := by
  have h := natDegree_map_le (p:=gen s W) (f:=constantCoeff)
  rw [gen_spec,natDegree_pow,natDegree_X,mul_one] at h
  exact le_antisymm (gen_degree _ _) h

omit [DecidableEq α] in
theorem gen_normal (s : Finset α) (W : Lengths α) (h : W ∅=0) : Normal (gen s W) :=
  ⟨gen_eval _ _ h,by rw [gen_spec,gen_exact]⟩

omit [DecidableEq α] in
theorem gen_short (s : Finset α) (u v : Lengths α) (m : ℕ)
    (tail : ∀ A ⊆ s, m<A.card → u A=v A) :
    (gen s u-gen s v).natDegree ≤ m := by
  classical
  rw [gen,gen,← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro A h
  rcases le_or_gt A.card m with z|z
  · exact (natDegree_sub_le _ _).trans (by simpa only [term_degree,max_self] using z)
  · rw [tail A (mem_powerset.mp h) z,sub_self,natDegree_zero]
    exact Nat.zero_le _

theorem sum_pairs {R : Type} [AddCommMonoid R] (st : Disjoint s t)
    (g : Finset α → R) :
    (∑ x ∈ (s∪t).powerset,g x) = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, g (a∪b) := by
  rw [← sum_product']
  refine sum_bij' (fun a _ => (a∩s,a∩t)) (fun p _ => p.1∪p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun a _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro a h
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have i : a ⊆ s := mem_powerset.mp ha
    have j : b ⊆ t := mem_powerset.mp hb
    simp [union_inter_distrib_right,inter_eq_left.mpr i,inter_eq_left.mpr j,
      disjoint_iff_inter_eq_empty.mp (st.mono_left i),
      disjoint_iff_inter_eq_empty.mp (st.symm.mono_left j)]
  · intro a h
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]

theorem gen_product (st : Disjoint s t) (p : ∀ a ⊆ s, ∀ b ⊆ t, W (a∪b)=u a+v b) :
    gen (s∪t) W=gen s u * gen t v := by
  unfold gen
  rw [sum_pairs st,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have as' := mem_powerset.mp ha
  have bt := mem_powerset.mp hb
  rw [p a as' b bt,card_union_of_disjoint (st.mono as' bt),term_add]

theorem gen_stem (s : Finset α) (W u : Lengths α) (n : ℕ)
    (we : W ∅=0) (ue : u ∅=0)
    (p : ∀ a ⊆ s, a.Nonempty → W a=n+u a) :
    gen s W=1+Z n*(gen s u-1) := by
  have m := mem_powerset.mpr (empty_subset s)
  rw [gen,gen,← add_sum_erase _ _ m,← add_sum_erase _ (fun A => term (u A) A.card) m,
    we,ue,card_empty,show term 0 0=1 by simp [term],add_sub_cancel_left,mul_sum]
  refine congrArg (1+·) (sum_congr rfl fun a ha => ?_)
  obtain ⟨ne,h⟩ := mem_erase.mp ha
  rw [p _ (mem_powerset.mp h) (nonempty_iff_ne_empty.mpr ne),term,term,Z_add,mul_assoc]

omit [DecidableEq α] in
theorem gen_congr (e : ∀ a ⊆ s, W a=u a) : gen s W=gen s u := by
  refine sum_congr rfl fun a ha => ?_
  rw [e a (mem_powerset.mp ha)]

end
end Splits

#print axioms Splits.Z_zero
#print axioms Splits.Z_add
#print axioms Splits.Z_ne
#print axioms Splits.Z_shape
#print axioms Splits.term_add
#print axioms Splits.term_degree
#print axioms Splits.gen_degree
#print axioms Splits.gen_eval
#print axioms Splits.gen_spec
#print axioms Splits.gen_exact
#print axioms Splits.gen_normal
#print axioms Splits.gen_short
#print axioms Splits.sum_pairs
#print axioms Splits.gen_product
#print axioms Splits.gen_stem
#print axioms Splits.gen_congr

