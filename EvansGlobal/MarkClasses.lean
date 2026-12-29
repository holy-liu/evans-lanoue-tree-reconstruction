import DeepComparison

/-! Complementary deletion experiments determine the multiplicity
of every observable mark, with no labelling of arms. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

set_option synthInstance.maxSize 512
def markedFactors (s : Finset α) (f : α → P) : P[X] :=
  ∏ i ∈ s,(Polynomial.C (f i)+X)

theorem factors_expand (s : Finset α) (f : α → P) :
    markedFactors s f=∑ j ∈ range (s.card+1),Polynomial.C (elem s f j)*X^(s.card-j) := by
  rw [markedFactors]
  erw [Finset.prod_add (fun i => Polynomial.C (f i)) (fun _ => X) s,
    ← UniformOrders.collect]
  refine sum_congr rfl fun j hJ => ?_
  rw [elem,map_sum,sum_mul]
  refine sum_congr rfl fun J h => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp h
  rw [map_prod,prod_const,card_sdiff_of_subset sub,k]

theorem factors_count (s : Finset α) (t : Finset β) (f : α → P) (g : β → P)
    (e : markedFactors s f=markedFactors t g)
    (p : P → Prop) [DecidablePred p] :
    (s.filter (fun i => p (f i))).card=(t.filter (fun i => p (g i))).card := by
  unfold markedFactors at e
  induction s using Finset.induction_on generalizing t with
  | empty =>
      have v : t=∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have h := congrArg (Polynomial.eval (-g j)) e
        rw [prod_empty,eval_one,eval_prod,prod_eq_zero hj
          (by rw [eval_add,eval_C,eval_X,add_neg_cancel])] at h
        exact one_ne_zero h
      simp [v]
  | @insert i s n ih =>
      rw [prod_insert n] at e
      have z : ∃ j ∈ t,g j=f i := by
        by_contra! h
        have a := congrArg (Polynomial.eval (-f i)) e
        rw [eval_mul,eval_add,eval_C,eval_X,add_neg_cancel,zero_mul,eval_prod] at a
        refine (prod_ne_zero_iff.mpr ?_) a.symm
        intro j hj
        rw [eval_add,eval_C,eval_X,← sub_eq_add_neg]
        exact sub_ne_zero.mpr (h j hj)
      obtain ⟨j,hj,mj⟩ := z
      rw [← mul_prod_erase t _ hj,mj] at e
      have k : Polynomial.C (f i)+X≠0 := by
        intro x
        have q := congrArg (fun v : P[X] => v.coeff 1) x
        simp [coeff_add] at q
      have u := ih (t.erase j) (mul_left_cancel₀ k e)
      conv => rhs;arg 1;arg 2;rw [← insert_erase hj]
      rw [filter_insert,filter_insert,mj]
      split
      · rw [card_insert_of_notMem (fun w => n (mem_filter.mp w).1),
          card_insert_of_notMem (fun w => notMem_erase _ _ (mem_filter.mp w).1),u]
      · exact u

theorem Highest.same_marks (k : Highest s W d t V r m l a M)
    (p : P → Prop) [DecidablePred p] :
    ((big s d m).filter fun A => p (deep d M A)).card=
      ((big t r m).filter fun A => p (deep r M A)).card := by
  apply factors_count (big s d m) (big t r m) (deep d M) (deep r M) _ p
  rw [factors_expand,factors_expand,← k.card]
  exact sum_congr rfl fun j hj => by
    rw [k.full_marks j (Nat.le_of_lt_succ (mem_range.mp hj))]

end
end Splits

#print axioms Splits.factors_expand
#print axioms Splits.factors_count
#print axioms Splits.Highest.same_marks

