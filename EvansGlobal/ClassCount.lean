import Centered

/-! The frequency of every whole-length mark can be tested until
too few leaves would survive. Two different marks always provide a
class with a sufficiently large exterior when n is at least 3m. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a b : ℕ}

theorem Plot.whole_sum (p : Plot s W d m) (sub : I ⊆ big s d m) :
    massRoot (gather I) d=∑ A ∈ I,whole W d A := by
  induction I using Finset.induction_on with
  | empty => simp [massRoot,gather,root_empty]
  | @insert A I n ih =>
    have k : I ⊆ big s d m := (subset_insert A I).trans sub
    have g := p.grove.peel (sub.trans p.to_arms) n
    have z := g.add p.lay.empty (Finset.Subset.refl _) (Finset.Subset.refl _)
    rw [show gather (insert A I)=A∪gather I from biUnion_insert,sum_insert n]
    change massRoot (A∪gather I) d=massRoot A d+massRoot (gather I) d at z
    rw [z,ih k,p.top_mass (sub (mem_insert_self _ _))]

omit [DecidableEq α] in
theorem ends_dis (a b : ℕ) (n : a≠b) (s : Finset α) (W d : Lengths α) (m : ℕ) :
    Disjoint (ends s W d m a) (ends s W d m b) := by
  exact disjoint_left.mpr fun _ l r => n ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)

theorem Plot.room (p : Plot s W d m) (n : a≠b) :
    ((ends s W d m a).card+(ends s W d m b).card)*m≤s.card := by
  rw [← card_union_of_disjoint (ends_dis a b n _ _ _ _)]
  exact p.pack (union_subset (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _))

theorem Centered.fill (p : Centered s W d m) (n : a≠b)
    (full : ((ends s W d m a).card+(ends s W d m b).card)*m=s.card) :
    W s=(ends s W d m a).card*a+(ends s W d m b).card*b := by
  have j : ends s W d m a ∪ ends s W d m b ⊆ big s d m :=
    union_subset (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _)
  have e := eq_of_subset_of_card_le (gather_sub (j.trans p.to_arms)) (by
    rw [p.picked_card j,card_union_of_disjoint (ends_dis a b n _ _ _ _),full])
  have f := p.whole_sum j
  rw [e,sum_union (ends_dis _ _ n _ _ _ _),
    sum_eq_card_nsmul (s:=ends s W d m a) (b:=a) (fun _ h => (mem_filter.mp h).2),
    sum_eq_card_nsmul (s:=ends s W d m b) (b:=b) (fun _ h => (mem_filter.mp h).2),
    smul_eq_mul,smul_eq_mul] at f
  rw [p.large (Finset.Subset.refl _) (by have := p.many;omega)]
  exact f

theorem Comparison.at_least (k : Comparison s W d t V r m)
    (a j : ℕ) (n : m+j*m<s.card) :
    j≤(ends s W d m a).card ↔ j≤(ends t V r m a).card := by
  rw [← weight_pos (ends_sub s W d m a),← weight_pos (ends_sub t V r m a),
      weight_eq (k.p.class_eq k.q.toPlot k.p.pos k.size k.equal a j n)]

theorem Comparison.visible (k : Comparison s W d t V r m) (a : ℕ) :
    0<(ends s W d m a).card ↔ 0<(ends t V r m a).card :=
  k.at_least a 1 (by rw [one_mul];exact k.p.many)

theorem Comparison.enough (k : Comparison s W d t V r m)
    (pos : 0<(ends s W d m a).card)
    (eq : (ends s W d m a).card=(ends t V r m a).card)
    (gap : m+m+(ends s W d m a).card*m≤s.card) : F s d=F t r := by
  have i := k.p.pos
  refine k.large_exterior (ends_sub _ _ _ _ a) (ends_sub _ _ _ _ a)
    (card_pos.mp pos) eq (by omega) ?_ ?_
  · exact k.p.class_eq k.q.toPlot i k.size k.equal a _ (by omega)
  · exact k.p.class_eq k.q.toPlot i k.size k.equal a _ (by
      have := Nat.mul_le_mul_right m (Nat.sub_le (ends s W d m a).card 1)
      omega)

theorem Comparison.strict_room (k : Comparison s W d t V r m)
    (pos : 0<(ends s W d m a).card)
    (gap : m+m+(ends s W d m a).card*m<s.card) : F s d=F t r := by
  have h := k.at_least a (ends s W d m a).card (by omega)
  have j := k.at_least a ((ends s W d m a).card+1) (by rw [Nat.succ_mul];omega)
  exact k.enough pos (by omega) gap.le

theorem Comparison.count_three (k : Comparison s W d t V r m) (n : s.card=3*m)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  have e := (k.visible a).mp i
  have f := (k.visible b).mp j
  have l := Nat.le_of_mul_le_mul_right ((k.p.room ne).trans_eq n) k.p.pos
  have g := Nat.le_of_mul_le_mul_right ((k.q.room ne).trans_eq (k.size.symm.trans n)) k.p.pos
  by_cases v : (ends s W d m a).card=1 ∧ (ends t V r m a).card=1
  · exact k.enough i (by omega) (by rw [v.1,one_mul];omega)
  by_cases w : (ends s W d m b).card=1 ∧ (ends t V r m b).card=1
  · exact k.enough j (by omega) (by rw [w.1,one_mul];omega)
  have c := k.p.fill ne (by rw [show (ends s W d m a).card+(ends s W d m b).card=3 by omega,n])
  have h := k.q.fill ne (by rw [show (ends t V r m a).card+(ends t V r m b).card=3 by omega,
    ← n,k.size])
  have z := total_observed k.size k.equal
  rw [c,h] at z
  rcases (show ((ends s W d m a).card=1 ∧ (ends s W d m b).card=2 ∧
      (ends t V r m a).card=2 ∧ (ends t V r m b).card=1) ∨
    ((ends s W d m a).card=2 ∧ (ends s W d m b).card=1 ∧
      (ends t V r m a).card=1 ∧ (ends t V r m b).card=2) by omega) with
      ⟨aa,bb,cc,dd⟩|⟨aa,bb,cc,dd⟩ <;> rw [aa,bb,cc,dd] at z <;> omega

theorem Comparison.two_values (k : Comparison s W d t V r m) (n : 3*m≤s.card)
    (ne : a≠b) (i : 0<(ends s W d m a).card) (j : 0<(ends s W d m b).card) :
    F s d=F t r := by
  rcases n.eq_or_lt with w|w
  · exact k.count_three w.symm ne i j
  have h := k.p.room ne
  rw [add_mul] at h
  by_cases g : m+m+(ends s W d m a).card*m<s.card
  · exact k.strict_room i g
  by_cases l : m+m+(ends s W d m b).card*m<s.card
  · exact k.strict_room j l
  have v : 2≤(ends s W d m a).card := by
    by_contra z;rw [show (ends s W d m a).card=1 by omega,one_mul] at g;omega
  have y : 2≤(ends s W d m b).card := by
    by_contra z;rw [show (ends s W d m b).card=1 by omega,one_mul] at l;omega
  have c := Nat.mul_le_mul_right m v
  have d' := Nat.mul_le_mul_right m y
  have sz : s.card=4*m := by omega
  have o := Nat.le_of_mul_le_mul_right ((k.p.room ne).trans_eq sz) k.p.pos
  have p := Nat.le_of_mul_le_mul_right ((k.q.room ne).trans_eq (k.size.symm.trans sz)) k.p.pos
  have A := (k.at_least a 2 (by omega)).mp v
  have B := (k.at_least b 2 (by omega)).mp y
  exact k.enough i (by omega) (by rw [show (ends s W d m a).card=2 by omega];omega)


end
end Splits

#print axioms Splits.Plot.whole_sum
#print axioms Splits.ends_dis
#print axioms Splits.Plot.room
#print axioms Splits.Centered.fill
#print axioms Splits.Comparison.at_least
#print axioms Splits.Comparison.visible
#print axioms Splits.Comparison.enough
#print axioms Splits.Comparison.strict_room
#print axioms Splits.Comparison.count_three
#print axioms Splits.Comparison.two_values

