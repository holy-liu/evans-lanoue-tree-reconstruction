import Assignment
import LowBranch

/-! Combining all possible multiplicities and assignments. In the
large-arm case no induction hypothesis about the halves is needed. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


theorem Halves.dichotomy (p : Halves s A B W u h m b) (z : b<m) :
    (∃ C, Major s A B C W u h m b) ∨ (big A u m=∅ ∧ ∃ D, Major s B A D W u h m b) := by
  rcases (big A u m).eq_empty_or_nonempty with k|⟨C,a⟩
  · have r := p.peak.seen
    rw [p.split_big,k,empty_union] at r
    obtain ⟨D,d⟩ := r
    exact .inr ⟨k,D,p.flip,z,d⟩
  · exact .inl ⟨C,p,z,a⟩

variable [Nonempty β]

theorem Paired.matched (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (g : Matched A B C D u A' B' C' D' v) : Same s u t v := by
  obtain ⟨l,r,g⟩ := g
  by_cases z : u C=u D
  · have w : ResidualPair A B C D u A' B' C' D' v := by
      rcases g with eq|⟨_,q⟩
      · exact .inl eq
      · exact x.res_pair y a d k.same z l r q
    exact Doubles.finish ⟨k,x,y,a,d,z,l,r,w⟩
  · obtain ⟨p,q⟩ := g.resolve_right (fun e => z e.1)
    exact x.distinct y a d k.same k.left k.right l r p q z

theorem Paired.permuted (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (g : Matched A B C D u B' A' D' C' v) (same : nu A W=nu B W) : Same s u t v := by
  obtain ⟨l,r,g⟩ := g
  by_cases z : u C=u D
  · refine k.matched x y a d ⟨z.trans r,z.symm.trans l,.inr ⟨z,?_⟩⟩
    rw [add_comm (F (A'\C') v)]
    rcases g with ⟨p,q⟩|⟨_,q⟩
    · rw [p,q]
    · exact q
  · obtain ⟨p,q⟩ := g.resolve_right (fun e => z e.1)
    exact x.distinct y d a k.same (same.trans k.right) (same.symm.trans k.left) l r p q z

theorem Paired.distinct_laws (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (ne : nu A W≠nu B W) : Same s u t v := by
  obtain ⟨_,a,l,g⟩ := k.has_other x ne
  rcases (big B u m).eq_empty_or_nonempty with z|⟨D,w⟩
  · have missing : big B' v m=∅ := by
      by_contra q
      obtain ⟨D',p⟩ := nonempty_iff_ne_empty.mpr q
      have d : Major t B' A' D' V v h m b := ⟨k.q.flip,x.high,p⟩
      exact x.exclusive a d k.same k.left k.right z
    exact x.single a k.same k.right z missing g
  · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,w⟩
    obtain ⟨_,d,r,j⟩ := k.flip.has_other y ne.symm
    exact k.matched x y a d ⟨l,r,.inl ⟨g,j⟩⟩

theorem Paired.equal_laws (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (eq : nu A W=nu B W) : Same s u t v := by
  rcases k.q.dichotomy x.high with ⟨_,a⟩|⟨w,_,a⟩
  · rcases (big B u m).eq_empty_or_nonempty with z|⟨D,j⟩
    · rcases (big B' v m).eq_empty_or_nonempty with f|⟨_,r⟩
      · exact x.single a k.same k.right z f (x.single_pair a k.same k.left k.right z f)
      · exact (x.exclusive a ⟨k.q.flip,x.high,r⟩ k.same k.left k.right z).elim
    · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,j⟩
      rcases (big B' v m).eq_empty_or_nonempty with f|⟨D',r⟩
      · exact (a.exclusive x y k.same.symm k.left.symm k.right.symm f).elim
      · have d : Major t B' A' D' V v h m b := ⟨k.q.flip,x.high,r⟩
        rcases x.match_both y a d k.same k.left k.right with q|q
        · exact k.matched x y a d q
        · exact k.permuted x y a d q eq
  · have l := eq.trans k.right
    have r := eq.symm.trans k.left
    rcases (big B u m).eq_empty_or_nonempty with z|⟨D,j⟩
    · exact x.single a k.same r z w (x.single_pair a k.same l r z w)
    · have y : Major s B A D W u h m b := ⟨k.p.flip,x.high,j⟩
      exact (a.exclusive x y k.same.symm l.symm r.symm w).elim

theorem Paired.with_large (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) : Same s u t v := by
  by_cases l : nu A W=nu B W
  · exact k.equal_laws x l
  · exact k.distinct_laws x l

theorem Paired.high (k : Paired s A B W u t A' B' V v h m b) (l : b<m) : Same s u t v := by
  rcases k.p.dichotomy l with ⟨_,x⟩|⟨_,_,x⟩
  · exact k.with_large x
  · exact k.flip.with_large x

theorem Good.balanced_step [Nonempty α] (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) (e : Balanced s u A)
    (many : 2<s.card) (ih : Recover A.card) : Same s u t v := by
  obtain ⟨m,x⟩ := p.peak many
  have l := x.minor
  have i := e.2
  have k : Halves s A (s\A) W u A.card m (A.card-m) := ⟨p,e,rfl,x,rfl,by omega⟩
  exact Splits.balanced_step p q n same k ih fun _ _ a => a.high


end
end Splits

#print axioms Splits.Halves.dichotomy
#print axioms Splits.Paired.matched
#print axioms Splits.Paired.permuted
#print axioms Splits.Paired.distinct_laws
#print axioms Splits.Paired.equal_laws
#print axioms Splits.Paired.with_large
#print axioms Splits.Paired.high
#print axioms Splits.Good.balanced_step

