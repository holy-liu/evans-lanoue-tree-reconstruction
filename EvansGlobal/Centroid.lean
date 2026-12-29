import Mathlib.Tactic.LinearCombination
import Orientation
import GroveUnique

/-! Passing from recovered rooted polynomials to an isometry of splits.
The two orientations of the balanced edge are kept separate. -/
open Finset Polynomial RootBranch
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t c : Finset β} {u W d : Lengths α} {v V r : Lengths β}

theorem MapOn.diff {f : α → β} (q : MapOn s d t r f) (h : a ⊆ s) :
    (s\a).image f=t\a.image f := by
  rw [← q.onto]
  ext y
  rw [mem_sdiff]
  constructor
  · intro hy
    obtain ⟨x,m,rfl⟩ := mem_image.mp hy
    obtain ⟨xs,n⟩ := mem_sdiff.mp m
    exact ⟨mem_image_of_mem _ xs,fun z => n (q.reflect h xs z)⟩
  · rintro ⟨m,z⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun w => z (mem_image_of_mem f w)⟩)

omit [DecidableEq α] in
theorem MapOn.proper {f : α → β} (q : MapOn s d t r f) (h : Proper s a) :
    Proper t (a.image f) := by
  have sub := q.on_sub h.sub
  exact ⟨h.1.image _,sub,fun z =>
    h.2.2 (by rw [q.full h.sub (Finset.Subset.antisymm sub z)])⟩

theorem Same.unroot (g : Good s W u) (h : Good t V v)
    (p : AtRoot s u d) (q : AtRoot t v r) (x : Same s d t r) : Same s u t v := by
  obtain ⟨f,z⟩ := x
  refine ⟨f,z.inj,z.onto,?_⟩
  intro A ha
  rcases A.eq_empty_or_nonempty with e|e
  · rw [e,image_empty,g.zero,h.zero]
  by_cases b : A=s
  · rw [b,z.onto,g.top,h.top]
  have pr := (show Proper s A from ⟨e,Finset.ssubset_iff_subset_ne.mpr ⟨ha,b⟩⟩)
  rw [p.project _ pr,q.project _ (z.proper pr),z.eq _ ha,z.eq _ sdiff_subset,z.diff ha]

theorem root_congr (q : ∀ a ⊆ s,u a=d a) : root s u=root s d := by
  have h : cuts s u=cuts s d := by
    ext A
    rw [mem_cuts,mem_cuts]
    exact and_congr_right fun k => by rw [q A k]
  funext A
  rw [root,root,h]
  refine sum_congr rfl fun B hb => ?_
  rw [q B (mem_cuts.mp hb).1]

theorem F_congr (q : ∀ a ⊆ s,u a=d a) : F s u=F s d := by
  rw [F,F,root_congr q]

theorem facing_left (m : Balanced s u a) (h : b ⊆ a) :
    facing s u a b=u b := by
  by_cases e : b=a
  · simp [facing,e]
  have i := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)
  have r := m.2
  rw [facing,if_pos (Or.inl (by omega))]

theorem Good.facing_right (g : Good s W u) (m : Balanced s u a) (h : b ⊆ s\a) :
    facing s u a b=strip (s\a) u b := by
  have q := (g.bisect m).2
  have r := m.2
  have z : b ≠ a := by
    intro e
    subst b
    obtain ⟨x,hx⟩ := (g.proper m.1).1
    exact (mem_sdiff.mp (h hx)).2 hx
  by_cases k : b=s\a
  · rw [facing,if_neg (not_or.mpr ⟨by rw [k,q];simp,z⟩),strip,if_pos k]
  · have i := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,k⟩)
    rw [facing,if_pos (Or.inl (by omega)),strip,if_neg k]

theorem Good.apart_half (g : Good s W u) (n : 2<s.card) (m : Balanced s u a) :
    Apart a (s\a) (facing s u a) := by
  have x := g.balanced_root n m
  have ha := (g.proper m.1).sub
  have p : 0<facing s u a a := by simpa [facing] using m.1
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro B sub q
  rw [union_sdiff_of_subset ha] at sub
  rcases x.nest B sub q a ha p with z|z|z
  · exact .inl z
  · have r := m.2
    have le := card_le_card z
    unfold facing at q
    split at q
    · rename_i w
      exact .inl (by rw [w.resolve_left (by omega)])
    · omega
  · exact .inr fun _ hb => mem_sdiff.mpr ⟨sub hb,disjoint_left.mp z hb⟩

theorem Good.face_product (g : Good s W u) (n : 2<s.card) (m : Balanced s u a) :
    F s (facing s u a)=stem (u a-1) (child a u) * child (s\a) u := by
  have h := g.apart_half n m
  have k := h.F_mul (g.balanced_root n m).empty
  rw [union_sdiff_of_subset (g.proper m.1).sub,F_congr (s:=a) (fun _ ha => facing_left m ha),
      F_congr (s:=s\a) (fun _ hb => g.facing_right m hb),F_stem _ _ m.1] at k
  exact k

variable [Nonempty β]

theorem oriented_unique (g : Good s W u) (h : Good t V v) (x : AtRoot s u d)
    (y : AtRoot t v r) (z : F s d=F t r) : Same s u t v :=
  Same.unroot g h x y (x.toGrove.unique y.toGrove z)

theorem center_unique (g : Good s W u) (h : Good t V v)
    (n : 2<s.card) (k : 2<t.card) (a : Central s u) (b : Central t v)
    (z : F s (short s u)=F t (short t v)) : Same s u t v :=
  oriented_unique g h (g.centroid n a) (h.centroid k b) z

theorem edge_unique (g : Good s W u) (h : Good t V v)
    (n : 2<s.card) (k : 2<t.card) (p : Balanced s u a) (q : Balanced t v c)
    (e : u a=v c) (l : child a u=child c v) (r : child (s\a) u=child (t\c) v) :
    Same s u t v := by
  apply oriented_unique g h (g.balanced_root n p) (h.balanced_root k q)
  rw [g.face_product n p,h.face_product k q,e,l,r]

theorem edge_sum_product (g : Good s W u) (h : Good t V v)
    (n : 2<s.card) (k : 2<t.card) (p : Balanced s u a) (q : Balanced t v c)
    (e : u a=v c) (sum : child a u+child (s\a) u=child c v+child (t\c) v)
    (prod : (child a u-1)*(child (s\a) u-1)=(child c v-1)*(child (t\c) v-1)) :
    Same s u t v := by
  have h0 : (child a u-child c v)*(child a u-child (t\c) v)=0 := by
    linear_combination (child a u-1) * sum - prod
  rcases mul_eq_zero.mp h0 with l|l
  · have z := sub_eq_zero.mp l
    rw [z] at sum
    exact edge_unique g h n k p q e z (add_left_cancel sum)
  · have z := sub_eq_zero.mp l
    rw [z,add_comm (child c v)] at sum
    refine edge_unique g h n k p (h.bisect q) ?_ z ?_
    · rw [h.complement (h.proper q.1).sub,e]
    · rw [Finset.sdiff_sdiff_eq_self (h.proper q.1).sub]
      exact add_left_cancel sum

end
end Splits

#print axioms Splits.MapOn.diff
#print axioms Splits.MapOn.proper
#print axioms Splits.Same.unroot
#print axioms Splits.root_congr
#print axioms Splits.F_congr
#print axioms Splits.facing_left
#print axioms Splits.Good.facing_right
#print axioms Splits.Good.apart_half
#print axioms Splits.Good.face_product
#print axioms Splits.oriented_unique
#print axioms Splits.center_unique
#print axioms Splits.edge_unique
#print axioms Splits.edge_sum_product

