import Halves

/-! Transport of subset quantities, including both rooted and ordinary
spans. This also transfers ordinary polynomials by rooted uniqueness. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {f : α → β}

omit [DecidableEq α] in
theorem MapOn.injSub (a : MapOn s u t v f) (sub : A ⊆ s) : Set.InjOn f (↑A) :=
  fun _ hx _ hy k => a.inj (sub hx) (sub hy) k

omit [DecidableEq α] in
theorem MapOn.size_sub (a : MapOn s u t v f) (sub : A ⊆ s) : (A.image f).card=A.card :=
  card_image_of_injOn (a.injSub sub)

omit [DecidableEq α] in
theorem MapOn.sub_iff (a : MapOn s u t v f) (ha : A ⊆ s) (hb : B ⊆ s) :
    A.image f ⊆ B.image f ↔ A ⊆ B :=
  ⟨fun h _ k => a.reflect hb (ha k) (h (mem_image_of_mem f k)),image_subset_image⟩

omit [DecidableEq α] in
theorem MapOn.dis_iff (a : MapOn s u t v f) (ha : A ⊆ s) (hb : B ⊆ s) :
    Disjoint (A.image f) (B.image f) ↔ Disjoint A B := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro k x hx hy
    exact k (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  · intro k y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact k hx (a.reflect hb (ha hx) hz)

omit [DecidableEq α] in
theorem MapOn.sum_subsets (a : MapOn s u t v f) {R : Type} [AddCommMonoid R]
    (F : Finset α → R) (G : Finset β → R) (z : ∀ A ⊆ s,F A=G (A.image f)) :
    ∑ A ∈ s.powerset,F A=∑ B ∈ t.powerset,G B := by
  refine sum_bij (fun A _ => A.image f) ?_ ?_ ?_ (fun _ h => z _ (mem_powerset.mp h))
  · exact fun _ h => mem_powerset.mpr (a.on_sub (mem_powerset.mp h))
  · intro A ha B hb eq
    have x := mem_powerset.mp ha
    have y := mem_powerset.mp hb
    exact Finset.Subset.antisymm ((a.sub_iff x y).mp eq.le) ((a.sub_iff y x).mp eq.ge)
  · intro B hb
    refine ⟨s.filter (fun i => f i∈B),mem_powerset.mpr (filter_subset _ _),?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hx).2
    · intro hi
      have m := mem_powerset.mp hb hi
      rw [← a.onto] at m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hi⟩)

theorem MapOn.root_eq (a : MapOn s u t v f) (ha : A ⊆ s) :
    root s u A=root t v (A.image f) := by
  rw [root_sum,root_sum]
  refine a.sum_subsets _ _ fun B hb => ?_
  simp only [a.dis_iff ha hb,a.eq B hb]

theorem MapOn.span_eq (a : MapOn s u t v f) (ha : A ⊆ s) :
    plain s u A=plain t v (A.image f) := by
  refine a.sum_subsets _ _ fun B hb => ?_
  simp only [a.dis_iff ha hb,a.sub_iff ha hb,a.eq B hb]

omit [DecidableEq α] in
theorem MapOn.polynomial (a : MapOn s u t v f) (z : ∀ A ⊆ s,W A=V (A.image f)) :
    gen s W=gen t V := by
  refine a.sum_subsets _ _ fun A ha => ?_
  rw [a.size_sub ha,z A ha]

theorem MapOn.F_eq (a : MapOn s u t v f) : F s u=F t v :=
  a.polynomial fun _ ha => a.root_eq ha

theorem MapOn.child_eq (a : MapOn s u t v f) : child s u=child t v := by
  apply MapOn.F_eq (f:=f)
  refine ⟨a.inj,a.onto,fun A ha => ?_⟩
  have k : A.image f=t ↔ A=s := ⟨a.full ha,fun z => by rw [z,a.onto]⟩
  simp only [strip,k,a.eq A ha]

theorem Layout.from_root [Nonempty β] (l : Layout s W u) (r : Layout t V v) (h : F s u=F t v) :
    gen s W=gen t V := by
  obtain ⟨f,a⟩ := l.toGrove.unique r.toGrove h
  refine a.polynomial fun A ha => ?_
  rw [l.eq _ ha,r.eq _ (a.on_sub ha),a.span_eq ha]


end
end Splits

#print axioms Splits.MapOn.injSub
#print axioms Splits.MapOn.size_sub
#print axioms Splits.MapOn.sub_iff
#print axioms Splits.MapOn.dis_iff
#print axioms Splits.MapOn.sum_subsets
#print axioms Splits.MapOn.root_eq
#print axioms Splits.MapOn.span_eq
#print axioms Splits.MapOn.polynomial
#print axioms Splits.MapOn.F_eq
#print axioms Splits.MapOn.child_eq
#print axioms Splits.Layout.from_root

