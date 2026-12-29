import Comparison
import RootSpan

/-! Leaf maps on disjoint rooted forests. Subsets meeting both factors
have zero downward weight, and a whole-set stem can be restored afterwards. -/
open Finset
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a : Finset α} {p q : Finset β} {u : Lengths α} {v : Lengths β}
    {f : α → β}

omit [DecidableEq α] in
theorem MapOn.into (e : MapOn s u p v f) {x : α} (h : x ∈ s) : f x ∈ p :=
  e.onto ▸ mem_image_of_mem f h

omit [DecidableEq α] in
theorem MapOn.on_sub (e : MapOn s u p v f) (h : a ⊆ s) : a.image f ⊆ p := by
  rw [← e.onto];exact image_subset_image h

omit [DecidableEq α] in
theorem MapOn.size (e : MapOn s u p v f) : s.card=p.card := by
  rw [← e.onto,card_image_of_injOn e.inj]

omit [DecidableEq α] in
theorem MapOn.reflect (e : MapOn s u p v f) (h : a ⊆ s) {x : α} (hx : x ∈ s)
    (ha : f x ∈ a.image f) : x ∈ a := by
  obtain ⟨y,hy,eq⟩ := mem_image.mp ha
  exact e.inj (h hy) hx eq ▸ hy

omit [DecidableEq α] in
theorem MapOn.full (e : MapOn s u p v f) (h : a ⊆ s) (ha : a.image f=p) : a=s := by
  exact Finset.Subset.antisymm h fun x hx => e.reflect h hx (by rw [ha];exact e.into hx)

theorem Same.add_stem (e : Same s (strip s u) p (strip p v)) (l : u s=v p) :
    Same s u p v := by
  obtain ⟨f,z⟩ := e
  refine ⟨f,z.inj,z.onto,?_⟩
  intro A hA
  by_cases a : A=s
  · rw [a,z.onto,l]
  · have b : A.image f≠p := fun h => a (z.full hA h)
    simpa only [strip,if_neg a,if_neg b] using z.eq _ hA

theorem Same.glue (h : Apart s t u) (k : Apart p q v) (a : Same s u p v) (b : Same t u q v) :
    Same (s∪t) u (p∪q) v := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,y⟩ := b
  let F (i : α) := if i∈s then f i else g i
  have fs {i} (hi : i∈s) : F i=f i := if_pos hi
  have ft {i} (hi : i∈t) : F i=g i := if_neg (fun z => disjoint_left.mp h.1 z hi)
  have cross {i j} (hi : i∈s) (hj : j∈t) (eq : F i=F j) : False := by
    rw [fs hi,ft hj] at eq
    exact disjoint_left.mp k.1 (x.into hi) (eq.symm ▸ y.into hj)
  have left (A : Finset α) (hA : A ⊆ s) : A.image F=A.image f :=
    image_congr fun _ m => fs (hA m)
  have right (A : Finset α) (hA : A ⊆ t) : A.image F=A.image g :=
    image_congr fun _ m => ft (hA m)
  refine ⟨F,?_,?_,?_⟩
  · intro i hi j hj eq
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with n|n
    · rw [fs m,fs n] at eq
      exact x.inj m n eq
    · exact (cross m n eq).elim
    · exact (cross n m eq.symm).elim
    · rw [ft m,ft n] at eq
      exact y.inj m n eq
  · rw [image_union,left s (Finset.Subset.refl _),right t (Finset.Subset.refl _),x.onto,y.onto]
  · intro A hA
    by_cases l : A ⊆ s
    · rw [left A l];exact x.eq A l
    by_cases r : A ⊆ t
    · rw [right A r];exact y.eq A r
    rw [h.none hA l r]
    symm
    apply k.none
    · intro j m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      rcases mem_union.mp (hA hi) with d|d
      · rw [fs d];exact mem_union_left _ (x.into d)
      · rw [ft d];exact mem_union_right _ (y.into d)
    · obtain ⟨i,hi,inS⟩ := Finset.not_subset.mp l
      have it := (mem_union.mp (hA hi)).resolve_left inS
      intro z
      have w := z (mem_image_of_mem F hi)
      rw [ft it] at w
      exact disjoint_left.mp k.1 w (y.into it)
    · obtain ⟨i,hi,it⟩ := Finset.not_subset.mp r
      have inS := (mem_union.mp (hA hi)).resolve_right it
      intro z
      have w := z (mem_image_of_mem F hi)
      rw [fs inS] at w
      exact disjoint_left.mp k.1 (x.into inS) w

omit [DecidableEq α] in
theorem Same.zero [Nonempty β] (x : u ∅=0) (y : v ∅=0) :
    Same ∅ u ∅ v := by
  refine ⟨fun _ => Classical.arbitrary β,by simp,by simp,?_⟩
  intro A hA
  rw [subset_empty.mp hA,image_empty,x,y]

omit [DecidableEq α] in
theorem Same.one (x : u ∅=0) (y : v ∅=0) (h : s.card=1) (k : p.card=1)
    (e : u s=v p) : Same s u p v := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  obtain ⟨j,rfl⟩ := card_eq_one.mp k
  refine ⟨fun _ => j,by simp,by simp,?_⟩
  intro A hA
  rcases A.eq_empty_or_nonempty with z|⟨l,m⟩
  · rw [z,image_empty,x,y]
  · have d := mem_singleton.mp (hA m)
    subst l
    rw [Finset.Subset.antisymm hA (singleton_subset_iff.mpr m),image_singleton,e]

end
end Splits

#print axioms Splits.MapOn.into
#print axioms Splits.MapOn.on_sub
#print axioms Splits.MapOn.size
#print axioms Splits.MapOn.reflect
#print axioms Splits.MapOn.full
#print axioms Splits.Same.add_stem
#print axioms Splits.Same.glue
#print axioms Splits.Same.zero
#print axioms Splits.Same.one

