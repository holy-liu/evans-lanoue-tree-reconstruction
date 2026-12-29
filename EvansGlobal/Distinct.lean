import ColorSelection

/-! The last case has distinct rational labels. Both trees have
the very same set of labels. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

def label (d : Lengths α) (M : ℕ) (f : Label) (A : Finset α) := f (deep d M A)

structure Distinct (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a M : ℕ) (f : Label) : Prop extends Highest s W d t V r m l a M where
  li : Set.InjOn (label d M f) (↑(big s d m))
  ri : Set.InjOn (label r M f) (↑(big t r m))

variable {f : Label}

theorem label_inj (h : ∀ v,(color s d m M f v).card≤1) :
    Set.InjOn (label d M f) (↑(big s d m)) := by
  intro A x B y e
  exact card_le_one.mp (h (label d M f B)) A (mem_filter.mpr ⟨x,e⟩) B (mem_filter.mpr ⟨y,rfl⟩)

theorem Distinct.witness (k : Distinct s W d t V r m l a M f) (h : A ∈ big s d m) :
    ∃ B ∈ big t r m,label d M f A=label r M f B := by
  have z : 0<(color s d m M f (label d M f A)).card :=
    card_pos.mpr ⟨A,mem_filter.mpr ⟨h,rfl⟩⟩
  rw [k.colors] at z
  obtain ⟨B,hb⟩ := card_pos.mp z
  exact ⟨B,(mem_filter.mp hb).1,(mem_filter.mp hb).2.symm⟩

theorem Highest.last [Nonempty α] [Nonempty β] (k : Highest s W d t V r m l a M)
    (hit : ∃ A ∈ big s d m,deep d M A≠0)
    (ih : ∀ n,2≤n → n<s.card → Recover n)
    (ne : F s d≠F t r) : ∃ f,Distinct s W d t V r m l a M f := by
  classical
  obtain ⟨f,inj⟩ := separate_marks
    (((big s d m).image (deep d M))∪((big t r m).image (deep r M)))
  have h : ∀ v,(color s d m M f v).card≤1 := by
    intro v
    by_contra! z
    by_cases u : (color s d m M f v).card<(big s d m).card
    · exact ne (k.part_class z u ih)
    have x := eq_of_subset_of_card_le (color_sub s d m M f v) (not_lt.mp u)
    have y := eq_of_subset_of_card_le (color_sub t r m M f v)
      (by rw [← k.card,← k.colors];exact not_lt.mp u)
    obtain ⟨A,hA,nz⟩ := hit
    have v0 : f (deep d M A)=v := (mem_filter.mp (x.symm ▸ hA : A ∈ color s d m M f v)).2
    have w := mem_union_left ((big t r m).image (deep r M)) (mem_image_of_mem (deep d M) hA)
    apply ne
    apply k.common_mark nz
    · intro B hb
      refine inj (mem_union_left _ (mem_image_of_mem (deep d M) hb)) w ?_
      exact (mem_filter.mp (x.symm ▸ hb : B ∈ color s d m M f v)).2.trans v0.symm
    · intro B hb
      refine inj (mem_union_right _ (mem_image_of_mem (deep r M) hb)) w ?_
      exact (mem_filter.mp (y.symm ▸ hb : B ∈ color t r m M f v)).2.trans v0.symm
  exact ⟨f,k,label_inj h,label_inj (fun v => (k.colors f v).ge.trans (h v))⟩

theorem Homogeneous.last_case [Nonempty α] [Nonempty β]
    (k : Homogeneous s W d t V r m l a)
    (ih : ∀ n,2≤n → n<s.card → Recover n) (ne : F s d≠F t r) :
    ∃ M f,Distinct s W d t V r m l a M f := by
  let A := s.image fun i => root s d {i}
  let B := t.image fun i => root t r {i}
  have sn : s.Nonempty := card_pos.mp (by have := k.p.many;omega)
  have e : (A∪B).Nonempty := sn.image _ |>.mono subset_union_left
  let h := (A∪B).max' e
  have c : Highest s W d t V r m l a h := by
    refine ⟨k,fun i hi => ?_,fun i hi => ?_⟩
    · exact le_max' _ _ (mem_union_left B (mem_image_of_mem (fun i => root s d {i}) hi))
    · exact le_max' _ _ (mem_union_right A (mem_image_of_mem (fun i => root t r {i}) hi))
  refine ⟨h,?_⟩
  rcases mem_union.mp (max'_mem _ e) with u|u
  · obtain ⟨i,hi,l⟩ := mem_image.mp u
    exact c.last (k.x.attained hi l) ih ne
  · obtain ⟨i,hi,l⟩ := mem_image.mp u
    obtain ⟨f,y⟩ := c.turn.last (k.y.attained hi l)
      (by rw [← k.size];exact ih) (Ne.symm ne)
    exact ⟨f,c,y.ri,y.li⟩

end
end Splits

#print axioms Splits.label_inj
#print axioms Splits.Distinct.witness
#print axioms Splits.Highest.last
#print axioms Splits.Homogeneous.last_case

