import Restriction

/-! The split reconstruction statement, with a fixed number of leaves. -/
open Finset FirstCut
namespace Splits
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]

structure MapOn (s : Finset α) (u : Lengths α) (t : Finset β) (v : Lengths β)
    (f : α → β) : Prop where
  inj : Set.InjOn f (↑s)
  onto : s.image f = t
  eq : ∀ A ⊆ s, u A=v (A.image f)

def Same (s : Finset α) (u : Lengths α) (t : Finset β) (v : Lengths β) :=
  ∃ f, MapOn s u t v f

def law (s : Finset α) (W : Lengths α) := raw s (val W)

def Recover (n : ℕ) :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {s : Finset X} {t : Finset Y} {W u : Lengths X} {V v : Lengths Y},
    Good s W u → Good t V v → s.card=n → t.card=n →
    law s W=law t V → Same s u t v

omit [DecidableEq α] in
theorem Same.equiv [Fintype α] [Fintype β] {u : Lengths α} {v : Lengths β}
    (p : Same univ u univ v) :
    ∃ σ : α ≃ β, ∀ A, u A=v (A.map σ.toEmbedding) := by
  obtain ⟨f,h⟩ := p
  have b : Function.Bijective f := by
    refine ⟨fun x y eq => h.inj (mem_univ x) (mem_univ y) eq,?_⟩
    intro y
    obtain ⟨x,_,e⟩ := mem_image.mp (show y ∈ univ.image f by rw [h.onto];simp)
    exact ⟨x,e⟩
  let σ := Equiv.ofBijective f b
  refine ⟨σ,fun A => ?_⟩
  rw [h.eq A (subset_univ _),map_eq_image]
  rfl

end
end Splits


#print axioms Splits.Same.equiv

