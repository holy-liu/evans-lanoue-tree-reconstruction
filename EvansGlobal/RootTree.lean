import RootForest

/-! The variable h is an upper bound on the number of branching levels.
Every child has either no children or at least two. Forests are unordered
and have no arity restriction at the chosen root. -/
open Polynomial RootBranch RootForest
namespace RootTree
noncomputable section

def leaf : Child :=
  ⟨X, ⟨⟨by simp,by simp⟩,by simp,by simp⟩⟩

abbrev Fork (α : Type) := {s : Multiset (ℕ × α) // 2 ≤ s.card}
def trees : ℕ → Type
  | 0 => Unit
  | h+1 => Option (Fork (trees h))

def edgeMap {α : Type} (f : α → Child) (p : ℕ × α) : Item := (p.1,f p.2)
def arms {α : Type} (f : α → Child) (s : Multiset (ℕ × α)) : P :=
  RootForest.join (s.map (edgeMap f))

theorem arms_inj {α : Type} {f : α → Child} (hf : Function.Injective f) :
    Function.Injective (arms f) := by
  have g : Function.Injective (edgeMap f) := by
    intro a b eq
    exact Prod.ext (congrArg (fun p : Item => p.1) eq) (hf (congrArg (fun p : Item => p.2) eq))
  exact fun _ _ eq => Multiset.map_injective g (RootForest.injective eq)

theorem fork_size {α : Type} (f : α → Child) (s : Fork α) :
    2 ≤ (arms f s.val).natDegree := by
  exact le_trans (by simpa using s.property : 2 ≤ (s.val.map (edgeMap f)).card)
    (RootForest.size _)

def next {α : Type} (f : α → Child) : Option (Fork α) → Child
  | none => leaf
  | some s => ⟨arms f s.val,RootForest.internal _ (by simpa using s.property)⟩

theorem fork_ne {α : Type} (f : α → Child) (s : Fork α) :
    next f (some s) ≠ next f none := by
  intro e
  have h : arms f s.val = X := congrArg Subtype.val e
  have d := fork_size f s
  rw [h,natDegree_X] at d
  omega

theorem next_inj {α : Type} {f : α → Child} (hf : Function.Injective f) :
    Function.Injective (next f) := by
  intro u v eq
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some t => exact (fork_ne f t eq.symm).elim
  | some s =>
    cases v with
    | none => exact (fork_ne f s eq).elim
    | some t => exact congrArg some (Subtype.ext (arms_inj hf
        (show arms f s.val = arms f t.val from congrArg Subtype.val eq)))

def encode : ∀ h, trees h → Child
  | 0 => fun _ => leaf
  | h+1 => next (encode h)

theorem encode_inj (h : ℕ) : Function.Injective (encode h) := by
  induction h with
  | zero =>
    intro u v _
    exact Subsingleton.elim (α:=Unit) u v
  | succ h ih => exact next_inj ih

def forest (h : ℕ) (s : Multiset (ℕ × trees h)) : P := arms (encode h) s

/-- This is uniqueness of the formal rooted polynomial, for all finite depths,
including unary and empty collections of arms at the root. -/
theorem rooted_unique (h : ℕ) : Function.Injective (forest h) :=
  arms_inj (encode_inj h)

/-- A word-count comparison after recovery of a pair of nonempty polynomials.
The roots in the two halves can have arbitrary valencies. -/
theorem pair_unique (h : ℕ) (s t u v : Multiset (ℕ × trees h))
    (sum : forest h s + forest h t = forest h u + forest h v)
    (prod : (forest h s-1)*(forest h t-1) = (forest h u-1)*(forest h v-1)) :
    s=u ∧ t=v ∨ s=v ∧ t=u := by
  have e : (forest h s-forest h u)*(forest h s-forest h v)=0 := by
    calc
      _ = (forest h u-1)*(forest h v-1) - (forest h s-1)*(forest h t-1) +
         (forest h s-1)*(forest h s+forest h t-(forest h u+forest h v)) := by ring
      _ = 0 := by rw [sum,prod]; ring
  rcases mul_eq_zero.mp e with a|a
  · have eq := rooted_unique h (sub_eq_zero.mp a)
    subst u
    exact Or.inl ⟨rfl,rooted_unique h (add_left_cancel sum)⟩
  · have eq := rooted_unique h (sub_eq_zero.mp a)
    subst v
    rw [add_comm (forest h u)] at sum
    exact Or.inr ⟨rfl,rooted_unique h (add_left_cancel sum)⟩

end
end RootTree

#print axioms RootTree.arms_inj
#print axioms RootTree.fork_size
#print axioms RootTree.fork_ne
#print axioms RootTree.next_inj
#print axioms RootTree.encode_inj
#print axioms RootTree.rooted_unique
#print axioms RootTree.pair_unique

