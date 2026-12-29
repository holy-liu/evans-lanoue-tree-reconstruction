import HalfProfiles
import Translate

/-! A balanced edge as a pair of rooted half layouts. The test for
large gains is constructed by a scalar triangular recurrence. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Translate
variable {e M : ℕ}
def value (a : Finset α) (u : Lengths α) := root a (strip a u)
def depths (a : Finset α) (u : Lengths α) := fun i => value a u {i}

structure Join (a b : Finset α) (W u : Lengths α) (e : ℕ) : Prop where
  apart : Disjoint a b
  left : Layout a W (strip a u)
  right : Layout b W (strip b u)
  full : ∀ x ⊆ a, ∀ y ⊆ b, x.Nonempty → y.Nonempty →
    W (x∪y)=value a u x+e+value b u y

theorem Join.flip (j : Join a b W u e) : Join b a W u e := by
  refine ⟨j.apart.symm,j.right,j.left,?_⟩
  intro y hy x hx ny nx
  rw [union_comm,j.full _ hx _ hy nx ny]
  omega

theorem Good.join (g : Good s W u) (n : 2<s.card) (m : Balanced s u a) :
    Join a (s\a) W u (u a) := by
  have sn := m.2
  obtain ⟨p,q⟩ := g.edge_layout n m
  refine ⟨disjoint_sdiff_self_right,p.trim (by omega),q,?_⟩
  intro x hx y hy nx ny
  have eq := (g.layout (g.balanced_root n m)).cross
    (union_sdiff_of_subset (g.proper m.1).sub).symm (g.apart_half n m) hx hy nx ny
  rw [root_congr (s:=a) (fun _ k => facing_left m k),
    root_congr (s:=s\a) (fun _ k => g.facing_right m k),root_stem m.1 hx nx] at eq
  rw [eq,value,value,add_comm (u a)]

theorem rooted_insert (s : Finset α) (d : Lengths α) (A : Finset α) (i : α) :
    root s d (insert i A) ≤ root s d A+root s d {i} := by
  unfold root
  rw [← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  by_cases hi : i∈B <;> by_cases ha : Disjoint A B <;>
    simp [Finset.disjoint_insert_left,hi,ha]

theorem Join.increase (j : Join a b W u e) {x y : Finset α}
    (hx : x ⊆ a) (hy : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty)
    {i : α} (hi : i ∈ a) : W (insert i (x∪y)) ≤ W (x∪y) + depths a u i := by
  have u0 := rooted_insert a (strip a u) x i
  rw [← insert_union,j.full _ (insert_subset hi hx) _ hy (insert_nonempty _ _) ny,
    j.full _ hx _ hy nx ny]
  unfold depths value
  omega

theorem Join.enter (j : Join a b W u e) {x : Finset α}
    (hx : x ⊆ a) (nx : x.Nonempty) {i : α} (hi : i ∈ b) :
    W (insert i x)=value a u x+e+depths b u i := by
  rw [← union_singleton,j.full _ hx _ (singleton_subset_iff.mpr hi) nx (singleton_nonempty _)]
  rfl

theorem depths_bound {c : Finset β} (same : D a u=D c v)
    (x : Highest a (depths a u) M) : ∀ i ∈ c, depths c v i ≤ M := by
  intro i hi
  by_contra l
  let f (j : ℕ) : ℝ := if M<j then 1 else 0
  have z := D_law same f
  have q : depthCount a u f=0 := by
    refine sum_eq_zero fun t ht => ?_
    exact if_neg (not_lt_of_ge (x.1 t ht))
  have k : 0<depthCount c v f := by
    refine sum_pos' ?_ ⟨i,hi,?_⟩
    · intro t _
      unfold f;split <;> simp
    · exact (show (0:ℝ)<f (depths c v i) by unfold f;rw [if_pos (lt_of_not_ge l)];exact zero_lt_one)
  rw [← z,q] at k
  exact k.false

abbrev Query := ℕ → ℕ → ℝ
abbrev Triple := ℕ → ℕ → ℕ → ℝ
def High (M : ℕ) (h : Triple) :=
  (∀ w z, h 0 w z=0) ∧ ∀ k w z, z≤w+M → h k w z=0

def Reads (a : Finset α) (u : Lengths α) (e : ℕ) (h : Triple) (f : Query) :=
  ∀ k, 0<k → ∀ w q, w≤q → (∑ i ∈ a,h k w (q+e+depths a u i))=f k q

theorem Reads.other {c : Finset β} {f : Query} {h : Triple}
    (r : Reads a u e h f) (same : D a u=D c v) : Reads c v e h f := by
  intro k hk w q l
  exact (D_law same (fun d => h k w (q+e+d))).symm.trans (r k hk w q l)

theorem inverse_test (x : Highest a (depths a u) M) (he : 0<e) (f : Query) :
    ∃ h, High M h ∧ Reads a u e h f := by
  let h : Triple := fun k w z =>
    if 0<k ∧ w+e≤z then
      inverse a (depths a u) M (fun r => f k (w+r)) (z-(w+e)) else 0
  refine ⟨h,⟨fun w z => by simp [h],?_⟩,?_⟩
  · intro k w z hz
    unfold h;split
    · exact low _ _ _ _ (by omega)
    · rfl
  · intro k hk w q l
    have eq := recover x (fun r => f k (w+r)) (q-w)
    rw [Nat.add_sub_of_le l] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun i hi => ?_
    rw [show h k w (q+e+depths a u i) =
      inverse a (depths a u) M (fun r => f k (w+r)) ((q+e+depths a u i)-(w+e)) from
        if_pos ⟨hk,by omega⟩]
    rw [show q+e+depths a u i-(w+e)=q-w+depths a u i by omega]

end
end Splits

#print axioms Splits.Join.flip
#print axioms Splits.Good.join
#print axioms Splits.rooted_insert
#print axioms Splits.Join.increase
#print axioms Splits.Join.enter
#print axioms Splits.depths_bound
#print axioms Splits.Reads.other
#print axioms Splits.inverse_test

