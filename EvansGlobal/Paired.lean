import Sequential

/-! Matched halves have equal ordinary laws and matched depth profiles.
The reconstruction goal is then one equality of rooted polynomials. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


theorem nonunit (n : A.Nonempty) (u : Lengths α) : F A u-1≠0 := by
  intro e
  have h := congrArg Polynomial.natDegree (sub_eq_zero.mp e)
  rw [F_degree,Polynomial.natDegree_one] at h
  exact n.ne_empty (card_eq_zero.mp h)

theorem Halves.same_n (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b) :
    s.card=t.card := p.full.trans q.full.symm

theorem Halves.end_length (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) : u A=v A' :=
  p.tree.edge_length q.tree (p.same_n q) same p.edge q.edge

theorem Halves.product (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) :
    (child A u-1)*(child B u-1)=(child A' v-1)*(child B' v-1) := by
  rw [p.right,q.right]
  exact p.tree.edge_product q.tree (p.same_n q) same p.many p.edge q.edge

theorem Halves.by_sum [Nonempty β] (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) (r : child A u+child B u=child A' v+child B' v) :
    Same s u t v := by
  rw [p.right,q.right] at r
  exact p.tree.edge_finish q.tree (p.same_n q) same p.many p.edge q.edge r

theorem Halves.by_one [Nonempty β] (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (same : nu s W=nu t V) (one : child A u=child A' v) : Same s u t v := by
  have y := p.product q same
  rw [← one] at y
  have z : child A u-1≠0 := nonunit (p.tree.proper p.edge.1).1 _
  have l : child B u=child B' v := sub_left_inj.mp (mul_left_cancel₀ z y)
  exact p.by_sum q same (by rw [one,l])

theorem Halves.small_map [Nonempty α] [Nonempty β]
    (p : Halves s A B W u h m b) (q : Halves t A' B' V v h m b)
    (ih : Recover h) (left : nu A W=nu A' V) :
    Same A (restrict s u A) A' (restrict t v A') :=
  ih (p.tree.on_subset p.sub) (q.tree.on_subset q.sub) p.size q.size
    ((same_nu (p.size.trans q.size.symm)).mpr left)

structure Paired (s A B : Finset α) (W u : Lengths α)
    (t A' B' : Finset β) (V v : Lengths β) (h m b : ℕ) : Prop where
  p : Halves s A B W u h m b
  q : Halves t A' B' V v h m b
  same : nu s W=nu t V
  dx : Splits.D A u=Splits.D A' v
  dy : Splits.D B u=Splits.D B' v
  ne : Splits.D A u≠Splits.D B u
  left : nu A W=nu A' V
  right : nu B W=nu B' V

theorem Paired.flip (k : Paired s A B W u t A' B' V v h m b) :
    Paired s B A W u t B' A' V v h m b :=
  ⟨k.p.flip,k.q.flip,k.same,k.dy,k.dx,k.ne.symm,k.right,k.left⟩

theorem Paired.reverse (k : Paired s A B W u t A' B' V v h m b) :
    Paired t A' B' V v s A B W u h m b :=
  ⟨k.q,k.p,k.same.symm,k.dx.symm,k.dy.symm,by rw [← k.dx,← k.dy];exact k.ne,k.left.symm,k.right.symm⟩

theorem Paired.read (k : Paired s A B W u t A' B' V v h m b) (ne : nu A W≠nu B W)
    {f : LossTest} (z : OpenTest f) :
    signal A u m (u A) f=signal A' v m (u A) f := by
  have c := k.p.seq_one k.q k.same k.left k.right ne z
  rwa [← k.p.end_length k.q k.same] at c


end
end Splits

#print axioms Splits.nonunit
#print axioms Splits.Halves.same_n
#print axioms Splits.Halves.end_length
#print axioms Splits.Halves.product
#print axioms Splits.Halves.by_sum
#print axioms Splits.Halves.by_one
#print axioms Splits.Halves.small_map
#print axioms Splits.Paired.flip
#print axioms Splits.Paired.reverse
#print axioms Splits.Paired.read

