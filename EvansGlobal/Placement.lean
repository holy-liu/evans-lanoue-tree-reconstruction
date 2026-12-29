import Relabel
import ReadPacket

/-! An attachment from which every component contains at most half
the leaves. Away from an internal bisection the orientation is fixed. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {r : Lengths α} {w : Lengths β} {f : α → β}

structure Placed (A : Finset α) (W u r : Lengths α) (m : ℕ) : Prop where
  good : Good A W r
  form : Layout A W (strip A u)
  fit : Bound A (strip A u) m
  le : 2*m ≤ A.card
  zero : u ∅=0

theorem Halves.placed (p : Halves s A B W u h m b) (low : m≤b) :
    Placed A W u (restrict s u A) m :=
  ⟨p.tree.on_subset p.sub,p.join.left,p.bound,
    by have := p.gap;have := p.size;omega,p.tree.zero⟩

theorem Placed.smaller (p : Placed A W u r m) (sub : C ⊆ A) (pos : 0<u C) (n : C≠A) :
    C.card≤m := by
  obtain ⟨T,g,k⟩ := above sub (show 0<strip A u C by rwa [strip,if_neg n])
  exact (card_le_card k).trans (p.fit T g)

theorem Placed.edge_sum (p : Placed A W u r m) (k : Proper A C) :
    r C=u C+u (A\C) := by
  rw [(p.form.project p.good).project _ k,unstrip k (Finset.Subset.refl _),
    unstrip k.opp (Finset.Subset.refl _)]

theorem Placed.agree (p : Placed A W u r m) (sub : C ⊆ A) (small : C.card*2<A.card) :
    u C=r C := by
  rcases C.eq_empty_or_nonempty with e|n
  · rw [e,p.zero,p.good.zero]
  have q : Proper A C := ⟨n,sub,fun z => by have := card_le_card z;omega⟩
  rw [p.edge_sum q]
  have z : u (A\C)=0 := by
    by_contra h
    have i := p.smaller (C:=A\C) sdiff_subset (Nat.pos_of_ne_zero h)
      (Finset.ssubset_iff_subset_ne.mp q.opp.2).2
    rw [card_sdiff_of_subset sub] at i
    have := p.le
    omega
  rw [z,add_zero]

theorem Placed.fixed (p : Placed A W u r m) (c : Central A r) :
    child A u=F A (short A r) := by
  apply F_congr
  intro T hT
  by_cases a : T=A
  · simp [a,strip,short,p.good.top]
  rw [strip,if_neg a,short]
  split
  · exact p.agree hT ‹_›
  · rename_i j
    by_contra z
    have e := p.smaller hT (Nat.pos_of_ne_zero z) a
    have l := p.le
    have q : Proper A T := ⟨p.form.nonempty (by rw [strip,if_neg a];exact Nat.pos_of_ne_zero z),
      Finset.ssubset_iff_subset_ne.mpr ⟨hT,a⟩⟩
    exact c T ⟨by rw [p.edge_sum q];omega,by omega⟩

theorem MapOn.balanced (a : MapOn A r A' w f) (g : Good A W r) (h : Balanced A r C) :
    Balanced A' w (C.image f) := by
  have x := (g.proper h.1).sub
  exact ⟨h.1.trans_eq (a.eq _ x),by rw [a.size_sub x,h.2,a.size]⟩

theorem Placed.common_center (p : Placed A W u r m) (q : Placed A' V v w m)
    (c : Central A r) (law : nu A W=nu A' V) (a : MapOn A r A' w f) :
    child A u=child A' v := by
  rw [p.fixed c,q.fixed (p.good.central_transfer q.good a.size law c)]
  apply MapOn.F_eq (f:=f)
  refine ⟨a.inj,a.onto,fun T k => ?_⟩
  simp only [short,a.size_sub k,a.size,a.eq T k]

theorem Placed.internal_size (p : Placed A W u r m) (x : Balanced A r C) :
    C.card=m := by
  have k := p.good.proper x.1
  have e := p.edge_sum k
  have a := x.1
  have i := x.2
  have l := p.le
  by_cases z : 0<u C
  · have := p.smaller k.sub z (Finset.ssubset_iff_subset_ne.mp k.2).2
    omega
  have y := p.smaller (C:=A\C) sdiff_subset (by omega) (Finset.ssubset_iff_subset_ne.mp k.opp.2).2
  rw [p.good.half_card x] at y
  omega

theorem Placed.internal_child (p : Placed A W u r m) (x : Balanced A r C) :
    child C u=child C r := by
  apply F_congr
  intro T hT
  by_cases a : T=C
  · simp [strip,a]
  have i := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,a⟩)
  rw [strip,strip,if_neg a,if_neg a]
  exact p.agree (hT.trans (p.good.proper x.1).sub) (by have := x.2;omega)

theorem Placed.apart (p : Placed A W u r m) (x : Balanced A r C) :
    Apart C (A\C) (strip A u) := by
  have k := p.good.proper x.1
  have e := p.edge_sum k
  have a := x.1
  have t := p.internal_size x
  have t' := p.internal_size (p.good.bisect x)
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro T sub w
  rw [union_sdiff_of_subset k.sub] at sub
  obtain ⟨R,j,d⟩ := above sub w
  have l := (card_le_card d).trans (p.fit _ j)
  by_cases c : 0<u C
  · have z : 0<strip A u C := by rwa [unstrip k (Finset.Subset.refl _)]
    rcases p.form.nest _ sub w _ k.sub z with h|h|h
    · exact .inl h
    · exact .inl (eq_of_subset_of_card_le h (by omega)).ge
    · exact .inr fun _ hT => mem_sdiff.mpr ⟨sub hT,disjoint_left.mp h hT⟩
  have z : 0<strip A u (A\C) := by rw [unstrip k.opp (Finset.Subset.refl _)];omega
  rcases p.form.nest _ sub w _ k.opp.sub z with h|h|h
  · exact .inr h
  · exact .inr (eq_of_subset_of_card_le h (by omega)).ge
  · refine .inl (fun _ hT => ?_)
    by_contra n
    exact disjoint_left.mp h hT (mem_sdiff.mpr ⟨sub hT,n⟩)

theorem Placed.mul (p : Placed A W u r m) (x : Balanced A r C) :
    child A u=F C u*F (A\C) u := by
  have k := p.good.proper x.1
  have e := (p.apart x).F_mul p.form.empty
  rw [union_sdiff_of_subset k.sub,F_congr (s:=C) (fun _ sub => unstrip k sub),
      F_congr (s:=A\C) (fun _ sub => unstrip k.opp sub)] at e
  exact e


end
end Splits

#print axioms Splits.Halves.placed
#print axioms Splits.Placed.smaller
#print axioms Splits.Placed.edge_sum
#print axioms Splits.Placed.agree
#print axioms Splits.Placed.fixed
#print axioms Splits.MapOn.balanced
#print axioms Splits.Placed.common_center
#print axioms Splits.Placed.internal_size
#print axioms Splits.Placed.internal_child
#print axioms Splits.Placed.apart
#print axioms Splits.Placed.mul

