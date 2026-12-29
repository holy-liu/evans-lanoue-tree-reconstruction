import HighGain
import SmallCases

/-! Both sides of a balanced cut, with the largest size m of any
strictly smaller side. The residual size b is h-m. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


structure Halves (s A B : Finset α) (W u : Lengths α) (h m b : ℕ) : Prop where
  tree : Good s W u
  edge : Balanced s u A
  right : B=s\A
  peak : Peak s u m
  size : A.card=h
  gap : m+b=h

theorem Halves.full (p : Halves s A B W u h m b) : s.card=h+h := by
  have := p.edge.2
  have := p.size
  omega

theorem Halves.sub (p : Halves s A B W u h m b) : A ⊆ s := (p.tree.proper p.edge.1).sub

theorem Halves.flip (p : Halves s A B W u h m b) : Halves s B A W u h m b := by
  refine ⟨p.tree,?_,?_,p.peak,?_,p.gap⟩
  · rw [p.right];exact p.tree.bisect p.edge
  · rw [p.right,Finset.sdiff_sdiff_eq_self p.sub]
  · rw [p.right,p.tree.half_card p.edge,p.size]

theorem Halves.union (p : Halves s A B W u h m b) : A∪B=s := by
  rw [p.right,union_sdiff_of_subset p.sub]

theorem Halves.dis (p : Halves s A B W u h m b) : Disjoint A B := by
  rw [p.right];exact disjoint_sdiff_self_right

theorem Halves.central (p : Halves s A B W u h m b) : u B=u A := by
  rw [p.right,p.tree.complement p.sub]

theorem Halves.less (p : Halves s A B W u h m b) : m<h := by
  have := p.peak.minor
  have := p.full
  omega

theorem Halves.pos (p : Halves s A B W u h m b) : 0<b := by
  have := p.gap
  have := p.less
  omega

theorem Halves.bt (p : Halves s A B W u h m b) : b<h := by
  have := p.gap
  have := p.peak.pos
  omega

theorem Halves.many (p : Halves s A B W u h m b) : 2<s.card := by
  have := p.less
  have := p.peak.pos
  have := p.full
  omega

theorem Halves.join (p : Halves s A B W u h m b) : Join A B W u (u A) := by
  rw [p.right]
  exact p.tree.join p.many p.edge

theorem Halves.layout (p : Halves s A B W u h m b) : Layout A W u :=
  (p.tree.edge_layout p.many p.edge).1

theorem Halves.halfspan (p : Halves s A B W u h m b) : W A=value A u A :=
  p.join.left.full (by simp [strip])

theorem Halves.length (p : Halves s A B W u h m b) : W s=W A+u A+W B := by
  have w := p.join.full A (Finset.Subset.refl _) B (Finset.Subset.refl _)
    (p.tree.proper p.edge.1).1 (p.tree.proper p.flip.edge.1).1
  rw [p.union,← p.halfspan,← p.flip.halfspan] at w
  exact w

theorem Halves.side (p : Halves s A B W u h m b) (k : 0<u C) (lt : C.card<h) :
    C ⊆ A ∨ C ⊆ B := by
  have sa := p.size
  have sz := p.full
  rcases p.tree.compat k p.edge.1 with c|c|c|c
  · exact .inl c
  · have := card_le_card c;omega
  · rw [p.right]
    exact .inr fun _ hx => mem_sdiff.mpr ⟨(p.tree.proper k).sub hx,disjoint_left.mp c hx⟩
  · exact (cannot_cover (by omega) c).elim

theorem Halves.bound (p : Halves s A B W u h m b) : Bound A (strip A u) m := by
  intro T ht
  have q := arm_pos ht
  have n : T≠A := by intro k;simp [strip,k] at q
  have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨arm_sub ht,n⟩)
  rw [strip,if_neg n] at q
  exact p.peak.maximal _ q (by have := p.size;have := p.full;omega)

theorem Halves.tops (p : Halves s A B W u h m b) :
    big A u m=(arms A (strip A u)).filter fun Y => Y.card=m := by
  ext Y
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨l,q,c⟩
    have n : Y≠A := by
      intro e;rw [e,p.size] at c;exact p.less.ne c.symm
    have d : 0<strip A u Y := by rwa [strip,if_neg n]
    obtain ⟨Z,k,yz⟩ := above l d
    have eq := eq_of_subset_of_card_le yz ((p.bound Z k).trans_eq c.symm)
    exact ⟨eq.symm ▸ k,c⟩
  · rintro ⟨r,z⟩
    have q := arm_pos r
    have n : Y≠A := by intro k;simp [strip,k] at q
    rw [strip,if_neg n] at q
    exact ⟨arm_sub r,q,z⟩

theorem Halves.arm (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    C ∈ arms A (strip A u) := by rw [p.tops] at x;exact (mem_filter.mp x).1

theorem Halves.split_big (p : Halves s A B W u h m b) :
    big s u m=big A u m∪big B u m := by
  ext T
  simp only [mem_big,mem_union]
  constructor
  · rintro ⟨_,q,z⟩
    exact (p.side q (z.trans_lt p.less)).imp (fun l => ⟨l,q,z⟩) (fun l => ⟨l,q,z⟩)
  · rintro (⟨l,q,z⟩|⟨l,q,z⟩)
    · exact ⟨l.trans p.sub,q,z⟩
    · exact ⟨l.trans p.flip.sub,q,z⟩

theorem Halves.dis_big (p : Halves s A B W u h m b) : Disjoint (big A u m) (big B u m) := by
  refine disjoint_left.mpr fun T ha hb => ?_
  obtain ⟨a,k,_⟩ := mem_big.mp ha
  obtain ⟨x,hx⟩ := (p.tree.proper k).1
  exact disjoint_left.mp p.dis (a hx) ((mem_big.mp hb).1 hx)

theorem Halves.res_size (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (A\C).card=b := by
  obtain ⟨sa,_,z⟩ := mem_big.mp x
  rw [card_sdiff_of_subset sa,p.size,z,← p.gap,Nat.add_sub_cancel_left]

theorem Halves.res_nonempty (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (A\C).Nonempty := card_pos.mp (p.pos.trans_eq (p.res_size x).symm)

end
end Splits

#print axioms Splits.Halves.full
#print axioms Splits.Halves.sub
#print axioms Splits.Halves.flip
#print axioms Splits.Halves.union
#print axioms Splits.Halves.dis
#print axioms Splits.Halves.central
#print axioms Splits.Halves.less
#print axioms Splits.Halves.pos
#print axioms Splits.Halves.bt
#print axioms Splits.Halves.many
#print axioms Splits.Halves.join
#print axioms Splits.Halves.layout
#print axioms Splits.Halves.halfspan
#print axioms Splits.Halves.length
#print axioms Splits.Halves.side
#print axioms Splits.Halves.bound
#print axioms Splits.Halves.tops
#print axioms Splits.Halves.arm
#print axioms Splits.Halves.split_big
#print axioms Splits.Halves.dis_big
#print axioms Splits.Halves.res_size
#print axioms Splits.Halves.res_nonempty

