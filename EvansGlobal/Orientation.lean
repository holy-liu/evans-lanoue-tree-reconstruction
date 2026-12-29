import Grove
import Restriction

/-! A root orientation of the compatible split weights. A split may be
split between opposite directions if the chosen point lies on an edge.
A stem containing the whole set is ignored by the unrooted projection. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


variable {d : Lengths α}

structure AtRoot (s : Finset α) (u d : Lengths α) : Prop extends Grove s d where
  project : ∀ A, Proper s A → u A=d A+d (s\A)

def Balanced (s : Finset α) (u : Lengths α) (A : Finset α) : Prop :=
  0<u A ∧ A.card*2=s.card

def Central (s : Finset α) (u : Lengths α) := ∀ A, ¬Balanced s u A

def short (s : Finset α) (u : Lengths α) : Lengths α :=
  fun A => if A.card*2 < s.card then u A else 0

def facing (s : Finset α) (u : Lengths α) (b : Finset α) : Lengths α :=
  fun A => if A.card*2 < s.card ∨ A=b then u A else 0

theorem Good.zero (g : Good s W u) : u ∅=0 := by
  by_contra h
  exact not_nonempty_empty (g.proper (Nat.pos_of_ne_zero h)).1

theorem Good.top (g : Good s W u) : u s=0 := by
  by_contra h
  exact (g.proper (Nat.pos_of_ne_zero h)).lt.false

theorem Good.opp_pos (g : Good s W u) (p : 0<u a) : 0<u (s\a) :=
  (g.complement (g.proper p).sub).symm ▸ p

theorem Good.bisect (g : Good s W u) (p : Balanced s u a) :
    Balanced s u (s\a) := by
  refine ⟨g.opp_pos p.1,?_⟩
  rw [card_sdiff_of_subset (g.proper p.1).sub]
  have := p.2
  omega

theorem cannot_cover {a b : Finset α}
    (l : a.card+b.card < s.card) : ¬s ⊆ a∪b := by
  intro c
  have k := (card_le_card c).trans (card_union_le _ _)
  omega

theorem Good.unique_half (g : Good s W u) (p : Balanced s u a) (q : Balanced s u b) :
    b=a ∨ b=s\a := by
  have ax := (g.proper p.1).sub
  have bx := (g.proper q.1).sub
  have c := p.2
  have d := q.2
  have eq : b.card=(s\a).card := by rw [card_sdiff_of_subset ax];omega
  rcases g.compat p.1 q.1 with h|h|h|h
  · exact Or.inl (eq_of_subset_of_card_le h (by omega)).symm
  · exact Or.inl (eq_of_subset_of_card_le h (by omega))
  · exact Or.inr (eq_of_subset_of_card_le
      (fun _ hx => mem_sdiff.mpr ⟨bx hx,fun k => disjoint_left.mp h k hx⟩) eq.ge)
  · refine Or.inr (eq_of_subset_of_card_le ?_ eq.le).symm
    intro x hx
    obtain ⟨xs,na⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (h xs)).resolve_left na

theorem Good.trimmed (g : Good s W u) (n : 2<s.card) : Grove s (short s u) := by
  have k (A) (p : 0<short s u A) : A.card*2 < s.card ∧ 0<u A := by
    unfold short at p
    split at p
    · exact ⟨by assumption,p⟩
    · omega
  refine ⟨by simp [short,g.zero],?_,?_⟩
  · intro x hx
    simpa [short,n] using g.pendant n.le hx
  · intro A _ p B _ q
    obtain ⟨x,y⟩ := k A p
    obtain ⟨z,w⟩ := k B q
    rcases g.compat y w with i|i|i|i
    · exact .inl i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    · exact (cannot_cover (by omega) i).elim

theorem Good.centroid (g : Good s W u) (n : 2<s.card) (c : Central s u) :
    AtRoot s u (short s u) := by
  refine ⟨g.trimmed n,?_⟩
  intro A p
  have q := g.complement p.sub
  have h := card_sdiff_of_subset p.sub
  by_cases z : A.card*2=s.card
  · have e : u A=0 := by
      by_contra ne
      exact c A ⟨Nat.pos_of_ne_zero ne,z⟩
    simp [short,q,e]
  · unfold short
    split <;> split <;> omega

theorem Good.balanced_root (g : Good s W u) (n : 2<s.card) (m : Balanced s u b) :
    AtRoot s u (facing s u b) := by
  have k (A) (p : 0<facing s u b A) : (A.card*2 < s.card ∨ A=b) ∧ 0<u A := by
    unfold facing at p
    split at p
    · exact ⟨by assumption,p⟩
    · omega
  have eq := m.2
  refine ⟨⟨by simp [facing,g.zero],?_,?_⟩,?_⟩
  · intro x hx
    simpa [facing,n] using g.pendant n.le hx
  · intro A _ p B _ q
    obtain ⟨x,y⟩ := k A p
    obtain ⟨z,w⟩ := k B q
    rcases g.compat y w with i|i|i|i
    · exact .inl i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    · by_cases e : A=B
      · exact .inl (by rw [e])
      · exact (cannot_cover (by rcases x with x|rfl <;> rcases z with z|rfl <;> first | contradiction | omega) i).elim
  · intro A p
    have q := g.complement p.sub
    have h := card_sdiff_of_subset p.sub
    by_cases z : A.card*2=s.card
    · by_cases j : u A=0
      · simp [facing,q,j]
      have nn : A ≠ s\A := by
        obtain ⟨x,hx⟩ := p.1
        intro e
        exact (mem_sdiff.mp (show x ∈ s\A by rw [← e];exact hx)).2 hx
      rcases g.unique_half (a:=A) ⟨Nat.pos_of_ne_zero j,z⟩ m with r|r
      · simp [facing,r,Ne.symm nn,show ¬(s\A).card*2<s.card by omega]
      · simp [facing,r,nn,z,q]
    · have z₁ : A≠b := by rintro rfl;omega
      have z₂ : s\A≠b := by rintro rfl;omega
      simp only [facing,z₁,z₂,or_false]
      split <;> split <;> omega

theorem AtRoot.subweight (p : AtRoot s u d) (pr : Proper s a) : d a ≤ u a := by
  rw [p.project _ pr];omega

end
end Splits

#print axioms Splits.Good.zero
#print axioms Splits.Good.top
#print axioms Splits.Good.opp_pos
#print axioms Splits.Good.bisect
#print axioms Splits.cannot_cover
#print axioms Splits.Good.unique_half
#print axioms Splits.Good.trimmed
#print axioms Splits.Good.centroid
#print axioms Splits.Good.balanced_root
#print axioms Splits.AtRoot.subweight

