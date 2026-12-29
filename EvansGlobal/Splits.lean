import Mathlib.Algebra.Order.BigOperators.Group.Finset
import DepthCut

/-! Split systems on finite sets of leaves. The carrier need not be the
whole type. Integer weights on coincident orientations add upon restriction.
The span function itself is unchanged on all the retained subsets. -/
open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
abbrev Lengths (α : Type) := Finset α → ℕ
def val (u : Lengths α) (a : Finset α) := (u a:ℝ)
def Proper (s A : Finset α) := A.Nonempty ∧ A ⊂ s

instance dec (s A : Finset α) : Decidable (Proper s A) := by
  unfold Proper
  infer_instance

def cuts (s : Finset α) (u : Lengths α) := s.powerset.filter (fun A => 0 < u A)

structure System (s : Finset α) (W : Lengths α) (I : Finset ι)
    (C : ι → Finset α) (w : ι → ℕ) : Prop where
  shape : ∀ i ∈ I, Proper s (C i)
  pos : ∀ i ∈ I, 0<w i
  rev : ∃ r : ι → ι, ∀ i ∈ I, r i ∈ I ∧ r (r i)=i ∧ C (r i)=s \ C i ∧ w (r i)=w i
  lam : Compatible s I C
  tips : 2 ≤ s.card → ∀ x ∈ s, ∃ i ∈ I, C i={x}
  small : ∀ a ⊆ s, a.card ≤ 1 → W a=0
  fit : Fits s (val W) (val W s) I C (fun i => (w i:ℝ))

structure Good (s : Finset α) (W u : Lengths α) : Prop extends
    System s W (cuts s u) id u where
  supp : ∀ A, 0<u A → A ⊆ s

def sumAt (I : Finset ι) (C : ι → Finset α) (w : ι → ℕ)
    (t A : Finset α) : ℕ :=
  if Proper t A then ∑ i ∈ I, if C i ∩ t = A then w i else 0 else 0

def restrict (s : Finset α) (u : Lengths α) (t : Finset α) : Lengths α :=
  sumAt (cuts s u) id u t

variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}

omit [DecidableEq α] in
theorem Proper.sub (p : Proper s a) : a ⊆ s := p.2.1
omit [DecidableEq α] in
theorem Proper.lt (p : Proper s a) : a.card < s.card := Finset.card_lt_card p.2
theorem Proper.opp (p : Proper s a) : Proper s (s \ a) := by
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp p.2.2
  obtain ⟨y,hy⟩ := p.1
  exact ⟨⟨x,mem_sdiff.mpr ⟨hx,nx⟩⟩,sdiff_subset,
    fun z => (mem_sdiff.mp (z (p.sub hy))).2 hy⟩

theorem Good.active (g : Good s W u) (A : Finset α) : A ∈ cuts s u ↔ 0<u A :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr (g.supp A h),h⟩⟩

theorem Good.proper (g : Good s W u) (h : 0<u a) : Proper s a :=
  g.shape a ((g.active _).mpr h)

theorem Good.complement (g : Good s W u) (sub : a ⊆ s) : u (s \ a)=u a := by
  obtain ⟨r,hr⟩ := g.rev
  have eq (b) (h : 0<u b) : u (s \ b)=u b := by
    obtain ⟨_,_,q,v⟩ := hr b ((g.active b).mpr h)
    change r b=s \ b at q
    rwa [← q]
  by_cases h : 0<u a
  · exact eq a h
  by_cases k : 0<u (s\a)
  · have z := eq _ k
    rw [Finset.sdiff_sdiff_eq_self sub] at z
    exact z.symm
  omega

theorem Good.compat (g : Good s W u) (x : 0<u a) (y : 0<u b) :
    a ⊆ b ∨ b ⊆ a ∨ Disjoint a b ∨ s ⊆ a ∪ b :=
  g.lam a ((g.active _).mpr x) b ((g.active _).mpr y)

theorem Good.pendant (g : Good s W u) (n : 2 ≤ s.card) {x : α} (hx : x ∈ s) :
    0<u {x} := by
  obtain ⟨b,hb,(e : b={x})⟩ := g.tips n x hx
  rw [← e];exact g.pos b hb

theorem System.active (d : System s W I C w) (t A : Finset α) :
    0<sumAt I C w t A ↔ Proper t A ∧ ∃ i ∈ I, C i ∩ t=A := by
  unfold sumAt
  by_cases p : Proper t A
  · rw [if_pos p,and_iff_right p]
    constructor
    · intro hp
      by_contra no
      have z : (∑ i ∈ I, if C i ∩ t = A then w i else 0)=0 :=
        sum_eq_zero fun i hi => if_neg fun h => no ⟨i,hi,h⟩
      omega
    · rintro ⟨i,hi,e⟩
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by rw [if_pos e];exact d.pos _ hi⟩
  · simp [p]

theorem System.symm (d : System s W I C w) (st : t ⊆ s) (p : Proper t a) :
    sumAt I C w t (t \ a) = sumAt I C w t a := by
  classical
  obtain ⟨r,hr⟩ := d.rev
  rw [sumAt,if_pos p.opp,sumAt,if_pos p]
  refine sum_bij (fun i _ => r i) (fun i hi => (hr i hi).1) ?_ ?_ ?_
  · intro i hi j hj e
    exact ((hr i hi).2.1.symm.trans (congrArg r e)).trans (hr j hj).2.1
  · exact fun i hi => ⟨_,(hr i hi).1,(hr i hi).2.1⟩
  · intro i hi
    obtain ⟨_,_,x,y⟩ := hr i hi
    have k : C (r i) ∩ t = t \ (C i ∩ t) := by
      rw [x]
      ext v
      simp only [mem_inter,mem_sdiff]
      have e : v ∈ t → v ∈ s := fun q => st q
      tauto
    have z : C i ∩ t = t \ a ↔ C (r i) ∩ t = a := by
      rw [k]
      constructor
      · intro h;rw [h,Finset.sdiff_sdiff_eq_self p.sub]
      · intro h;rw [← h,Finset.sdiff_sdiff_eq_self inter_subset_right]
    simp only [z,y]

theorem System.laminar (d : System s W I C w) (st : t ⊆ s) :
    Compatible t (cuts t (sumAt I C w t)) id := by
  intro A hA B hB
  obtain ⟨_,i,hi,rfl⟩ := (d.active t A).mp (mem_filter.mp hA).2
  obtain ⟨_,j,hj,rfl⟩ := (d.active t B).mp (mem_filter.mp hB).2
  rcases d.lam i hi j hj with u|u|u|u
  · exact .inl (inter_subset_inter u (Finset.Subset.refl _))
  · exact .inr (.inl (inter_subset_inter u (Finset.Subset.refl _)))
  · exact .inr (.inr (.inl (u.mono inter_subset_left inter_subset_left)))
  · refine .inr (.inr (.inr ?_))
    intro x hx
    exact mem_union.mpr ((mem_union.mp (u (st hx))).imp
      (fun m => mem_inter.mpr ⟨m,hx⟩) (fun m => mem_inter.mpr ⟨m,hx⟩))


end
end Splits

#print axioms Splits.Proper.opp
#print axioms Splits.Good.active
#print axioms Splits.Good.proper
#print axioms Splits.Good.complement
#print axioms Splits.Good.compat
#print axioms Splits.Good.pendant
#print axioms Splits.System.active
#print axioms Splits.System.symm
#print axioms Splits.System.laminar

