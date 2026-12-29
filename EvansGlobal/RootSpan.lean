import Grove

/-! Direct computation of a rooted length as a sum over downward sides.
Subsets of the top branches give genuine disjoint products. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


def root (s : Finset α) (u : Lengths α) (A : Finset α) : ℕ :=
  ∑ B ∈ cuts s u, if Disjoint A B then 0 else u B

def Apart (s t : Finset α) (u : Lengths α) : Prop :=
  Disjoint s t ∧ ∀ A ⊆ s∪t, 0<u A → A ⊆ s ∨ A ⊆ t

theorem root_empty (s : Finset α) (u : Lengths α) : root s u ∅=0 := by
  simp [root]

theorem root_all (s : Finset α) (u : Lengths α) (e : u ∅=0) :
    root s u s=∑ B ∈ cuts s u,u B := by
  refine sum_congr rfl fun A hA => ?_
  have d : ¬Disjoint s A := by
    obtain ⟨a,p⟩ := mem_cuts.mp hA
    intro x
    have z : A = ∅ := eq_empty_of_forall_notMem fun _ hx => disjoint_left.mp x (a hx) hx
    rw [z,e] at p
    omega
  exact if_neg d

theorem Grove.apart (g : Grove s u) {L R : Finset (Finset α)}
    (h : L∪R ⊆ arms s u) (d : Disjoint L R) : Apart (gather L) (gather R) u := by
  have l : L ⊆ arms s u := subset_union_left.trans h
  have r : R ⊆ arms s u := subset_union_right.trans h
  constructor
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,xa⟩ := in_gather.mp hx
    obtain ⟨b,hb,xb⟩ := in_gather.mp hy
    exact disjoint_left.mp (g.disj (l ha) (r hb)
      (fun e => disjoint_left.mp d ha (e ▸ hb))) xa xb
  · intro A sub p
    have e : gather (L∪R) = gather L ∪ gather R := union_biUnion
    rw [← e] at sub
    obtain ⟨b,hb,ab⟩ := above sub p
    rw [g.subforest h] at hb
    exact (mem_union.mp hb).imp (fun m => ab.trans (part m)) (fun m => ab.trans (part m))

theorem Grove.peel {B : Finset (Finset α)} (g : Grove s u)
    (h : insert a B ⊆ arms s u) (n : a ∉ B) : Apart a (gather B) u := by
  have z := g.apart (L:={a}) (R:=B) (by simpa using h) (by simpa using n)
  simpa [gather] using z

theorem Apart.none (q : Apart s t u) {A : Finset α}
    (sub : A ⊆ s∪t) (l : ¬A ⊆ s) (r : ¬A ⊆ t) : u A=0 := by
  by_contra z
  exact (q.2 A sub (Nat.pos_of_ne_zero z)).elim l r

theorem Apart.partition (q : Apart s t u) :
    cuts (s∪t) u=cuts s u ∪ cuts t u := by
  ext A
  simp only [mem_cuts,mem_union]
  exact ⟨fun h => (q.2 A h.1 h.2).imp (fun z => ⟨z,h.2⟩) (fun z => ⟨z,h.2⟩),
    fun h => h.elim (fun z => ⟨z.1.trans subset_union_left,z.2⟩)
      (fun z => ⟨z.1.trans subset_union_right,z.2⟩)⟩

theorem Apart.add (q : Apart s t u) (e : u ∅=0) (as' : a ⊆ s) (bt : b ⊆ t) :
    root (s∪t) u (a∪b)=root s u a+root t u b := by
  have d : Disjoint (cuts s u) (cuts t u) := by
    refine disjoint_left.mpr fun A hA hB => ?_
    obtain ⟨x,p⟩ := mem_cuts.mp hA
    have y := (mem_cuts.mp hB).1
    have z : A=∅ := eq_empty_of_forall_notMem fun _ h => disjoint_left.mp q.1 (x h) (y h)
    rw [z,e] at p
    omega
  rw [root,q.partition,sum_union d,root,root]
  congr 1
  · refine sum_congr rfl fun A hA => ?_
    have k := q.1.symm.mono bt (mem_cuts.mp hA).1
    simp [disjoint_union_left,k]
  · refine sum_congr rfl fun A hA => ?_
    have k := q.1.mono as' (mem_cuts.mp hA).1
    simp [disjoint_union_left,k]

theorem cut_stem (p : 0<u s) : cuts s u=insert s (cuts s (strip s u)) := by
  ext A
  by_cases h : A=s
  · simp [mem_cuts,h,p]
  · simp [mem_cuts,h,strip]

theorem root_stem (p : 0<u s) (sub : a ⊆ s) (an : a.Nonempty) :
    root s u a=u s+root s (strip s u) a := by
  have n : s ∉ cuts s (strip s u) := by simp [mem_cuts,strip]
  obtain ⟨x,hx⟩ := an
  have d : ¬Disjoint a s := fun z => disjoint_left.mp z hx (sub hx)
  rw [root,cut_stem p,sum_insert n,if_neg d,root]
  refine congrArg (u s+·) (sum_congr rfl fun A hA => ?_)
  have ne : A≠s := by rintro rfl; contradiction
  simp [strip,ne]

theorem Grove.exhaust (g : Grove s u) (ha : a ∈ arms s u) (p : 0<u b)
    (bs : b ⊆ s) (touch : ¬Disjoint a b) : b ⊆ a := by
  obtain ⟨c,hc,bc⟩ := above bs p
  by_cases e : a=c
  · rwa [e]
  · exact (touch ((g.disj ha hc e).mono_right bc)).elim

theorem Grove.gather_eq (g : Grove s u) {B : Finset (Finset α)} (p : B ⊆ arms s u)
    (x : 0<u a) (sa : a ⊆ s) :
    a ⊆ gather B ↔ ¬Disjoint a (gather B) := by
  constructor
  · intro sub z
    obtain ⟨v,hv⟩ := g.nonempty x
    exact disjoint_left.mp z hv (sub hv)
  · intro z
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp z
    obtain ⟨b,hb,y⟩ := in_gather.mp h
    exact (g.exhaust (p hb) x sa (not_disjoint_iff.mpr ⟨v,y,hv⟩)).trans (part hb)

theorem root_mono (s : Finset α) (u : Lengths α) (sub : a ⊆ b) :
    root s u a ≤ root s u b := by
  refine sum_le_sum fun A hA => ?_
  by_cases d : Disjoint b A
  · simp [d,d.mono_left sub]
  simp only [if_neg d]
  split <;> omega

end
end Splits

#print axioms Splits.root_empty
#print axioms Splits.root_all
#print axioms Splits.Grove.apart
#print axioms Splits.Grove.peel
#print axioms Splits.Apart.none
#print axioms Splits.Apart.partition
#print axioms Splits.Apart.add
#print axioms Splits.cut_stem
#print axioms Splits.root_stem
#print axioms Splits.Grove.exhaust
#print axioms Splits.Grove.gather_eq
#print axioms Splits.root_mono

