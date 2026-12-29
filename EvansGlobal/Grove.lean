import Splits
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-! A rooted forest represented by its positive downward edge lengths.
All statements are local to the specified leaf set, so complete subforests
can use the same weight function. A stem on the whole set is allowed. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


structure Grove (s : Finset α) (u : Lengths α) : Prop where
  empty : u ∅=0
  tips : ∀ x ∈ s, 0<u {x}
  nest : ∀ a ⊆ s, 0<u a → ∀ b ⊆ s, 0<u b → a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def strip (s : Finset α) (u : Lengths α) : Lengths α := fun A => if A=s then 0 else u A

def arms (s : Finset α) (u : Lengths α) : Finset (Finset α) :=
  (cuts s u).filter fun A => ∀ B ∈ cuts s u, A ⊆ B → A=B

omit [DecidableEq α] in
theorem mem_cuts : a ∈ cuts s u ↔ a ⊆ s ∧ 0<u a := by
  simp [cuts]

theorem mem_arms : a ∈ arms s u ↔ a ⊆ s ∧ 0<u a ∧ ∀ b ⊆ s, 0<u b → a ⊆ b → a=b := by
  simp only [arms,mem_filter,mem_cuts]
  constructor
  · rintro ⟨⟨x,y⟩,m⟩
    exact ⟨x,y,fun b bs u => m _ ⟨bs,u⟩⟩
  · rintro ⟨x,y,m⟩
    exact ⟨⟨x,y⟩,fun b h => m _ h.1 h.2⟩

omit [DecidableEq α] in
theorem Grove.down (g : Grove s u) (st : t ⊆ s) : Grove t u :=
  ⟨g.empty,fun x h => g.tips x (st h),
    fun A h a B k => g.nest A (h.trans st) a B (k.trans st)⟩

theorem Grove.branching (g : Grove s u) (n : 2 ≤ s.card) : Grove s (strip s u) := by
  have h (A : Finset α) (pos : 0<strip s u A) : 0<u A := by
    unfold strip at pos
    split at pos
    · omega
    · exact pos
  refine ⟨by simp [strip,g.empty],?_,fun A a x B b y => g.nest A a (h _ x) B b (h _ y)⟩
  intro x hx
  have ne : {x}≠s := by intro e;rw [← e,card_singleton] at n;omega
  rw [strip,if_neg ne]
  exact g.tips x hx

omit [DecidableEq α] in
theorem Grove.nonempty (g : Grove s u) (p : 0<u a) : a.Nonempty := by
  by_contra ha
  rw [not_nonempty_iff_eq_empty.mp ha,g.empty] at p
  omega

theorem above (sub : a ⊆ s) (p : 0<u a) : ∃ b ∈ arms s u, a ⊆ b := by
  let J := (cuts s u).filter (fun b => a ⊆ b)
  obtain ⟨b,hb,m⟩ := J.exists_max_image Finset.card
    ⟨a,mem_filter.mpr ⟨mem_cuts.mpr ⟨sub,p⟩,Finset.Subset.refl _⟩⟩
  obtain ⟨h,ab⟩ := mem_filter.mp hb
  refine ⟨b,mem_filter.mpr ⟨h,?_⟩,ab⟩
  intro c hc bc
  exact eq_of_subset_of_card_le bc (m c (mem_filter.mpr ⟨hc,ab.trans bc⟩))

theorem arm_sub (h : a ∈ arms s u) : a ⊆ s := (mem_arms.mp h).1
theorem arm_pos (h : a ∈ arms s u) : 0<u a := (mem_arms.mp h).2.1

theorem Grove.disj (g : Grove s u) (ha : a ∈ arms s u) (hb : b ∈ arms s u) (ne : a≠b) :
    Disjoint a b := by
  obtain ⟨x,y,c⟩ := mem_arms.mp ha
  obtain ⟨p,q,d⟩ := mem_arms.mp hb
  rcases g.nest a x y b p q with i|i|i
  · exact (ne (c b p q i)).elim
  · exact (ne (d a x y i).symm).elim
  · exact i

theorem Grove.cover (g : Grove s u) {x : α} (m : x ∈ s) :
    ∃ b ∈ arms s u, x ∈ b := by
  obtain ⟨b,hb,sub⟩ := above (singleton_subset_iff.mpr m) (g.tips x m)
  exact ⟨b,hb,sub (mem_singleton_self _)⟩

def gather (B : Finset (Finset α)) := B.biUnion id

theorem in_gather {B : Finset (Finset α)} {x : α} : x ∈ gather B ↔ ∃ b ∈ B, x ∈ b :=
  mem_biUnion

theorem Grove.union_arms (g : Grove s u) : gather (arms s u)=s := by
  ext x
  rw [in_gather]
  exact ⟨fun q => by obtain ⟨b,hb,hx⟩ := q; exact arm_sub hb hx,fun hx => g.cover hx⟩

theorem gather_sub {B : Finset (Finset α)} (h : B ⊆ arms s u) : gather B ⊆ s := by
  intro x hx
  obtain ⟨b,hb,m⟩ := in_gather.mp hx
  exact arm_sub (h hb) m

theorem part {B : Finset (Finset α)} (h : a ∈ B) : a ⊆ gather B :=
  fun _ hx => in_gather.mpr ⟨a,h,hx⟩

theorem Grove.arm_subset (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u)
    (ha : a ∈ arms s u) : a ⊆ gather B ↔ a ∈ B := by
  refine ⟨fun f => ?_,part⟩
  obtain ⟨x,hx⟩ := g.nonempty (arm_pos ha)
  obtain ⟨b,hb,m⟩ := in_gather.mp (f hx)
  by_cases e : a=b
  · rwa [e]
  · exact (disjoint_left.mp (g.disj ha (sub hb) e) hx m).elim

theorem Grove.subforest (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u) :
    arms (gather B) u = B := by
  have gt := gather_sub sub
  ext a
  constructor
  · intro ha
    have ax := arm_sub ha
    have ap := arm_pos ha
    obtain ⟨b,hb,ab⟩ := above (ax.trans gt) ap
    obtain ⟨x,hx⟩ := g.nonempty ap
    obtain ⟨d,hd,xd⟩ := in_gather.mp (ax hx)
    have e : b=d := by
      by_contra z
      exact disjoint_left.mp (g.disj hb (sub hd) z) (ab hx) xd
    subst b
    rw [(mem_arms.mp ha).2.2 d (part hd) (arm_pos hb) ab]
    exact hd
  · intro ha
    exact mem_arms.mpr ⟨part ha,arm_pos (sub ha),
      fun b x => (mem_arms.mp (sub ha)).2.2 b (x.trans gt)⟩

theorem Grove.size {B : Finset (Finset α)} (g : Grove s u) (sub : B ⊆ arms s u) :
    (gather B).card=∑ a ∈ B,a.card := by
  exact card_biUnion (fun _ ha _ hb ne => g.disj (sub ha) (sub hb) ne)

theorem Grove.branch_count (g : Grove s u) (n : s.Nonempty) (off : u s=0) :
    2 ≤ (arms s u).card := by
  obtain ⟨x,hx⟩ := n
  obtain ⟨a,ha,xa⟩ := g.cover hx
  have ne : ¬s ⊆ a := by
    intro h
    have p := arm_pos ha
    rw [Finset.Subset.antisymm (arm_sub ha) h,off] at p
    omega
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp ne
  obtain ⟨b,hb,yb⟩ := g.cover hy
  exact Finset.one_lt_card.mpr ⟨a,ha,b,hb,fun e => ny (e ▸ yb)⟩

end
end Splits

#print axioms Splits.mem_cuts
#print axioms Splits.mem_arms
#print axioms Splits.Grove.down
#print axioms Splits.Grove.branching
#print axioms Splits.Grove.nonempty
#print axioms Splits.above
#print axioms Splits.arm_sub
#print axioms Splits.arm_pos
#print axioms Splits.Grove.disj
#print axioms Splits.Grove.cover
#print axioms Splits.in_gather
#print axioms Splits.Grove.union_arms
#print axioms Splits.gather_sub
#print axioms Splits.part
#print axioms Splits.Grove.arm_subset
#print axioms Splits.Grove.subforest
#print axioms Splits.Grove.size
#print axioms Splits.Grove.branch_count

