import DepthBound

/-! Marked initial sets. A second variable counts leaves initially
chosen at maximum depth, one per arm. The two original variables record
the full span and the number of subsequent leaves. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

def extensions (s : Finset α) (W : Lengths α) (A : Finset α) :=
  gen (s\A) (fun B => W (A∪B))

def anchors (s : Finset α) (W : Lengths α) (M j : ℕ) :=
  ∑ A ∈ s.powersetCard j,if W A=j*M then extensions s W A else 0

def rootedAnchors (s : Finset α) (d : Lengths α) (M j : ℕ) :=
  anchors s (root s d) M j

def deep (d : Lengths α) (M : ℕ) (s : Finset α) := rootedAnchors s d M 1

def seeds (s : Finset α) (d : Lengths α) (M : ℕ) : P[X] :=
  ∑ A ∈ s.powerset,if root s d A=A.card*M then
    Polynomial.C (extensions s (root s d) A)*X^A.card else 0

theorem extensions_empty (s : Finset α) (W : Lengths α) :
    extensions s W ∅=gen s W := by simp [extensions]

theorem Apart.extensions_mul (h : Apart A B d) (e : d ∅=0) (x : C ⊆ A) (y : D ⊆ B) :
    extensions (A∪B) (root (A∪B) d) (C∪D)=
      extensions A (root A d) C*extensions B (root B d) D := by
  have eq : (A∪B)\(C∪D)=(A\C)∪(B\D) := by
    ext i
    have z : i ∈ A → i ∈ B → False := fun p q => disjoint_left.mp h.1 p q
    have w := @x i
    have q := @y i
    simp only [mem_sdiff,mem_union]
    tauto
  rw [extensions,extensions,extensions,eq]
  refine gen_product (h.1.mono sdiff_subset sdiff_subset) ?_
  intro S hs T ht
  rw [union_union_union_comm,h.add e (union_subset x (hs.trans sdiff_subset))
    (union_subset y (ht.trans sdiff_subset))]

theorem Apart.seeds_mul (h : Apart A B d) (e : d ∅=0)
    (x : Ceiling A d M) (y : Ceiling B d M) :
    seeds (A∪B) d M=seeds A d M*seeds B d M := by
  rw [seeds,seeds,seeds,sum_pairs h.1,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have sA := mem_powerset.mp hS
  have tB := mem_powerset.mp hT
  have a := x.bound sA
  have b := y.bound tB
  rw [h.add e sA tB,card_union_of_disjoint (h.1.mono sA tB),add_mul,
    h.extensions_mul e sA tB,map_mul,pow_add]
  split_ifs <;> first | omega | ring

theorem seeds_coeff (s : Finset α) (d : Lengths α) (M j : ℕ) :
    (seeds s d M).coeff j=rootedAnchors s d M j := by
  rw [seeds,finsetSum_coeff,rootedAnchors,anchors,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases e : A.card=j
  · subst j
    rw [if_pos rfl]
    split_ifs <;> simp
  · rw [if_neg e]
    split_ifs <;> simp [Ne.symm e]

theorem rooted_zero (s : Finset α) (d : Lengths α) (M : ℕ) :
    rootedAnchors s d M 0=F s d := by
  simp [rootedAnchors,anchors,F,root_empty,extensions_empty]

theorem rooted_many (p : Ceiling s d M) (h : 0<d s) (k : 2≤j) :
    rootedAnchors s d M j=0 := by
  apply sum_eq_zero
  intro A hA
  obtain ⟨x,y⟩ := mem_powersetCard.mp hA
  rw [← y]
  exact if_neg (p.below_top (mem_cuts.mpr ⟨Finset.Subset.refl _,h⟩) x (by omega)).ne

theorem seed_arm (p : Ceiling s d M) (h : 0<d s) :
    seeds s d M=Polynomial.C (deep d M s)*X+Polynomial.C (F s d) := by
  ext j
  rw [seeds_coeff,coeff_add,coeff_C_mul_X,coeff_C]
  by_cases x : j=0
  · subst j;simp [rooted_zero]
  by_cases y : j=1
  · subst j;simp [deep]
  simp [x,y,rooted_many p h (by omega : 2≤j)]

theorem Ceiling.matches (p : Ceiling s d M) (q : Layout s W d) (k : 2≤j) :
    anchors s W M j=rootedAnchors s d M j := by
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
  rw [← sz]
  by_cases z : root s d A=A.card*M
  · have e {T : Finset α} (r : A ⊆ T) (t : T ⊆ s) := p.through q sub (by omega) z r t
    rw [e (Finset.Subset.refl _) sub,if_pos z,if_pos z,extensions,extensions,gen,gen]
    refine sum_congr rfl fun B hb => ?_
    rw [e subset_union_left (union_subset sub ((mem_powerset.mp hb).trans sdiff_subset))]
  · exact (if_neg ((q.gap sub).trans_lt (lt_of_le_of_ne (p.bound sub) z)).ne).trans (if_neg z).symm

end
end Splits

#print axioms Splits.extensions_empty
#print axioms Splits.Apart.extensions_mul
#print axioms Splits.Apart.seeds_mul
#print axioms Splits.seeds_coeff
#print axioms Splits.rooted_zero
#print axioms Splits.rooted_many
#print axioms Splits.seed_arm
#print axioms Splits.Ceiling.matches

