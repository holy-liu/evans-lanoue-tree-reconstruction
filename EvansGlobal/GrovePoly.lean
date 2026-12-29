import RootSpan
import SubsetPoly

/-! Polynomial factorization on the actual downward subsets of a hierarchy.
The symbol F includes all stems. Removing the full-set stem gives the
child polynomial and the linear test for Eisenstein. -/

open Finset Polynomial RootBranch
namespace Splits
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}


def F (s : Finset α) (u : Lengths α) := gen s (root s u)
def child (s : Finset α) (u : Lengths α) := F s (strip s u)

theorem F_normal (s : Finset α) (u : Lengths α) : Normal (F s u) :=
  gen_normal _ _ (root_empty _ _)

theorem F_nz (s : Finset α) (u : Lengths α) : F s u≠0 := nz (F_normal s u)

@[simp] theorem F_degree (s : Finset α) (u : Lengths α) : (F s u).natDegree=s.card :=
  gen_exact _ _

theorem F_spec (s : Finset α) (u : Lengths α) : (F s u).map constantCoeff=X^s.card :=
  gen_spec _ _

@[simp] theorem F_empty (u : Lengths α) : F ∅ u=1 := by
  simp [F,gen,term,root_empty]

theorem Apart.F_mul (q : Apart s t u) (e : u ∅=0) :
    F (s∪t) u=F s u*F t u :=
  gen_product q.1 fun _ x _ y => q.add e x y

theorem F_stem (s : Finset α) (u : Lengths α) (p : 0<u s) :
    F s u = stem (u s-1) (child s u) := by
  rw [F,gen_stem s _ (root s (strip s u)) (u s) (root_empty _ _) (root_empty _ _)
    (fun _ => root_stem p),stem,edge,Nat.sub_add_cancel p]
  rfl

theorem Grove.product (g : Grove s u) {B : Finset (Finset α)} (sub : B ⊆ arms s u) :
    F (gather B) u=∏ a ∈ B,F a u := by
  induction B using Finset.induction_on with
  | empty => simp [gather]
  | @insert a B n ih =>
    have e : gather (insert a B) = a ∪ gather B := biUnion_insert
    rw [e,(g.peel sub n).F_mul g.empty,prod_insert n,ih (Finset.Subset.trans
      (subset_insert a B) sub)]

theorem Grove.expand (g : Grove s u) : F s u=∏ a ∈ arms s u,F a u := by
  have q := g.product (Finset.Subset.refl _)
  rwa [g.union_arms] at q

theorem Grove.child_tip (g : Grove s u) (one : s.card=1) : child s u=X := by
  have e : cuts s (strip s u)=∅ := by
    apply eq_empty_of_forall_notMem
    intro A h
    obtain ⟨sub,p⟩ := mem_cuts.mp h
    by_cases f : A=s
    · simp [strip,f] at p
    have ne : A=∅ := by
      have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,f⟩)
      exact card_eq_zero.mp (by omega)
    simp [strip,ne,g.empty] at p
  have q (a : Finset α) : root s (strip s u) a=0 := by simp [root,e]
  have r := Finset.prod_add (fun _ : α => (X:P)-1) (fun _ => (1:P)) s
  simp only [sub_add_cancel,prod_const,one,pow_one] at r
  unfold child F gen
  rw [r]
  simp [term,q]

theorem Grove.child_zero (g : Grove s u) (two : 2 ≤ s.card) :
    ((child s u).coeff 0).coeff 1=0 := by
  have b := g.branching two
  have sn := card_pos.mp (by omega : 0<s.card)
  have h := b.branch_count sn (by simp [strip])
  obtain ⟨a,ha,l,hl,al⟩ := Finset.one_lt_card.mp h
  let B := (arms s (strip s u)).erase a
  have ne : (gather B).Nonempty := by
    have hB : l ∈ B := mem_erase.mpr ⟨Ne.symm al,hl⟩
    exact (b.nonempty (arm_pos hl)).mono (part hB)
  have f : child s u=F a (strip s u)*F (gather B) (strip s u) := by
    rw [child,b.expand,← mul_prod_erase _ _ ha,b.product (show B ⊆ _ from erase_subset _ _)]
  have la := card_pos.mpr (b.nonempty (arm_pos ha))
  have lb := card_pos.mpr ne
  rw [f,mul_coeff_zero,first_mul,
    zero_const (F_normal a _) (by rwa [F_degree]),
    zero_const (F_normal (gather B) _) (by rwa [F_degree])]
  simp

theorem Grove.inside (g : Grove s u) (p : 0<u s) : Inside (child s u) := by
  have h := card_pos.mpr (g.nonempty p)
  refine ⟨F_normal _ _,by rw [child,F_degree];exact h,?_⟩
  by_cases one : s.card=1
  · rw [g.child_tip one]
    simp
  · exact g.child_zero (by omega)

theorem Grove.prime (g : Grove s u) (p : 0<u s) : Prime (F s u) := by
  rw [F_stem _ _ p]
  exact stem_prime (g.inside p) _

theorem Grove.unstem {t : Finset β} {v : Lengths β}
    (g : Grove s u) (h : Grove t v) (p : 0<u s) (q : 0<v t)
    (z : F s u ∣ F t v) : u s=v t ∧ child s u=child t v ∧ F s u=F t v := by
  let a : RootForest.Item := (u s-1,⟨child s u,g.inside p⟩)
  let b : RootForest.Item := (v t-1,⟨child t v,h.inside q⟩)
  have x : F s u=RootForest.code a := F_stem _ _ p
  have y : F t v=RootForest.code b := F_stem _ _ q
  rw [x,y] at z ⊢
  have k : a=b := RootForest.item_dvd z
  have l : u s-1=v t-1 := congrArg Prod.fst k
  exact ⟨by omega,congrArg (fun i : RootForest.Item => i.2.val) k,
    congrArg RootForest.code k⟩

end
end Splits

#print axioms Splits.F_normal
#print axioms Splits.F_nz
#print axioms Splits.F_degree
#print axioms Splits.F_spec
#print axioms Splits.F_empty
#print axioms Splits.Apart.F_mul
#print axioms Splits.F_stem
#print axioms Splits.Grove.product
#print axioms Splits.Grove.expand
#print axioms Splits.Grove.child_tip
#print axioms Splits.Grove.child_zero
#print axioms Splits.Grove.inside
#print axioms Splits.Grove.prime
#print axioms Splits.Grove.unstem

