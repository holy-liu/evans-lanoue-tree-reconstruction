import Orientation
import RootSpan

/-! A formula for the span of any subset in a rooted orientation. The
ordinary length keeps exactly the downward edges meeting the sample
on both sides. For nonempty samples the gap is a subset sum. -/

open Finset FirstCut GainChain
namespace Splits
noncomputable section
variable {α ι : Type} [DecidableEq α]
variable {s t a b : Finset α} {W u : Lengths α} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℕ}


variable {d : Lengths α}

def plain (s : Finset α) (d : Lengths α) (a : Finset α) : ℕ :=
  ∑ B ∈ s.powerset, if Disjoint a B ∨ a ⊆ B then 0 else d B

def gap (s : Finset α) (d : Lengths α) (a : Finset α) : ℕ :=
  ∑ B ∈ s.powerset, if Disjoint a B then d B else 0

def total (s : Finset α) (d : Lengths α) := ∑ B ∈ s.powerset,d B

def push (s : Finset α) (d : Lengths α) : Lengths α :=
  fun A => strip s d A + strip s d (s\A)

structure Layout (s : Finset α) (W d : Lengths α) : Prop extends Grove s d where
  eq : ∀ A ⊆ s, W A=plain s d A

theorem gap_eq (s a : Finset α) (d : Lengths α) :
    gap s d a=total (s\a) d := by
  have h : s.powerset.filter (Disjoint a)=(s\a).powerset := by
    ext B
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨x,y⟩ i h
      exact mem_sdiff.mpr ⟨x h,fun z => disjoint_left.mp y z h⟩
    · intro p
      exact ⟨p.trans sdiff_subset,disjoint_left.mpr fun _ h m => (mem_sdiff.mp (p m)).2 h⟩
  rw [gap,← sum_filter,h,total]

theorem Good.missing (g : Good s W u) (sub : a ⊆ s) (an : a.Nonempty) :
    W a+gap s u a=W s := by
  have eq : (∑ B ∈ cuts s u,if Disjoint a B then u B else 0) = gap s u a := by
    refine sum_subset (filter_subset _ _) ?_
    intro b hb n
    have z : u b=0 := by
      by_contra t;exact n (mem_filter.mpr ⟨hb,Nat.pos_of_ne_zero t⟩)
    simp [z]
  have h := g.fit a sub an
  simp only [id_eq,val] at h
  rw [← eq]
  have e := (sub_eq_iff_eq_add.mp h).symm
  rw [add_comm] at e
  exact_mod_cast e

theorem Good.deletion (g : Good s W u) (bs : b ⊂ s) : W (s\b)+total b u=W s := by
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp bs.2
  have w := g.missing (a:=s\b) sdiff_subset ⟨x,mem_sdiff.mpr ⟨hx,nx⟩⟩
  rwa [gap_eq,Finset.sdiff_sdiff_eq_self bs.1] at w

theorem same_total {f j : Lengths α} (a : Finset α)
    (eq : ∀ b ⊆ a, total b f=total b j) : f a=j a := by
  generalize k : a.card = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have e := eq a (Finset.Subset.refl _)
    have m : a ∈ a.powerset := mem_powerset.mpr (Finset.Subset.refl _)
    have q : (∑ b ∈ a.powerset.erase a,f b)=∑ b ∈ a.powerset.erase a,j b := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨ne,t⟩ := mem_erase.mp hb
      have sub := mem_powerset.mp t
      have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      exact ih b.card (l.trans_eq k) b (fun i z => eq i (z.trans sub)) rfl
    rw [total,total,← add_sum_erase _ f m,← add_sum_erase _ j m,q] at e
    exact add_right_cancel e

theorem push_formula (sub : a ⊆ s) (an : a.Nonempty) (d : Lengths α) :
    plain s d a+gap s (push s d) a=total s (strip s d) := by
  have flip : (∑ B ∈ s.powerset,if Disjoint a B then strip s d (s\B) else 0)=
      ∑ B ∈ s.powerset,if a ⊆ B then strip s d B else 0 := by
    refine sum_bij' (fun B _ => s\B) (fun B _ => s\B)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro B _
    have z : Disjoint a B ↔ a ⊆ s\B := by
      constructor
      · exact fun h _ hx => mem_sdiff.mpr ⟨sub hx,disjoint_left.mp h hx⟩
      · exact fun h => disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h hx)).2
    simp only [z]
  have e (B : Finset α) : (if Disjoint a B then push s d B else 0) =
      (if Disjoint a B then strip s d B else 0) +
      (if Disjoint a B then strip s d (s\B) else 0) := by
    unfold push;split <;> simp
  unfold gap
  simp_rw [e]
  rw [sum_add_distrib,flip,plain,total,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases p : a ⊆ B
  · obtain ⟨x,hx⟩ := an
    have n := not_disjoint_iff.mpr ⟨x,hx,p hx⟩
    simp [n,p]
  · have k : B≠s := by rintro rfl;contradiction
    by_cases n : Disjoint a B <;> simp [strip,k,p,n]

theorem plain_one (s : Finset α) (d : Lengths α) (x : α) : plain s d {x}=0 := by
  refine sum_eq_zero fun B _ => ?_
  simp [disjoint_singleton_left,em']

theorem plain_empty (s : Finset α) (d : Lengths α) : plain s d ∅=0 := by simp [plain]

theorem AtRoot.push_eq (p : AtRoot s u d) (g : Good s W u) (sub : b ⊆ s) :
    push s d b=u b := by
  rcases b.eq_empty_or_nonempty with e|n
  · simp [e,push,strip,p.empty,g.zero]
  by_cases k : b=s
  · simp [k,push,strip,p.empty,g.top]
  have pr : Proper s b := ⟨n,Finset.ssubset_iff_subset_ne.mpr ⟨sub,k⟩⟩
  have ne : s\b≠s := Finset.ssubset_iff_subset_ne.mp pr.opp.2 |>.2
  rw [p.project _ pr,push,strip,if_neg k,strip,if_neg ne]

theorem Good.layout (g : Good s W u) (p : AtRoot s u d) : Layout s W d := by
  have e (A : Finset α) (sub : A ⊆ s) (hn : A.Nonempty) :
      plain s d A+gap s u A=total s (strip s d) := by
    have z : gap s (push s d) A=gap s u A := by
      refine sum_congr rfl fun B hB => ?_
      rw [p.push_eq g (mem_powerset.mp hB)]
    rw [← z,push_formula sub hn]
  refine ⟨p.toGrove,?_⟩
  intro A sub
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,plain_empty,g.small ∅ (empty_subset _) (by simp)]
  have k : {x} ⊆ s := singleton_subset_iff.mpr (sub hx)
  have a := g.missing k (singleton_nonempty x)
  rw [g.small _ k (by simp)] at a
  have b := e _ k (singleton_nonempty x)
  rw [plain_one] at b
  have c := g.missing sub ⟨x,hx⟩
  have v := e _ sub ⟨x,hx⟩
  omega

theorem Layout.project (p : Layout s W d) (g : Good s W u) : AtRoot s u d := by
  refine ⟨p.toGrove,?_⟩
  intro A h
  have t := push_formula (Finset.Subset.refl s) (h.1.mono h.sub) d
  have w : gap s (push s d) s=0 := by simp [gap_eq,total,push,strip,p.empty]
  rw [← p.eq _ (Finset.Subset.refl _),w,add_zero] at t
  have z : u A=push s d A := by
    apply same_total
    intro B sub
    have bs : B ⊂ s := ⟨sub.trans h.sub,fun k => h.2.2 (k.trans sub)⟩
    have eq := g.deletion bs
    have an := h.opp.1.mono (show s\A ⊆ s\B from sdiff_subset_sdiff (Finset.Subset.refl _) sub)
    have e := push_formula (show s\B ⊆ s from sdiff_subset) an d
    rw [← p.eq _ sdiff_subset,gap_eq,Finset.sdiff_sdiff_eq_self bs.1] at e
    omega
  have i := (Finset.ssubset_iff_subset_ne.mp h.2).2
  have j := (Finset.ssubset_iff_subset_ne.mp h.opp.2).2
  rw [z,push,strip,if_neg i,strip,if_neg j]

end
end Splits

#print axioms Splits.gap_eq
#print axioms Splits.Good.missing
#print axioms Splits.Good.deletion
#print axioms Splits.same_total
#print axioms Splits.push_formula
#print axioms Splits.plain_one
#print axioms Splits.plain_empty
#print axioms Splits.AtRoot.push_eq
#print axioms Splits.Good.layout
#print axioms Splits.Layout.project

