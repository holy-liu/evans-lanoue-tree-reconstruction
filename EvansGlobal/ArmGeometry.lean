import Halves

/-! Length identities inside a half and across its opposite half. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {d : Lengths α}

theorem Grove.beside (g : Grove s d) (hc : C ∈ arms s d) : Apart C (s\C) d := by
  refine ⟨disjoint_sdiff_self_right,?_⟩
  intro U hu w
  rw [union_sdiff_of_subset (arm_sub hc)] at hu
  by_cases z : Disjoint C U
  · exact .inr fun _ hx => mem_sdiff.mpr ⟨hu hx,fun m => disjoint_left.mp z m hx⟩
  · exact .inl (g.exhaust hc w hu z)

theorem Layout.stem_total (p : Layout s W d) : root s d s=W s+d s := by
  have k : s ∈ s.powerset := mem_powerset.mpr (Finset.Subset.refl _)
  rw [p.eq _ (Finset.Subset.refl _),root_sum,plain,← sum_erase_add _ _ k,
      ← sum_erase_add s.powerset (fun B => if Disjoint s B ∨ s ⊆ B then 0 else d B) k]
  have z : (if Disjoint s s then 0 else d s)=d s := by
    rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,p.empty];simp
    · exact if_neg (fun n => disjoint_left.mp n hx hx)
  rw [z,if_pos (.inr (Finset.Subset.refl _)),add_zero]
  refine congrArg (·+d s) (sum_congr rfl fun B hB => ?_)
  obtain ⟨ne,t⟩ := mem_erase.mp hB
  have r : ¬s ⊆ B := fun q => ne (Finset.Subset.antisymm (mem_powerset.mp t) q)
  simp [r]

theorem Grove.root_remainder (g : Grove s d) (hc : C ∈ arms s d) (sub : D ⊆ s\C) :
    root s d D=root (s\C) d D := by
  have h := (g.beside hc).add g.empty (empty_subset C) sub
  rwa [empty_union,union_sdiff_of_subset (arm_sub hc),root_empty,zero_add] at h

theorem Layout.root_whole_left (p : Layout s W d) (hc : C ∈ arms s d) (sub : D ⊆ s\C) :
    root s d (C∪D)=W C+d C+root (s\C) d D := by
  have h := (p.toGrove.beside hc).add p.empty (Finset.Subset.refl C) sub
  rw [union_sdiff_of_subset (arm_sub hc),
      (p.below (arm_sub hc) (arm_pos hc)).stem_total] at h
  exact h

theorem Layout.ordinary_whole_left (p : Layout s W d) (hc : C ∈ arms s d)
    (sub : D ⊆ s\C) (n : D.Nonempty) :
    W (C∪D)=W C+d C+root (s\C) d D := by
  rw [p.cross (union_sdiff_of_subset (arm_sub hc)).symm (p.toGrove.beside hc)
    (Finset.Subset.refl C) sub (p.toGrove.nonempty (arm_pos hc)) n,
    (p.below (arm_sub hc) (arm_pos hc)).stem_total]

theorem Halves.big_proper (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    Proper A C := by
  obtain ⟨sa,w,k⟩ := mem_big.mp x
  exact ⟨(p.tree.proper w).1,sa,fun z => by
    have y := card_le_card z; have := p.size; have := p.less; omega⟩

theorem unstrip (pr : Proper A C) (sub : D ⊆ C) : strip A u D=u D :=
  if_neg (fun e => pr.2.2 (by rw [← e];exact sub))

def massRoot (s : Finset α) (u : Lengths α) := root s u s

theorem Halves.residual (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    Layout (A\C) W u := by
  obtain ⟨_,r⟩ := p.join.left.apart (union_sdiff_of_subset (p.big_proper x).sub).symm
    (p.join.left.toGrove.beside (p.arm x))
  exact r.congr (fun _ t => unstrip (p.big_proper x).opp t)

theorem Halves.within (p : Halves s A B W u h m b) (x : C ∈ big A u m) (sub : D ⊆ A\C) :
    value A u D=root (A\C) u D := by
  unfold value
  rw [p.join.left.toGrove.root_remainder (p.arm x) sub,
      root_congr (fun _ t => unstrip (p.big_proper x).opp t)]

theorem Halves.with_branch (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ A\C) :
    value A u (C∪D)=W C+u C+root (A\C) u D := by
  unfold value
  rw [p.join.left.root_whole_left (p.arm x) sub,unstrip (p.big_proper x) (Finset.Subset.refl _),
    root_congr (fun _ t => unstrip (p.big_proper x).opp t)]

theorem Halves.inside_mix (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (sub : D ⊆ A\C) (n : D.Nonempty) :
    W (C∪D)=W C+u C+root (A\C) u D := by
  rw [p.join.left.ordinary_whole_left (p.arm x) sub n,
    unstrip (p.big_proper x) (Finset.Subset.refl _),
    root_congr (fun _ t => unstrip (p.big_proper x).opp t)]

theorem Halves.decompose (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W A=W C+u C+massRoot (A\C) u := by
  have l := p.with_branch x (Finset.Subset.refl _)
  rw [union_sdiff_of_subset (p.big_proper x).sub,← p.halfspan] at l
  exact l

theorem Halves.outside (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    s\C=(A\C)∪B := by
  have ca := (p.big_proper x).sub
  rw [← p.union]
  ext i
  have n : i ∈ B → i ∉ C := fun z r => disjoint_left.mp p.dis (ca r) z
  simp only [mem_sdiff,mem_union]
  tauto

theorem Halves.out_length (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W (s\C)=massRoot (A\C) u+u A+W B := by
  rw [p.outside x,p.join.full _ sdiff_subset _ (Finset.Subset.refl _)
    (p.res_nonempty x) (p.tree.proper p.flip.edge.1).1,p.within x (Finset.Subset.refl _),
    ← p.flip.halfspan]
  rfl

theorem Halves.extra_length (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    W s=W (s\C)+(W C+u C) := by
  rw [p.length,p.out_length x,p.decompose x]
  omega

end
end Splits

#print axioms Splits.Grove.beside
#print axioms Splits.Layout.stem_total
#print axioms Splits.Grove.root_remainder
#print axioms Splits.Layout.root_whole_left
#print axioms Splits.Layout.ordinary_whole_left
#print axioms Splits.Halves.big_proper
#print axioms Splits.unstrip
#print axioms Splits.Halves.residual
#print axioms Splits.Halves.within
#print axioms Splits.Halves.with_branch
#print axioms Splits.Halves.inside_mix
#print axioms Splits.Halves.decompose
#print axioms Splits.Halves.outside
#print axioms Splits.Halves.out_length
#print axioms Splits.Halves.extra_length

