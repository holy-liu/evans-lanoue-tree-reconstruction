import ArmGeometry
import Deletion

/-! The exceptional b-set is exactly the complement X of a largest
branch in one half. The same rooted subset sum occurs with three
different charges on the final removal. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {f : LossTest}

def OpenTest (f : LossTest) := ∀ w z,f 0 w z=0

def packet (D : Finset α) (u : Lengths α) (d : ℕ) (f : LossTest) :=
  ∑ P ∈ D.powerset, f P.card (massRoot D u+d) (massRoot D u-root D u P)

theorem at_block (t D : Finset α) (W u : Lengths α) {L d : ℕ}
    (z : OpenTest f) (all : W t=L+massRoot D u) (bare : W (t\D)+d=L)
    (part : ∀ P ⊆ D, P.Nonempty → W ((t\D)∪P)=L+root D u P) :
    lossMark t D W f=packet D u d f := by
  refine sum_congr rfl fun P hp => ?_
  rcases P.eq_empty_or_nonempty with e|n
  · rw [e,card_empty,z,z]
  · rw [all,part P (mem_powerset.mp hp) n]
    congr 1 <;> omega

theorem Halves.center_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark A (A\C) W f=packet (A\C) u (u C) f := by
  refine at_block A _ W _ (L:=W C+u C) z (p.decompose x) ?_ ?_
  · rw [Finset.sdiff_sdiff_eq_self (p.big_proper x).sub]
  · intro P hP n
    rw [Finset.sdiff_sdiff_eq_self (p.big_proper x).sub,p.inside_mix x hP n]

theorem Halves.remove_rest (p : Halves s A B W u h m b) (x : C ∈ big A u m) :
    (s\C)\(A\C)=B := by
  rw [p.outside x]
  ext i
  have t : i∈B → i∉A\C :=
    fun j k => disjoint_left.mp p.dis (mem_sdiff.mp k).1 j
  simp only [mem_sdiff (s:=(A\C)∪B),mem_union]
  tauto

theorem Halves.outer_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark (s\C) (A\C) W f=packet (A\C) u (u A) f := by
  refine at_block _ _ _ _ (L:=W B+u A) z ?_ ?_ ?_
  · rw [p.out_length x];omega
  · rw [p.remove_rest x]
  · intro P hP n
    rw [p.remove_rest x,union_comm,p.join.full _ (hP.trans sdiff_subset) _
      (Finset.Subset.refl _) n (p.tree.proper p.flip.edge.1).1,p.within x hP,← p.flip.halfspan]
    omega

theorem Halves.lose_left (p : Halves s A B W u h m b) (sub : D ⊆ A) (lt : D.card<h) :
    W (s\D)=value A u (A\D)+u A+W B := by
  have t : s\D=(A\D)∪B := by
    rw [← p.union]
    ext i
    have z : i ∈ B → i ∉ D := fun j k => disjoint_left.mp p.dis (sub k) j
    simp only [mem_sdiff,mem_union]
    tauto
  have n : (A\D).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset sub,p.size];omega)
  rw [t,p.join.full _ sdiff_subset _ (Finset.Subset.refl _) n (p.tree.proper p.flip.edge.1).1,
    ← p.flip.halfspan]

theorem Halves.restore (p : Halves s A B W u h m b) (sub : D ⊆ A) (lt : D.card<h)
    {P : Finset α} (pd : P ⊆ D) :
    W ((s\D)∪P)=value A u ((A\D)∪P)+u A+W B := by
  have ke (T : Finset α) (pt : P ⊆ T) : (T\D)∪P=T\(D\P) := by
    ext i
    have t : i∈P → i∈T := fun a => pt a
    simp only [mem_union,mem_sdiff]
    tauto
  rw [ke s (pd.trans (sub.trans p.sub)),ke A (pd.trans sub)]
  exact p.lose_left (sdiff_subset.trans sub) ((card_le_card sdiff_subset).trans_lt lt)

theorem Halves.full_mark (p : Halves s A B W u h m b) (x : C ∈ big A u m)
    (z : OpenTest f) : lossMark s (A\C) W f=packet (A\C) u 0 f := by
  have sub := (p.big_proper x).sub
  have n : (A\C).card<h := by rw [p.res_size x];exact p.bt
  refine at_block _ _ _ _ (L:=W C+u C+u A+W B) z ?_ ?_ ?_
  · rw [p.length,p.decompose x];omega
  · rw [p.lose_left sdiff_subset n,Finset.sdiff_sdiff_eq_self sub]
    have j := p.with_branch x (empty_subset (A\C))
    rw [union_empty,root_empty,add_zero] at j
    rw [j,add_zero]
  · intro P hP _
    rw [p.restore sdiff_subset n hP,Finset.sdiff_sdiff_eq_self sub,p.with_branch x hP]
    omega

end
end Splits

#print axioms Splits.at_block
#print axioms Splits.Halves.center_mark
#print axioms Splits.Halves.remove_rest
#print axioms Splits.Halves.outer_mark
#print axioms Splits.Halves.lose_left
#print axioms Splits.Halves.restore
#print axioms Splits.Halves.full_mark

