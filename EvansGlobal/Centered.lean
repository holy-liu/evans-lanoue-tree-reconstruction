import AveragePoly

/-! Comparison at a unique leaf centroid. Removing one whole class
and all but one of it gives two short product differences. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

structure Centered (s : Finset α) (W d : Lengths α) (m : ℕ) : Prop extends Plot s W d m where
  pos : 0<m
  many : m+m<s.card
  seen : (big s d m).Nonempty

structure Comparison (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m : ℕ) : Prop where
  p : Centered s W d m
  q : Centered t V r m
  size : s.card=t.card
  equal : nu s W=nu t V

theorem Peak.centered (x : Peak s u m) (g : Good s W u) (c : Central s u) :
    Centered s W (short s u) m := by
  have l : m+m<s.card := by have := x.minor;omega
  have p := x.plot g c
  exact ⟨p,x.pos,l,by rw [← p.sides g x.pos l];exact x.seen⟩

theorem Comparison.flip (k : Comparison s W d t V r m) : Comparison t V r s W d m :=
  ⟨k.q,k.p,k.size.symm,k.equal.symm⟩

theorem Comparison.common (k : Comparison s W d t V r m) {Z : P}
    (one : Z.eval 1=1) (z : m ≤ Z.natDegree)
    (l : Z ∣ F s d) (h : Z ∣ F t r) : F s d=F t r :=
  common_factor k.p.lay k.q.lay k.p.bound k.q.bound (gen_eq k.size k.equal) Z z one l h

theorem Comparison.resting (k : Comparison s W d t V r m) (sub : I ⊆ big s d m)
    (sub' : I' ⊆ big t r m) (le : m≤(rest s I).card) (z : F (rest s I) d=F (rest t I') r) :
    F s d=F t r := by
  refine k.common (F_normal (rest s I) d).value (by rw [F_degree];exact le) ?_ ?_
  · rw [k.p.factor_out (sub.trans k.p.to_arms)]
    exact dvd_mul_right _ _
  · rw [z,k.q.factor_out (sub'.trans k.q.to_arms)]
    exact dvd_mul_right _ _

theorem Comparison.subclass (k : Comparison s W d t V r m) (sub : I ⊆ big s d m)
    (sub' : I' ⊆ big t r m) (h : I.Nonempty)
    (z : (∏ C ∈ I,F C d)=∏ C ∈ I',F C r) : F s d=F t r := by
  have c := sub.trans k.p.to_arms
  have g := sub'.trans k.q.to_arms
  rw [← k.p.grove.product c,← k.q.grove.product g] at z
  have e : m≤(gather I).card := by
    obtain ⟨C,j⟩ := h
    exact (mem_big.mp (sub j)).2.2.ge.trans (card_le_card (part j))
  refine k.common (F_normal (gather I) d).value (by rw [F_degree];exact e) ?_ ?_
  · rw [k.p.factor_out c,k.p.grove.product c]
    exact dvd_mul_left _ _
  · rw [z,k.q.factor_out g,k.q.grove.product g]
    exact dvd_mul_left _ _

theorem Comparison.large_exterior (k : Comparison s W d t V r m)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m) (h : I.Nonempty) (sz : I.card=I'.card)
    (gap : m+m ≤ s.card-I.card*m)
    (all : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I.card)
    (near : ensemble s W I (stems d) (I.card-1)=ensemble t V I' (stems r) (I.card-1)) :
    F s d=F t r := by
  have a := k.p.on_rest sub
  have b := k.q.on_rest sub'
  have eq : (rest s I).card=(rest t I').card := by rw [k.p.left_size sub,k.q.left_size sub',k.size,sz]
  have j : m+m ≤ (rest t I').card := by rw [← eq,k.p.left_size sub];exact gap
  have r' : ensemble s W I (stems d) I.card=ensemble t V I' (stems r) I'.card :=
    all.trans (by rw [sz])
  have y := a.lay.short a.bound
  rw [gen_eq eq (law_removed sub sub' r')] at y
  have z : (F (rest s I) d-F (rest t I') r).natDegree ≤ m := by
    rw [show F (rest s I) d-F (rest t I') r=
      (F (rest s I) d-gen (rest t I') V)-(F (rest t I') r-gen (rest t I') V) by ring]
    exact (natDegree_sub_le _ _).trans (max_le y (b.lay.short b.bound))
  have hm : I'.Nonempty := card_pos.mp ((card_pos.mpr h).trans_eq sz)
  have u := byMass_short (weightAt I d (I.card-1)) (short_removed_eq k.p.toPlot k.q.toPlot
    k.size sub sub' near)
  rw [k.p.scaled_average sub h,weight_eq near,sz,k.q.scaled_average sub' hm] at u
  have r0 := gap_recover _ _ _ _ j (F_spec _ _) (average_spec sub h) z (by
    rw [eval_sub,(F_normal _ _).value,(F_normal _ _).value,sub_self]) u (by
    rw [eval_sub,eval_mul,eval_mul,(F_normal _ _).value,(F_normal _ _).value,average_one sub h,
      average_one sub' hm,sub_self])
  exact k.resting sub sub' (by omega) r0.1


end
end Splits

#print axioms Splits.Peak.centered
#print axioms Splits.Comparison.flip
#print axioms Splits.Comparison.common
#print axioms Splits.Comparison.resting
#print axioms Splits.Comparison.subclass
#print axioms Splits.Comparison.large_exterior

