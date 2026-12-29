import Major

/-! The second cut through equal-size exterior samples. Original
edge contributions are counted even when suppression merges edges. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


theorem Halves.small_mix (p : Halves s A B W u h m b) {k : ℕ} (pos : 0<k) (le : k<h)
    (g : Record → ℝ) : mix s W u k g=mix A W u k g+mix B W u k g := by
  have d : Disjoint (A.powersetCard k) (B.powersetCard k) := by
    refine disjoint_left.mpr fun T a c => ?_
    obtain ⟨ha,e⟩ := mem_powersetCard.mp a
    obtain ⟨i,hi⟩ := card_pos.mp (pos.trans_eq e.symm)
    exact disjoint_left.mp p.dis (ha hi) ((mem_powersetCard.mp c).1 hi)
  have r : A.powersetCard k∪B.powersetCard k ⊆ s.powersetCard k := by
    intro T hT
    rcases mem_union.mp hT with a|a <;> obtain ⟨sub,e⟩ := mem_powersetCard.mp a
    · exact mem_powersetCard.mpr ⟨sub.trans p.sub,e⟩
    · exact mem_powersetCard.mpr ⟨sub.trans p.flip.sub,e⟩
  unfold mix
  rw [← sum_union d]
  symm
  refine sum_subset r fun T hT n => ?_
  have z : u T=0 := by
    have v := (mem_powersetCard.mp hT).2
    by_contra w
    exact n (mem_union.mpr ((p.side (Nat.pos_of_ne_zero w) (v.trans_lt le)).imp
      (fun q => mem_powersetCard.mpr ⟨q,v⟩) (fun q => mem_powersetCard.mpr ⟨q,v⟩)))
  simp [z]

theorem Major.mid (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    (s\D)\C=(A\C)∪(B\D) := by
  rw [y.outside y.mem]
  ext i
  have n : i ∈ B → i ∉ C := fun w r => disjoint_left.mp x.dis (x.subA r) w
  simp only [mem_union,mem_sdiff]
  tauto

theorem Major.mid_size (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    ((A\C)∪(B\D)).card=b+b := by
  rw [card_union_of_disjoint (x.dis.mono sdiff_subset sdiff_subset),
    x.res_size x.mem,y.res_size y.mem]

theorem Major.mid_sub (x : Major s A B C W u h m b) (y : Major s B A D W u h m b) :
    (A\C)∪(B\D) ⊆ s := union_subset (sdiff_subset.trans x.sub) (sdiff_subset.trans y.sub)

theorem Major.possibilities (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    {T : Finset α} (p : 0<u T) (k : (T\C).card=b+b) :
    T=s\D ∨ (T ⊆ B ∧ T.card=b+b) := by
  have n := x.full
  have z := x.gap
  have a := x.high
  have v := x.pos
  have c := x.cs
  rcases x.tree.compat p x.st with l|l|l|l
  · rw [sdiff_eq_empty_iff_subset.mpr l,card_empty] at k
    omega
  · have q := (x.tree.proper p).sub
    rw [card_sdiff_of_subset l] at k
    have r : s\T ∈ big s u m := mem_big.mpr ⟨sdiff_subset,x.tree.opp_pos p,by
      rw [card_sdiff_of_subset q];omega⟩
    rw [x.both y,mem_insert,mem_singleton] at r
    rcases r with w|w
    · obtain ⟨i,hi⟩ := (x.tree.proper x.st).1
      have h : i∈s\T := by rw [w];exact hi
      exact ((mem_sdiff.mp h).2 (l hi)).elim
    · exact .inl (by rw [← w,Finset.sdiff_sdiff_eq_self q])
  · have j := sdiff_eq_self_of_disjoint l
    rw [j] at k
    rcases x.side p (by omega) with d|d
    · have h' := card_le_card (show T ⊆ A\C from
        fun _ w => mem_sdiff.mpr ⟨d w,disjoint_left.mp l w⟩)
      rw [x.res_size x.mem] at h'
      omega
    · exact .inr ⟨d,k⟩
  · have r : s\C ⊆ T\C := fun _ w =>
      mem_sdiff.mpr ⟨(mem_union.mp (l (mem_sdiff.mp w).1)).resolve_right (mem_sdiff.mp w).2,
        (mem_sdiff.mp w).2⟩
    have i := card_le_card r
    rw [x.out_size] at i
    omega

theorem Major.second (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (g : Record → ℝ) : mix (s\C) W (restrict s u (s\C)) (b+b) g=
        (u D:ℝ)*nu ((A\C)∪(B\D)) W g+mix B W u (b+b) g := by
  have z := x.bt
  have a := x.pos
  have n : s\D ∉ B.powersetCard (b+b) := by
    intro h'
    have := (mem_powersetCard.mp h').2
    have := y.out_size
    omega
  have i : insert (s\D) (B.powersetCard (b+b)) ⊆ s.powerset := by
    intro T hT
    rcases mem_insert.mp hT with e|e
    · exact mem_powerset.mpr (by rw [e];exact sdiff_subset)
    · exact mem_powerset.mpr ((mem_powersetCard.mp e).1.trans y.sub)
  rw [mix_erase x.tree x.cs_sub (by omega) (by rw [x.out_size];omega)]
  have q (T : Finset α) (_ : T ∈ s.powerset) (off : T ∉ insert (s\D) (B.powersetCard (b+b))) :
      (if (T\C).card=b+b then (u T:ℝ)*nu (T\C) W g else 0)=0 := by
    split
    · rename_i hT
      have k : u T=0 := by
        by_contra h
        exact off (mem_insert.mpr ((x.possibilities y (Nat.pos_of_ne_zero h) hT).imp_right
          mem_powersetCard.mpr))
      simp [k]
    · rfl
  rw [← sum_subset i q,sum_insert n,x.mid y,x.mid_size y,if_pos rfl,x.tree.complement y.cs_sub]
  refine congrArg (_+·) (sum_congr rfl fun T ht => ?_)
  obtain ⟨k,l⟩ := mem_powersetCard.mp ht
  rw [sdiff_eq_self_of_disjoint (x.dis.symm.mono k x.subA),if_pos l]


end
end Splits

#print axioms Splits.Halves.small_mix
#print axioms Splits.Major.mid
#print axioms Splits.Major.mid_size
#print axioms Splits.Major.mid_sub
#print axioms Splits.Major.possibilities
#print axioms Splits.Major.second

