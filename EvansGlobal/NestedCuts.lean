import Deletion

/-! Expand a cut after restriction on the original directed edges. A
gap between the permitted sizes h and h+b forces either an untouched
h-side or all b deletions within a single (h+b)-side. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


variable {h b : ℕ}

omit [DecidableEq α] in
theorem sum_sizes {R : Type} [AddCommMonoid R] (s : Finset α) (h : ℕ) (f : Finset α → R) :
    (∑ B ∈ s.powerset, if B.card=h then f B else 0)=∑ A ∈ s.powersetCard h,f A := by
  rw [powersetCard_eq_filter,sum_filter]

theorem cut_on_sub (_p : Good s W u) {A : Finset α} (_sub : A ⊆ s) (j : ℕ)
    (hj : 0<j) (js : j<A.card) (g : Record → ℝ) :
    mix A W (restrict s u A) j g =
    ∑ B ∈ s.powerset, if (B∩A).card=j then (u B:ℝ)*nu (B∩A) W g else 0 := by
  let f (B : Finset α) := if B.card=j then nu B W g else 0
  have k := grouped (cuts s u) id u A f
  rw [sum_cuts] at k
  unfold mix
  rw [← sum_sizes]
  have e : (∑ B ∈ A.powerset,if B.card=j then (restrict s u A B:ℝ)*nu B W g else 0)=
      (∑ B ∈ A.powerset,(sumAt (cuts s u) id u A B:ℝ)*f B) := by
    simp only [restrict,f,mul_ite,mul_zero]
  rw [e,k]
  have l : (∑ B ∈ cuts s u,(u B:ℝ)*f (B∩A))=
      ∑ B ∈ s.powerset,if (B∩A).card=j then (u B:ℝ)*nu (B∩A) W g else 0 := by
    rw [sum_cuts s u (fun B => f (B∩A))]
    simp only [f,mul_ite,mul_zero]
  rw [← l]
  refine sum_congr rfl fun B _ => ?_
  by_cases t : (B∩A).card=j
  · have eq : Proper A (B∩A) := ⟨card_pos.mp (by omega),inter_subset_right,
      fun z => by have := card_le_card z; omega⟩
    simp [eq]
  · simp [f,t]

theorem mix_erase (p : Good s W u) {D : Finset α} (_sub : D ⊆ s)
    (hj : 0<h) (js : h<(s\D).card) (g : Record → ℝ) :
    mix (s\D) W (restrict s u (s\D)) h g =
      ∑ B ∈ s.powerset,if (B\D).card=h then (u B:ℝ)*nu (B\D) W g else 0 := by
  rw [cut_on_sub p sdiff_subset _ hj js]
  refine sum_congr rfl fun B hB => ?_
  have z : B∩(s\D)=B\D := by
    ext x
    simp only [mem_inter,mem_sdiff]
    have k : x ∈ B → x ∈ s := fun m => (mem_powerset.mp hB) m
    tauto
  rw [z]

def Skip (s : Finset α) (u : Lengths α) (h b : ℕ) :=
  ∀ A ⊆ s, 0<u A → A.card ≤ h ∨ h+b ≤ A.card

theorem split_after {A D : Finset α} (ad : A ⊆ s) (dd : D ⊆ s)
    (n : D.card=b) (pos : 0<b) (sk : Skip s u h b) (g : Finset α → ℝ) :
    (if (A\D).card=h then (u A:ℝ)*g (A\D) else 0) =
      (if A.card=h ∧ D ⊆ s\A then (u A:ℝ)*g A else 0)+
      (if A.card=h+b ∧ D ⊆ A then (u A:ℝ)*g (A\D) else 0) := by
  by_cases z : 0<u A
  · have k : D ⊆ s\A ↔ Disjoint A D := by
      exact ⟨fun l => disjoint_left.mpr fun _ m t => (mem_sdiff.mp (l t)).2 m,
        fun l _ t => mem_sdiff.mpr ⟨dd t,fun m => disjoint_left.mp l m t⟩⟩
    have q : (A\D).card+(A∩D).card=A.card := card_sdiff_add_card_inter _ _
    have c := card_le_card (show A∩D ⊆ D from inter_subset_right)
    rcases sk A ad z with v|v
    · have f : (A\D).card=h ↔ A.card=h ∧ D ⊆ s\A := by
        rw [k,disjoint_iff_inter_eq_empty,← card_eq_zero]
        omega
      by_cases x : (A\D).card=h
      · obtain ⟨l,d⟩ := f.mp x
        rw [if_pos x,if_pos ⟨l,d⟩,if_neg (fun w => by omega : ¬(A.card=h+b ∧ D ⊆ A)),
          sdiff_eq_self_of_disjoint (k.mp d),add_zero]
      · rw [if_neg x,if_neg (mt f.mpr x),if_neg (fun w => by omega : ¬(A.card=h+b ∧ D ⊆ A)),zero_add]
    · have f : (A\D).card=h ↔ A.card=h+b ∧ D ⊆ A := by
        constructor
        · intro w
          have x := Finset.eq_of_subset_of_card_le
            (show A∩D ⊆ D from inter_subset_right) (by omega)
          exact ⟨by omega,x ▸ (show A∩D ⊆ A from inter_subset_left)⟩
        · rintro ⟨z,y⟩
          rw [card_sdiff_of_subset y];omega
      rw [if_neg (fun w => by omega : ¬(A.card=h ∧ D ⊆ s\A)),zero_add]
      simp only [f]
  · have w : u A=0 := by omega
    simp [w]

theorem subblock (s A : Finset α) (sub : A ⊆ s) (b : ℕ) (f : Finset α → ℝ) :
    (∑ D ∈ s.powersetCard b,if D ⊆ A then f D else 0)=∑ D ∈ A.powersetCard b,f D := by
  rw [← sum_filter]
  congr 1
  ext D
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨x.1.trans sub,x.2⟩,x.1⟩⟩

def edgeAfter (s : Finset α) (W u : Lengths α) (h b : ℕ) (F : Finset α → ℝ) (g : Record → ℝ) :=
  ∑ D ∈ s.powersetCard b,F D*mix (s\D) W (restrict s u (s\D)) h g

theorem nested (p : Good s W u) (hp : 0<h) (bp : 0<b) (sm : h+b<s.card)
    (sk : Skip s u h b) (F : Finset α → ℝ) (g : Record → ℝ) :
    edgeAfter s W u h b F g =
      (∑ A ∈ s.powersetCard h,(u A:ℝ)*(∑ D ∈ (s\A).powersetCard b,F D)*nu A W g)+
      ∑ B ∈ s.powersetCard (h+b),(u B:ℝ)*∑ D ∈ B.powersetCard b,F D*nu (B\D) W g := by
  let l (D A : Finset α) :=
    if A.card=h ∧ D ⊆ s\A then F D*((u A:ℝ)*nu A W g) else 0
  let r (D A : Finset α) :=
    if A.card=h+b ∧ D ⊆ A then F D*((u A:ℝ)*nu (A\D) W g) else 0
  trans ∑ D ∈ s.powersetCard b, ∑ A ∈ s.powerset, (l D A+r D A)
  · refine sum_congr rfl fun D hd => ?_
    obtain ⟨sub,e⟩ := mem_powersetCard.mp hd
    rw [mix_erase p sub hp (by rw [card_sdiff_of_subset sub];omega),mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have k := split_after (mem_powerset.mp hA) sub e bp sk (fun A => nu A W g)
    simp only [l,r,k,mul_add,mul_ite,mul_zero]
  · rw [sum_comm,← sum_sizes s h,← sum_sizes s (h+b),← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have sub := mem_powerset.mp hA
    rw [sum_add_distrib]
    congr 1
    · by_cases x : A.card=h
      · simp only [l,x,true_and,if_true]
        rw [subblock s (s\A) sdiff_subset,← sum_mul]
        ring
      · simp [x,l]
    · by_cases x : A.card=h+b
      · simp only [r,x,true_and,if_true]
        rw [subblock s A sub,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp [x,r]

end
end Splits

#print axioms Splits.cut_on_sub
#print axioms Splits.mix_erase
#print axioms Splits.split_after
#print axioms Splits.subblock
#print axioms Splits.nested

