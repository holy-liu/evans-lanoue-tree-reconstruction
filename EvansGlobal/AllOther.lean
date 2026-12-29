import MarkReadout

/-! If a positive-degree prime fails to match at a prescribed label,
it must occur at every other label across the comparison. This uses
only the observed removal orders up to r-2. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

variable {f : Label} {q : P}

theorem Distinct.turn (k : Distinct s W d t V r m l a M f) :
    Distinct t V r s W d m l a M f := ⟨k.toHighest.turn,k.ri,k.li⟩

theorem mark_always (I : Finset (Finset α)) (d : Lengths α) (M : ℕ) (f : Label)
    (j : ℕ) (h : A ∈ I) (e : q ∣ armPart d A) :
    q ∣ MarkCarriers.marked I j (armPart d) (tagP d M f) (tagP d M f A) := by
  apply Finset.dvd_sum
  intro J hJ
  rw [MarkCarriers.term]
  by_cases n : A∈J
  · rw [prod_eq_zero n (sub_self _),zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right (e.trans (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨h,n⟩))) _

theorem label_difference {x y : ℚ} (h : x≠y) (pos : 0<q.natDegree) :
    ¬ q ∣ scalar x-scalar y := by
  have e : scalar x-scalar y=scalar (x-y) := by simp [scalar]
  rw [e]
  intro d
  have t := natDegree_le_of_dvd d (scalar_ne (sub_ne_zero.mpr h))
  rw [scalar,natDegree_C] at t
  omega

theorem two_missing {I : Finset (Finset α)} {g : Finset α → P}
    (x : A ∈ I) (y : B ∈ I) (e : B≠A)
    (a : ¬q ∣ g A) (b : ¬q ∣ g B) :
    (MarkCarriers.carriers I g q).card+2≤I.card := by
  have t : MarkCarriers.carriers I g q ⊆ I\{A,B} := by
    intro C hc
    obtain ⟨h,k⟩ := MarkCarriers.member.mp hc
    refine mem_sdiff.mpr ⟨h,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact a k
    · exact b k
  have u := insert_subset x (singleton_subset_iff.mpr y)
  have z := card_le_card t
  have w := card_le_card u
  rw [card_sdiff_of_subset u,card_pair e.symm] at z
  rw [card_pair e.symm] at w
  omega

theorem Distinct.all_other (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (matchL : label d M f A=label r M f A')
    (pr : Prime q) (pos : 0<q.natDegree)
    (left : q ∣ armPart d A) (right : ¬q ∣ armPart r A') :
    ∀ B ∈ big t r m,B≠A' → q ∣ armPart r B := by
  intro B hb ne
  by_contra bad
  have l0 := (two_missing y hb ne right bad).trans_eq k.card.symm
  have rd := MarkCarriers.read (big t r m) (armPart r) (tagP r M f) q pr
    (fun _ u _ v e => label_difference (fun hv => e (k.ri u v hv)) pos) A' y
  apply right
  apply rd.mp
  rw [show tagP r M f A'=scalar (label r M f A') from rfl,← matchL,← k.marked_eq f _ l0]
  exact mark_always _ _ _ _ _ x left

end
end Splits

#print axioms Splits.Distinct.turn
#print axioms Splits.mark_always
#print axioms Splits.label_difference
#print axioms Splits.two_missing
#print axioms Splits.Distinct.all_other

