import SmallCases

/-! Linear operations before a cut. Delete a fixed-size block D, observe
the loss, probe a subset of D reinserted in the prefix, and retain an
arbitrary test on the remaining order. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


theorem prefix_average (s : Finset α) (W : Lengths α) {j : ℕ} (js : j ≤ s.card)
    (f g : Record → ℝ) (F : Finset α → ℝ)
    (calcF : ∀ A ⊆ s, A.card=j → ∀ l ∈ orders A,
      (∑ r ∈ orders (s\A),f (trace (val W) (l++r)))=((s.card-j).factorial:ℝ)*F A) :
    nu s W (fun r => (s.card.choose j:ℝ)*f r*g (cutRecord j r)) =
      ∑ A ∈ s.powersetCard j,F A*nu A W g := by
  rw [nu,law,raw,split_sum s j js,div_eq_iff (fact_ne _),sum_mul]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp ha
  trans ∑ l ∈ orders A, (s.card.choose j:ℝ)*(((s.card-j).factorial:ℝ)*F A)*g (trace (val W) l)
  · refine sum_congr rfl fun l hl => ?_
    rw [← calcF A sub eq l hl,mul_sum,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have m : cutRecord j (trace (val W) (l++r))=trace (val W) l := by
      rw [← eq,← len hl,trunc]
    simp only [m]
  rw [← mul_sum]
  change _ * raw A (val W) g=_
  rw [integrate,eq]
  have c : (s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial=s.card.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial js
  rw [← c]
  ring

abbrev LossTest := ℕ → ℕ → ℕ → ℝ

def lossMark (s D : Finset α) (W : Lengths α) (f : LossTest) :=
  ∑ B ∈ D.powerset, f B.card (W s-W (s\D)) (W s-W ((s\D)∪B))

def readMark (n b : ℕ) (f : LossTest) (r : Record) :=
  ∑ k ∈ range (b+1), (b.choose k:ℝ)*
    f k (⌊r n⌋₊-⌊r (n-b)⌋₊) (⌊r n⌋₊-⌊r (n-b+k)⌋₊)

def deleteTest (n b : ℕ) (f : LossTest) (g : Record → ℝ) (r : Record) :=
  (n.choose (n-b):ℝ)*readMark n b f r*g (cutRecord (n-b) r)

theorem fixed_mark (s : Finset α) (W : Lengths α) {A : Finset α} (sub : A ⊆ s)
    {b : ℕ} (hb : b ≤ s.card) (e : A.card=s.card-b) (f : LossTest)
    {l : List α} (hl : l ∈ orders A) :
    (∑ r ∈ orders (s\A),readMark s.card b f (trace (val W) (l++r)))=
      ((s.card-(s.card-b)).factorial:ℝ)*lossMark s (s\A) W f := by
  have cn : (s\A).card=b := by rw [card_sdiff_of_subset sub,e];omega
  have k := all_subsets (s\A) (fun B => f B.card (W s-W A) (W s-W (A∪B)))
  rw [cn] at k
  rw [show s.card-(s.card-b)=b by omega,lossMark,Finset.sdiff_sdiff_eq_self sub]
  refine Eq.trans ?_ k
  refine sum_congr rfl fun r hr => sum_congr rfl fun i hi => ?_
  have full := concat sub hl hr
  have u : trace (val W) (l++r) s.card=(W s:ℝ) := by
    rw [trace,← len full,List.take_length,(UniformOrders.mem.mp full).2,val]
  have v : trace (val W) (l++r) (s.card-b)=(W A:ℝ) := by
    rw [trace,← e,← len hl,List.take_left,(UniformOrders.mem.mp hl).2,val]
  have t : trace (val W) (l++r) (s.card-b+i)=(W (A∪(r.take i).toFinset):ℝ) := by
    rw [← e,← len hl,extend,(UniformOrders.mem.mp hl).2,val]
  have nd : (r.take i).Nodup := (UniformOrders.mem.mp hr).1.take
  have le : i≤r.length := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_eq ((len hr).trans cn).symm
  simp only [u,v,t,Nat.floor_natCast,List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]

theorem delete_observed (s : Finset α) (W : Lengths α) {b : ℕ} (hb : b ≤ s.card)
    (f : LossTest) (g : Record → ℝ) :
    nu s W (deleteTest s.card b f g) =
      ∑ D ∈ s.powersetCard b, lossMark s D W f*nu (s\D) W g := by
  have k := prefix_average s W (j:=s.card-b) (Nat.sub_le _ _) (readMark s.card b f) g
    (fun A => lossMark s (s\A) W f)
    (fun _ sub eq _ hl => fixed_mark s W sub hb eq f hl)
  rw [complements s b hb] at k
  refine k.trans (sum_congr rfl fun D hD => ?_)
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hD).1]

def lossTotal (v : ℕ → ℝ) : LossTest :=
  fun i w _ => if i=0 then v w else 0

theorem total_mark (s D : Finset α) (W : Lengths α) (v : ℕ → ℝ) :
    lossMark s D W (lossTotal v)=v (W s-W (s\D)) := by
  simp [lossMark,lossTotal]

theorem delete_cut (p : Good s W u) {b j : ℕ} (hb : b ≤ s.card)
    (hj : 0<j) (jn : j≤s.card-b) (f : LossTest) (g : Record → ℝ) :
    nu s W (deleteTest s.card b f (cutTest (s.card-b) j (fun _ => g))) =
      ∑ D ∈ s.powersetCard b, lossMark s D W f *
        mix (s\D) W (restrict s u (s\D)) j g := by
  rw [delete_observed _ _ hb]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hD
  have k := p.on_subset (show s\D ⊆ s from sdiff_subset)
  have n : (s\D).card=s.card-b := (card_sdiff_of_subset sub).trans (by rw [e])
  rw [← n,k.select j hj (by omega)]

end
end Splits

#print axioms Splits.prefix_average
#print axioms Splits.fixed_mark
#print axioms Splits.delete_observed
#print axioms Splits.total_mark
#print axioms Splits.delete_cut

