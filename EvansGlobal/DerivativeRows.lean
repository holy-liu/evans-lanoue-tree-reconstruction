import Untouched

/-! The derivative in the removal variable of a fixed stem class
times the product of every other class. All its rows above m are
observable by a cut after a uniform restriction. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a l i : ℕ}

def readCoeff (k i : ℕ) : Probe where
  toFun A := (((A.comp (X+1)).coeff k).coeff i:ℝ)
  map_zero' := by simp
  map_add' := by intros; simp [add_comp,coeff_add]

def lengthCoeff (i w : ℕ) : ℝ := ((((1:K)+X)^w).coeff i:ℝ)

omit [DecidableEq α] in
theorem readCoeff_gen (s : Finset α) (W : Lengths α) (k i : ℕ) :
    readCoeff k i (gen s W)=∑ A ∈ s.powersetCard k,lengthCoeff i (W A) := by
  change ((((gen s W).comp (X+1)).coeff k).coeff i:ℝ)=_
  rw [gen_coeff,finsetSum_coeff,Rat.cast_sum]
  rfl

theorem short_by_rows {A B : P} (g : ∀ k,m<k → ∀ i,readCoeff k i A=readCoeff k i B) :
    (A-B).natDegree≤m := by
  have z : (X+1:P).natDegree=1 := by simpa using natDegree_X_add_C (1:K)
  rw [← mul_one (A-B).natDegree,← z,← natDegree_comp,sub_comp]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  exact sub_eq_zero.mpr (Polynomial.ext fun i => Rat.cast_injective (α:=ℝ) (g k hk i))

def extraCut (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) :=
  ∑ C ∈ I,(d C:P)*F (s\C) d

def markedAt (s : Finset α) (d : Lengths α) (m a j : ℕ) :=
  ∑ J ∈ (big s d m).powersetCard j,
    (cost d J:P)*extraCut (rest s J) d (byStem s d m a\J)

def keepTest (n m l a k i : ℕ) :=
  if m+k≤n then survivors n m l a k (lengthCoeff i) else fun _ => (0:ℝ)

theorem Plot.keep (p : Plot s W d m) (pos : 0<m)
    (z : Level s W d m l) (h : m<k) (a i : ℕ) :
    nu s W (keepTest s.card m l a k i)=
      readCoeff k i (extraCut s d (byStem s d m a)) := by
  rw [extraCut,map_sum]
  by_cases e : m+k≤s.card
  · rw [keepTest,if_pos e,p.retained pos z _ _ h e]
    exact sum_congr rfl fun C _ => by rw [probe_smul,F,readCoeff_gen]
  · rw [keepTest,if_neg e,nu_const]
    symm
    apply sum_eq_zero
    intro C hc
    obtain ⟨sub,_,size⟩ := mem_big.mp (mem_filter.mp hc).1
    rw [probe_smul,F,readCoeff_gen,powersetCard_eq_empty.mpr
      (by rw [card_sdiff_of_subset sub,size];omega),sum_empty,mul_zero]

theorem Plot.keep_all (p : Plot s W d m) (pos : 0<m)
    (z : Level s W d m l) (h : m<k) (j a i : ℕ) :
    ensemble s W (big s d m) (stems d) j (keepTest (s.card-j*m) m l a k i)=
      readCoeff k i (markedAt s d m a j) := by
  rw [ensemble_stems,markedAt,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨sub,j'⟩ := mem_powersetCard.mp hJ
  have g := p.left_size sub
  rw [j'] at g
  have y : Level (rest s J) W d m l := by
    intro C hc
    rw [p.remaining sub] at hc
    exact z C (mem_sdiff.mp hc).1
  have e : byStem (rest s J) d m a=byStem s d m a\J := by
    rw [byStem,byStem,p.remaining sub]
    ext
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [probe_smul,← g,(p.on_rest sub).keep pos y h,e]

theorem EvenEnds.marked_short (z : EvenEnds s W d t V r m l) (a j : ℕ)
    (lt : m+j*m<s.card) :
    (markedAt s d m a j-markedAt t r m a j).natDegree≤m := by
  refine short_by_rows fun k h i => ?_
  rw [← z.p.keep_all z.p.pos z.left h,← z.q.keep_all z.q.pos z.right h,
    z.p.all_eq z.q.toPlot z.p.pos z.size z.equal j lt,z.size]


end
end Splits

#print axioms Splits.readCoeff_gen
#print axioms Splits.short_by_rows
#print axioms Splits.Plot.keep
#print axioms Splits.Plot.keep_all
#print axioms Splits.EvenEnds.marked_short

