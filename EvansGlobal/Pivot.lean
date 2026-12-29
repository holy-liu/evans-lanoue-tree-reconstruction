import FollowStart

/-! After an arbitrary prefix, mark a single leaf by its increment
and read the entire extension polynomial of the rest of the suffix.
The law on the prefix is retained jointly, with its weight. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

open UniformOrders

def incSpan (A : Finset α) (W : Lengths α) : Lengths α := fun B => W (A∪B)-W A

def pivot (n j M : ℕ) (f : Probe) (r : Record) :=
  if ⌊r (j+1)⌋₊-⌊r j⌋₊=M then follow n (j+1) ⌊r j⌋₊ f r else 0

def pivotTest (m M : ℕ) (f : Probe) : Operator := fun n g r =>
  (n.choose (n-m):ℝ)*((m:ℝ)*pivot n (n-m) M f r)*g (cutRecord (n-m) r)

theorem pivot_sum (W : Lengths α) (M : ℕ) (f : Probe)
    (x : A ⊆ s) (y : B ∈ (s\A).powersetCard 1)
    {l r : List α} (hl : l ∈ orders A) (hr : r ∈ orders B) :
    (∑ q ∈ orders ((s\A)\B),pivot s.card A.card M f (trace (val W) (l++(r++q))))=
    (((s\A).card-1).factorial:ℝ)*
      f (if incSpan A W B=1*M then extensions (s\A) (incSpan A W) B else 0) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp y
  have z : l++r ∈ orders (A∪B) := by
    have zz : (A∪B)\A=B := by
      have d0 := disjoint_sdiff_self_right.mono_right sub
      ext i
      have w : i ∈ A → i ∈ B → False := fun u v => disjoint_left.mp d0 u v
      simp only [mem_sdiff,mem_union]
      tauto
    exact concat subset_union_left hl (zz.symm ▸ hr)
  have e : (A∪B).card=A.card+1 := by
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right sub),sz]
  have j := z
  have v (q : List α) : ⌊trace (val W) (l++(r++q)) A.card⌋₊=W A := by
    rw [trace,← len hl,List.take_left,(UniformOrders.mem.mp hl).2,val,Nat.floor_natCast]
  have u (q : List α) : ⌊trace (val W) (l++(r++q)) (A.card+1)⌋₊=W (A∪B) := by
    rw [trace,← List.append_assoc,← e,← len j,List.take_left,(UniformOrders.mem.mp j).2,
      val,Nat.floor_natCast]
  simp only [pivot,v,u,one_mul,incSpan]
  by_cases h : W (A∪B)-W A=M
  · simp only [if_pos h,← List.append_assoc]
    have c := card_sdiff_of_subset x
    have a := card_sdiff_of_subset sub
    have l0 := card_le_card x
    have l1 := card_le_card sub
    have k := follow_sum (B:=(s\A)\B) (n:=s.card) W f (W A) j (by omega)
    rw [e,a,sz] at k
    simpa only [extensions,incSpan,union_assoc] using k
  · simp [h]

theorem fixed_pivot (W : Lengths α) (M : ℕ) (f : Probe)
    (x : A ⊆ s) (sz : (s\A).card=m) (pos : 0<m)
    {l : List α} (hl : l ∈ orders A) :
    (∑ r ∈ orders (s\A),(m:ℝ)*pivot s.card A.card M f (trace (val W) (l++r)))=
      (m.factorial:ℝ)*f (anchors (s\A) (incSpan A W) M 1) := by
  rw [← mul_sum,split_sum _ 1 (by omega),anchors,map_sum]
  have k : (m:ℝ)*(m-1).factorial=m.factorial := by
    have h := Nat.factorial_succ (m-1)
    rw [Nat.sub_add_cancel pos] at h
    exact_mod_cast h.symm
  rw [← k,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_congr rfl (fun r hr => pivot_sum W M f x hb hl hr),sum_const,
    UniformOrders.card,(mem_powersetCard.mp hb).2,sz]
  simp

theorem pivot_obs (s : Finset α) (W : Lengths α) (M : ℕ) (f : Probe)
    (pos : 0<m) (le : m≤s.card) (g : Record → ℝ) :
    nu s W (pivotTest m M f s.card g)=
      ∑ D ∈ s.powersetCard m,f (anchors D (incSpan (s\D) W) M 1)*nu (s\D) W g := by
  have h := prefix_average s W (j:=s.card-m) (Nat.sub_le _ _)
    (fun r => (m:ℝ)*pivot s.card (s.card-m) M f r) g
    (fun A => f (anchors (s\A) (incSpan A W) M 1)) (by
      intro A x sz l hl
      have z : (s\A).card=m := by rw [card_sdiff_of_subset x,sz];omega
      rw [show s.card-(s.card-m)=m by omega,← sz]
      exact fixed_pivot W M f x z pos hl)
  rw [complements s m le] at h
  refine h.trans (sum_congr rfl fun D hD => ?_)
  rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hD).1]

end
end Splits

#print axioms Splits.pivot_sum
#print axioms Splits.fixed_pivot
#print axioms Splits.pivot_obs

