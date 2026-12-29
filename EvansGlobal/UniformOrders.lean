import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact uniform orders and two-block counting. The sums here are raw counts,
before the usual factor 1/n!. The split theorem allows any test of the order. -/
namespace UniformOrders
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

def orders (s : Finset α) := s.toList.permutations.toFinset

theorem mem {s : Finset α} {l : List α} :
    l ∈ orders s ↔ l.Nodup ∧ l.toFinset=s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr s.nodup_toList,?_⟩
    ext a
    rw [List.mem_toFinset,h.mem_iff,Finset.mem_toList]
  · rintro ⟨nd,hs⟩
    rw [List.perm_ext_iff_of_nodup nd s.nodup_toList]
    intro a
    rw [← List.mem_toFinset (l:=l),hs,Finset.mem_toList]

theorem card (s : Finset α) : (orders s).card=s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]

theorem len {s : Finset α} {l : List α} (h : l ∈ orders s) : l.length=s.card := by
  obtain ⟨nd,eq⟩ := mem.mp h
  rw [← eq,List.toFinset_card_of_nodup nd]

theorem concat {s t : Finset α} {u v : List α} (sub : t ⊆ s)
    (hu : u ∈ orders t) (hv : v ∈ orders (s \ t)) : u++v ∈ orders s := by
  obtain ⟨nu,eu⟩ := mem.mp hu
  obtain ⟨nv,ev⟩ := mem.mp hv
  rw [mem,List.nodup_append,List.toFinset_append,eu,ev,union_sdiff_of_subset sub]
  refine ⟨⟨nu,nv,?_⟩,rfl⟩
  rintro a ha b hb rfl
  rw [← List.mem_toFinset,eu] at ha
  rw [← List.mem_toFinset,ev] at hb
  exact (mem_sdiff.mp hb).2 ha

theorem blocks {s : Finset α} {u v : List α} (h : u++v ∈ orders s) :
    u.toFinset ⊆ s ∧ u ∈ orders u.toFinset ∧ v ∈ orders (s \ u.toFinset) := by
  rw [mem,List.nodup_append,List.toFinset_append] at h
  obtain ⟨⟨nu,nv,disj⟩,rfl⟩ := h
  have hd : Disjoint u.toFinset v.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x x1 x2
    exact disj x (List.mem_toFinset.mp x1) x (List.mem_toFinset.mp x2) rfl
  rw [union_sdiff_cancel_left hd]
  exact ⟨subset_union_left,mem.mpr ⟨nu,rfl⟩,mem.mpr ⟨nv,rfl⟩⟩

abbrev Part (α : Type) := Σ _ : Finset α, List α × List α

def pieces (s : Finset α) (k : ℕ) : Finset (Part α) :=
  (s.powersetCard k).sigma (fun t => (orders t) ×ˢ (orders (s \ t)))

def splitAtN (k : ℕ) (l : List α) : Part α :=
  ⟨(l.take k).toFinset, l.take k, l.drop k⟩

def glue (a : Part α) := a.2.1 ++ a.2.2

theorem splitting {s : Finset α} {k : ℕ} {l : List α} (hk : k ≤ s.card)
    (hl : l ∈ orders s) : splitAtN k l ∈ pieces s k := by
  have h : l.take k ++ l.drop k ∈ orders s := by rwa [List.take_append_drop]
  obtain ⟨sub,a,b⟩ := blocks h
  refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sub,?_⟩,mem_product.mpr ⟨a,b⟩⟩
  change (l.take k).toFinset.card=k
  rw [← len a,List.length_take,len hl,min_eq_left hk]

theorem joining {s : Finset α} {k : ℕ} {a : Part α}
    (ha : a ∈ pieces s k) : glue a ∈ orders s ∧ splitAtN k (glue a)=a := by
  rcases a with ⟨t,u,v⟩
  obtain ⟨m,h⟩ := mem_sigma.mp ha
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp m
  have e : u.length=k := (len a).trans eq
  refine ⟨concat sub a b,?_⟩
  change (⟨(List.take k (u++v)).toFinset, List.take k (u++v),List.drop k (u++v)⟩ :
    Part α) = ⟨t,u,v⟩
  have eu : u.toFinset=t := (mem.mp a).2
  rw [← e,List.take_left,List.drop_left,eu]

theorem split_sum {M : Type} [AddCommMonoid M] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) (f : List α → M) :
    ∑ l ∈ orders s, f l =
      ∑ t ∈ s.powersetCard k, ∑ u ∈ orders t, ∑ v ∈ orders (s \ t), f (u++v) := by
  calc
    _ = ∑ a ∈ pieces s k, f (glue a) := by
      apply sum_nbij' (splitAtN k) glue
      · exact fun _ h => splitting hk h
      · exact fun _ h => (joining h).1
      · exact fun _ _ => List.take_append_drop _ _
      · exact fun _ h => (joining h).2
      · intro l _
        exact congrArg f (List.take_append_drop _ _).symm
    _ = _ := by
      rw [pieces,sum_sigma]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_product]
      rfl

theorem first_sum (s : Finset α) (k : ℕ) (hk : k ≤ s.card) (f : Finset α → ℝ) :
    (s.card.choose k : ℝ) * (∑ l ∈ orders s, f (l.take k).toFinset) =
      (s.card.factorial : ℝ) * ∑ t ∈ s.powersetCard k, f t := by
  rw [split_sum s k hk, mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,hk'⟩ := mem_powersetCard.mp ht
  have c : (∑ u ∈ orders t, ∑ v ∈ orders (s \ t), f (List.take k (u++v)).toFinset) =
      ∑ _ ∈ orders t, ∑ _ ∈ orders (s \ t), f t := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
    rw [← hk',← len hu,List.take_left,(mem.mp hu).2]
  rw [c,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card,card,
    card_sdiff_of_subset st,hk',← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hk]

omit [DecidableEq α] in
theorem collect {M : Type} [AddCommMonoid M] (s : Finset α) (f : Finset α → M) :
    ∑ k ∈ range (s.card+1), ∑ t ∈ s.powersetCard k, f t = ∑ t ∈ s.powerset, f t := by
  rw [sum_sigma']
  apply sum_nbij' (fun x => x.2) (fun t => ⟨t.card,t⟩)
  · intro x hx
    exact mem_powerset.mpr (mem_powersetCard.mp (mem_sigma.mp hx).2).1
  · intro t ht
    have sub := mem_powerset.mp ht
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card sub)),
      mem_powersetCard.mpr ⟨sub,rfl⟩⟩
  · rintro ⟨k,t⟩ hx
    have c : t.card=k := (mem_powersetCard.mp (mem_sigma.mp hx).2).2
    simp [c]
  · intros; rfl
  · intros; rfl

theorem all_subsets (s : Finset α) (f : Finset α → ℝ) :
    ∑ l ∈ orders s, ∑ k ∈ range (s.card+1),
       (s.card.choose k : ℝ)* f (l.take k).toFinset =
      (s.card.factorial : ℝ)* ∑ t ∈ s.powerset, f t := by
  rw [sum_comm,← collect, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,first_sum s k (Nat.le_of_lt_succ (mem_range.mp hk))]

end
end UniformOrders

#print axioms UniformOrders.mem
#print axioms UniformOrders.card
#print axioms UniformOrders.len
#print axioms UniformOrders.concat
#print axioms UniformOrders.blocks
#print axioms UniformOrders.splitting
#print axioms UniformOrders.joining
#print axioms UniformOrders.split_sum
#print axioms UniformOrders.first_sum
#print axioms UniformOrders.collect
#print axioms UniformOrders.all_subsets

