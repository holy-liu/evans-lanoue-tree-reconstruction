import UniformOrders

/-! The alternating marked position in (11). This counts every order and
applies to an arbitrary real-valued function of two successive leaf sets. -/
open Finset UniformOrders
namespace MarkPosition
noncomputable section
variable {α : Type} [DecidableEq α]

theorem head_sel (s : Finset α) (sn : s.Nonempty) (f : Finset α → ℝ) :
    ∑ v ∈ orders s, f (v.take 1).toFinset =
       ((s.card-1).factorial : ℝ)* ∑ i ∈ s, f {i} := by
  rw [split_sum s 1 (card_pos.mpr sn)]
  have h : ∀ u ∈ s.powersetCard 1,
      (∑ a ∈ orders u, ∑ b ∈ orders (s \ u), f (List.take 1 (a++b)).toFinset) =
       ((s.card-1).factorial : ℝ)*f u := by
    intro u hu
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hu
    have k : (∑ a ∈ orders u, ∑ b ∈ orders (s \ u), f (List.take 1 (a++b)).toFinset) =
        ∑ _ ∈ orders u, ∑ _ ∈ orders (s \ u), f u := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      rw [← eq,← len ha,List.take_left,(mem.mp ha).2]
    rw [k,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,UniformOrders.card,
      UniformOrders.card,card_sdiff_of_subset sub,eq]
    simp
  rw [sum_congr rfl h,mul_sum]
  symm
  apply sum_bij (fun i _ => {i})
  · intro i hi
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hi,card_singleton _⟩
  · intro i hi j hj x
    simpa using x
  · intro t ht
    obtain ⟨sub,h1⟩ := mem_powersetCard.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    exact ⟨i,singleton_subset_iff.mp sub,rfl⟩
  · intros; rfl

theorem toggle (s : Finset α) (k : ℕ) (f : Finset α → Finset α → ℝ) :
    (∑ t ∈ s.powersetCard k, ∑ i ∈ s \ t, f t (insert i t)) =
     ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, f t (insert i t) := by
  have er : ∀ i, (s.erase i).powersetCard k =
      (s.powersetCard k).filter (fun t => i ∉ t) := by
    intro i
    ext t
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a.trans (erase_subset _ _),b⟩,fun m => (mem_erase.mp (a m)).1 rfl⟩
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨?_,b⟩
      rintro j hj
      exact mem_erase.mpr ⟨fun eq => c (eq ▸ hj),a hj⟩
  have sd : ∀ t : Finset α, s \ t = s.filter (fun i => i ∉ t) := fun _ => by ext; simp
  simp_rw [er,sd,sum_filter]
  rw [sum_comm]

theorem pair_count (s : Finset α) (k : ℕ) (hk : k<s.card) (f : Finset α → Finset α → ℝ) :
    (∑ l ∈ orders s, f (l.take k).toFinset (l.take (k+1)).toFinset) =
    ((k.factorial:ℝ)*(s.card-1-k).factorial) *
      ∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, f t (insert i t) := by
  rw [split_sum s k hk.le,← toggle,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have cj := card_sdiff_of_subset st
  have hp : (s \ t).Nonempty := card_pos.mp (by omega)
  let F := fun B => f t (t ∪ B)
  have a : ∀ u ∈ orders t,
      (∑ v ∈ orders (s \ t), f (List.take k (u++v)).toFinset
          (List.take (k+1) (u++v)).toFinset) =
      ((s.card-1-k).factorial:ℝ) * ∑ i ∈ s \ t, f t (insert i t) := by
    intro u hu
    have eq : u.length=k := (len hu).trans ct
    have ident : ∀ v : List α,
        f (List.take k (u++v)).toFinset (List.take (k+1) (u++v)).toFinset =
          F (v.take 1).toFinset := by
      intro v
      rw [← eq,List.take_left,List.take_append,List.take_of_length_le (by omega :
        u.length ≤ u.length+1),List.toFinset_append,(mem.mp hu).2]
      simp [F]
    simp_rw [ident]
    rw [head_sel _ hp F,show (s \ t).card-1 = s.card-1-k by omega]
    simp [F]
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,UniformOrders.card,ct,← mul_assoc]

def coeff (n k : ℕ) : ℝ := ((n-1).choose k : ℝ)*(-1:ℝ)^k

theorem position (s : Finset α) (f : Finset α → Finset α → ℝ) :
    (∑ l ∈ orders s, ∑ k ∈ range s.card,
      coeff s.card k * f (l.take k).toFinset (l.take (k+1)).toFinset) =
      ((s.card-1).factorial:ℝ) * ∑ i ∈ s,
        ∑ t ∈ (s.erase i).powerset, (-1:ℝ)^t.card * f t (insert i t) := by
  have one : ∀ k ∈ range s.card,
      (∑ l ∈ orders s, coeff s.card k * f (l.take k).toFinset (l.take (k+1)).toFinset) =
      ((s.card-1).factorial:ℝ) * ∑ i ∈ s,
        ∑ t ∈ (s.erase i).powersetCard k, (-1:ℝ)^t.card * f t (insert i t) := by
    intro k hk
    have lt := mem_range.mp hk
    rw [← mul_sum,pair_count s k lt,← mul_assoc]
    have num : coeff s.card k * ((k.factorial:ℝ)*(s.card-1-k).factorial) =
         ((s.card-1).factorial:ℝ) * (-1:ℝ)^k := by
      unfold coeff
      rw [← Nat.choose_mul_factorial_mul_factorial (show k≤s.card-1 by omega)]
      simp only [Nat.cast_mul]
      ring
    rw [num,mul_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]
  rw [sum_comm,sum_congr rfl one,← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e : (s.erase i).card+1=s.card := card_erase_add_one hi
  exact (show ∑ k ∈ range s.card, ∑ t ∈ (s.erase i).powersetCard k,
        (-1:ℝ)^t.card * f t (insert i t) = _ from by
    conv_lhs => rw [← e]
    exact UniformOrders.collect _ _)

end
end MarkPosition
#print axioms MarkPosition.head_sel
#print axioms MarkPosition.toggle
#print axioms MarkPosition.pair_count
#print axioms MarkPosition.position

