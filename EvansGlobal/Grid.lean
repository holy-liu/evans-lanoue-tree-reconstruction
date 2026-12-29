import SignedKernel

/-! Uniform interpolation on an arbitrary (possibly infinite) alphabet.
A probability vector with denominator N can be isolated from every other
such vector by a single polynomial of degree N on its own support. -/
open Finset
namespace JointKernel
noncomputable section
open scoped Classical

variable {I J : Type} {n : ℕ} {x y : J → ℝ}

structure Grid (n : ℕ) (x : J → ℝ) where
  support : Finset J
  count : J → ℕ
  off : ∀ j, j ∉ support → count j=0
  mass : ∑ j ∈ support, count j=n
  scale : ∀ j, x j * n=(count j:ℝ)

def Grid.slots (P : Grid n x) : Finset (Σ _ : J, ℕ) :=
  P.support.sigma (fun j => range (P.count j))

theorem Grid.size (P : Grid n x) : P.slots.card=n := by
  simpa only [slots,card_sigma,card_range] using P.mass

theorem Grid.sum_on (P : Grid n x) {s : Finset J} (sub : P.support ⊆ s) :
    ∑ j ∈ s, P.count j=n :=
  (sum_subset sub (fun _ _ h => P.off _ h)).symm.trans P.mass

theorem Grid.deficit (P : Grid n x) (Q : Grid n y) (pos : 0 < n) (ne : y≠x) :
    ∃ j ∈ P.support, Q.count j < P.count j := by
  by_contra! e
  have all : ∀ j, P.count j ≤ Q.count j := by
    intro j
    by_cases h : j ∈ P.support
    · exact e _ h
    · rw [P.off _ h];exact Nat.zero_le _
  have z : (n:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  apply ne
  funext j
  apply mul_right_cancel₀ z
  rw [Q.scale,P.scale]
  suffices Q.count j = P.count j by rw [this]
  by_contra w
  let s := insert j (P.support ∪ Q.support)
  have p : P.support ⊆ s := subset_trans subset_union_left (subset_insert _ _)
  have q : Q.support ⊆ s := subset_trans subset_union_right (subset_insert _ _)
  have lt := sum_lt_sum (s:=s) (fun k _ => all k)
    ⟨j,mem_insert_self _ _,lt_of_le_of_ne (all j) (Ne.symm w)⟩
  rw [P.sum_on p,Q.sum_on q] at lt
  exact irrefl n lt

def Grid.pick (P : Grid n x) (y : J → ℝ) :=
  ∏ b ∈ P.slots, (y b.1 - (b.2:ℝ)/n)

theorem Grid.hit (P : Grid n x) (pos : 0 < n) : P.pick x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro b h
  apply sub_ne_zero.mpr
  intro e
  have k := (eq_div_iff (by exact_mod_cast pos.ne' : (n:ℝ)≠0)).mp e
  rw [P.scale] at k
  have hlt := mem_range.mp (mem_sigma.mp h).2
  exact hlt.ne (by exact_mod_cast k.symm)

theorem Grid.miss (P : Grid n x) (Q : Grid n y) (pos : 0 < n) (ne : y≠x) :
    P.pick y=0 := by
  obtain ⟨j,h,e⟩ := P.deficit Q pos ne
  have hc : (⟨j,Q.count j⟩ : Σ _ : J, ℕ) ∈ P.slots :=
    mem_sigma.mpr ⟨h,mem_range.mpr e⟩
  exact prod_eq_zero hc (sub_eq_zero.mpr ((eq_div_iff
    (by exact_mod_cast pos.ne' : (n:ℝ)≠0)).mpr (Q.scale j)))

def Observes (s : Finset I) (a : I → ℝ) (p : I → J → ℝ) (n : ℕ) : Prop :=
  ∀ r : List J, r.length ≤ n → ∑ i ∈ s, a i * (r.map (p i)).prod = 0

theorem grid_zero {s : Finset I} {a : I → ℝ} {p : I → J → ℝ}
    (pos : 0 < n) (g : ∀ i ∈ s, Nonempty (Grid n (p i)))
    (raw : Observes s a p n) : ∀ q ∈ scores s p, total s a p q = 0 := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨P⟩ := g j hj
  have e := FeasibleKernel.translated s a P.slots
    (fun i b => p i b.1) (fun b => (b.2:ℝ)/n) (by
      intro t sub
      have len := (card_le_card sub).trans_eq P.size
      have b := raw (t.toList.map Sigma.fst) (by simpa using len)
      simpa only [List.map_map,prod_map_toList,Function.comp_apply] using b)
  refine (mul_eq_zero.mp (show total s a p (p j) * P.pick (p j)=0 from ?_)).resolve_right
    (P.hit pos)
  rw [total,sum_mul,sum_filter]
  refine Eq.trans ?_ e
  refine sum_congr rfl fun i hi => ?_
  split
  · next eq => exact congrArg (fun z => a i*P.pick z) eq.symm
  · next ne =>
      obtain ⟨Q⟩ := g i hi
      change 0=a i*P.pick (p i)
      rw [P.miss Q pos ne,mul_zero]

theorem smaller_bound [Nonempty J] {s : Finset I} {a : I → ℝ} {p : I → J → ℝ}
    (pos : 0 < n) (g : ∀ i ∈ s, Nonempty (Grid n (p i)))
    (raw : Observes s a p (min n ((scores s p).card-1))) :
    Vanishes s a p := by
  rcases le_total n ((scores s p).card-1) with h|h
  · rw [min_eq_left h] at raw
    exact (fiber_iff _ _ _).mpr (grid_zero pos g raw)
  · rw [min_eq_right h] at raw
    exact fun r k => raw r (by omega)

end
end JointKernel

#print axioms JointKernel.Grid.size
#print axioms JointKernel.Grid.sum_on
#print axioms JointKernel.Grid.deficit
#print axioms JointKernel.Grid.hit
#print axioms JointKernel.Grid.miss
#print axioms JointKernel.grid_zero
#print axioms JointKernel.smaller_bound

