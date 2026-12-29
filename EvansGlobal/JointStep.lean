import Average

/-! Joint counts of a selected subset and one more leaf. The test keeps
both successive lengths and the number of leaves in the first set. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


abbrev Step := ℕ → ℕ → ℕ → ℝ

def jump (s : Finset α) (W : Lengths α) (A : Finset α) (f : Step) : ℝ :=
  ∑ x ∈ s\A,f A.card (W A) (W (insert x A))

def pairs (s : Finset α) (W : Lengths α) (f : Step) : ℝ :=
  ∑ A ∈ s.powerset,jump s W A f

def watch (n : ℕ) (f : Step) (r : Record) :=
  ∑ k ∈ range (n+1),(n.choose k:ℝ)*((n-k:ℕ):ℝ)*f k ⌊r k⌋₊ ⌊r (k+1)⌋₊

theorem one_more (s : Finset α) (W : Lengths α) (f : Step) (sub : a ⊆ s)
    {l : List α} (hl : l ∈ orders a) :
    (∑ b ∈ orders (s\a), ((s.card-a.card:ℕ):ℝ)*f a.card
        ⌊trace (val W) (l++b) a.card⌋₊ ⌊trace (val W) (l++b) (a.card+1)⌋₊) =
    ((s.card-a.card).factorial:ℝ)*jump s W a f := by
  have x := (UniformOrders.mem.mp hl).2
  rcases (s\a).eq_empty_or_nonempty with e|h
  · have z := card_sdiff_of_subset sub
    rw [e,card_empty] at z
    simp [← z,jump,e]
  let g (B : Finset α) := f a.card (W a) (W (a∪B))
  have y := first_sum (s\a) 1 (card_pos.mpr h) g
  rw [powersetCard_one,sum_map,Nat.choose_one_right,card_sdiff_of_subset sub,mul_sum] at y
  have m : (∑ b ∈ orders (s\a), ((s.card-a.card:ℕ):ℝ)*g (List.take 1 b).toFinset) =
      ((s.card-a.card).factorial:ℝ)*jump s W a f := by
    simpa [jump,g,union_comm] using y
  refine Eq.trans ?_ m
  refine sum_congr rfl fun b _ => ?_
  have k : trace (val W) (l++b) a.card = (W a:ℝ) := by
    rw [trace,← len hl,List.take_left,x,val]
  have j : trace (val W) (l++b) (a.card+1) = (W (a∪(b.take 1).toFinset):ℝ) := by
    rw [← len hl,extend,x,val]
  simp [k,j,g]

theorem fixed_size (s : Finset α) (W : Lengths α) (f : Step) {k : ℕ} (h : k≤s.card) :
    (∑ l ∈ orders s,(s.card.choose k:ℝ)*((s.card-k:ℕ):ℝ)*
      f k ⌊trace (val W) l k⌋₊ ⌊trace (val W) l (k+1)⌋₊) =
    (s.card.factorial:ℝ)*∑ A ∈ s.powersetCard k,jump s W A f := by
  rw [split_sum s k h,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨sub,rfl⟩ := mem_powersetCard.mp ha
  trans ∑ _ ∈ orders A,(s.card.choose A.card:ℝ)*
    (((s.card-A.card).factorial:ℝ)*jump s W A f)
  · refine sum_congr rfl fun l hl => ?_
    rw [← one_more _ _ _ sub hl,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_assoc]
  rw [sum_const,nsmul_eq_mul,UniformOrders.card]
  have c : (s.card.choose A.card:ℝ)*A.card.factorial*(s.card-A.card).factorial =
      s.card.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (card_le_card sub)
  rw [← c]
  ring

theorem watch_eq (s : Finset α) (W : Lengths α) (f : Step) :
    nu s W (watch s.card f)=pairs s W f := by
  rw [nu,law,raw,div_eq_iff (fact_ne _),mul_comm,pairs,← collect]
  unfold watch
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun k hk => fixed_size s W f (Nat.le_of_lt_succ (mem_range.mp hk))

theorem pairs_eq (n : s.card=t.card) (e : nu s W=nu t V) (f : Step) :
    pairs s W f=pairs t V f := by rw [← watch_eq,← watch_eq,n,e]

end
end Splits

#print axioms Splits.one_more
#print axioms Splits.fixed_size
#print axioms Splits.watch_eq
#print axioms Splits.pairs_eq

