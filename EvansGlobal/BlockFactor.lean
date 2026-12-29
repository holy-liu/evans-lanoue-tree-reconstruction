import FirstCut

/-! A denominator bound for a prescribed set of observation times.
If the gaps between times have sizes b₁,...,bₖ, reordering each block
preserves every event. A common factor ∏ bᵢ! follows by prefix splitting. -/
namespace RecordGap
noncomputable section
open Finset UniformOrders FirstCut

theorem power_factorial (n : ℕ) : 2^n ≤ 2*n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ,Nat.factorial_succ]
      calc
        _ ≤ 2*(n+1).factorial*2 := Nat.mul_le_mul_right _ ih
        _ = 2*(2*(n+1).factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

def matchAt (x y : Record) (i : ℕ) : ℕ := if x i = y i then 1 else 0
def hit (A : Finset ℕ) (x y : Record) := ∏ i ∈ A, matchAt x y i

variable {α : Type} [DecidableEq α]

def freq (s : Finset α) (W : Finset α → ℝ) (A : Finset ℕ) (x : Record) :=
  ∑ l ∈ orders s, hit A x (trace W l)

theorem split_freq (s : Finset α) (W : Finset α → ℝ) {A : Finset ℕ}
    {k : ℕ} (hk : k ≤ s.card) (top : ∀ i ∈ A,i < k) (x : Record) :
    freq s W (insert k A) x =
      ∑ t ∈ s.powersetCard k,
        (s.card-k).factorial * (if x k=W t then 1 else 0) * freq t W A x := by
  have no : k ∉ A := fun e => (top k e).false
  rw [freq,split_sum s k hk]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  rw [freq,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have len' := (len hu).trans sz
  have agree (v : List α) :
      hit (insert k A) x (trace W (u++v)) =
       (if x k = W t then 1 else 0) * hit A x (trace W u) := by
    have m : trace W (u++v) k=W t := by
      rw [trace,← len',List.take_left,(UniformOrders.mem.mp hu).2]
    rw [hit,prod_insert no,matchAt,m,hit]
    apply congrArg (fun y : ℕ => (if x k = W t then 1 else 0)*y)
    apply prod_congr rfl
    intro i hi
    simp only [matchAt,trace,List.take_append_of_le_length ((top _ hi).le.trans_eq len'.symm)]
    rfl
  simp_rw [agree]
  rw [sum_const,smul_eq_mul,UniformOrders.card,card_sdiff_of_subset sub,sz,mul_assoc]

def Divides (n : ℕ) (A : Finset ℕ) (d : ℕ) : Prop :=
  ∀ {β : Type} [DecidableEq β] (s : Finset β) (W : Finset β → ℝ) (x : Record),
    s.card=n → d ∣ freq s W A x

theorem common (A : Finset ℕ) (n : ℕ) (cap : ∀ i ∈ A,i ≤ n) :
    ∃ d : ℕ, 2^n ≤ 2^(A.card+1)*d ∧ Divides n A d := by
  induction A using Finset.strongInductionOn generalizing n with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · refine ⟨n.factorial,by simpa using power_factorial n,?_⟩
      intro β _ s W x sz
      simp [freq,hit,UniformOrders.card,sz]
    let k := A.max' ne
    have mem : k ∈ A := max'_mem _ ne
    have kn := cap _ mem
    have top : ∀ i ∈ A.erase k,i < k := by
      intro i hi
      obtain ⟨neq,ha⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (le_max' _ i ha) neq
    obtain ⟨d,bd,div⟩ := ih _ (erase_ssubset mem) k (fun i hi => (top i hi).le)
    refine ⟨(n-k).factorial*d,?_,?_⟩
    · calc
        2^n = 2^(n-k)*2^k := by rw [← pow_add,Nat.sub_add_cancel kn]
        _ ≤ 2*(n-k).factorial*(2^((A.erase k).card+1)*d) :=
          Nat.mul_le_mul (power_factorial _) bd
        _ = _ := by rw [card_erase_add_one mem,pow_succ];ring
    intro β _ s W x sz
    have e := split_freq s W (kn.trans_eq sz.symm) top x
    rw [insert_erase mem,sz] at e
    rw [e]
    apply Finset.dvd_sum
    intro t ht
    rw [mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (div t W x (mem_powersetCard.mp ht).2) _)

end
end RecordGap

#print axioms RecordGap.power_factorial
#print axioms RecordGap.split_freq
#print axioms RecordGap.common

