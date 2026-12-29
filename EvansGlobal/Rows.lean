import GrovePoly
import ObserveGen

/-! In the original variables x and z, row k is exactly the histogram
of the lengths of k-subsets. We work over Q throughout. -/

open Finset Polynomial RootBranch
namespace Splits
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s t a b : Finset α} {W u v d : Lengths α}


def row (A : P) (k : ℕ) : K := ((A.comp (X+1)).coeff k).comp (X-1)

theorem row_add (A B : P) (k : ℕ) : row (A+B) k=row A k+row B k := by
  simp [row,add_comp,coeff_add]

theorem row_sub (A B : P) (k : ℕ) : row (A-B) k=row A k-row B k := by
  simp [row,sub_comp,coeff_sub]

theorem all_rows {A B : P} (h : ∀ k,row A k=row B k) : A=B := by
  have e : A.comp (X+1)=B.comp (X+1) := by
    apply Polynomial.ext
    intro k
    have z := congrArg (fun T : K => T.comp (X+1)) (h k)
    simpa [row,comp_assoc,sub_comp] using z
  have z := congrArg (fun T : P => T.comp (X-1)) e
  simpa [comp_assoc,add_comp] using z

omit [DecidableEq α] in
theorem gen_coeff (s : Finset α) (W : Lengths α) (k : ℕ) :
    ((gen s W).comp (X+1)).coeff k=∑ a ∈ s.powersetCard k, ((1:K)+X)^(W a) := by
  rw [gen,Polynomial.sum_comp,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [term,Z,mul_comp,C_comp,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,
    coeff_C_mul_X_pow]
  simp [eq_comm]

omit [DecidableEq α] in
theorem row_gen (s : Finset α) (W : Lengths α) (k : ℕ) :
    row (gen s W) k=∑ a ∈ s.powersetCard k, X^(W a) := by
  rw [row,gen_coeff,Polynomial.sum_comp]
  simp [pow_comp,add_comp]

omit [DecidableEq α] in
theorem row_high (s : Finset α) (W : Lengths α) {k : ℕ} (z : s.card < k) :
    row (gen s W) k=0 := by
  rw [row_gen,powersetCard_eq_empty.mpr z,sum_empty]

omit [DecidableEq α] in
theorem row_singletons (s : Finset α) (W : Lengths α) :
    row (gen s W) 1=∑ i ∈ s,X^(W {i}) := by
  rw [row_gen,powersetCard_one,sum_map]
  rfl

omit [DecidableEq α] in
theorem row_last (s : Finset α) (W : Lengths α) :
    row (gen s W) s.card=X^(W s) := by
  simp [row_gen]

def profile (s : Finset α) (d : Lengths α) : K :=
  ∑ i ∈ s,X^(root s d {i})

theorem row_F (s : Finset α) (d : Lengths α) : row (F s d) 1=profile s d := row_singletons _ _

theorem row_F0 (s : Finset α) (d : Lengths α) : row (F s d) 0=1 := by
  simp [F,row_gen,root_empty]

theorem row_prod2 (A B : P) (x : row A 0=0) (y : row B 0=0) :
    row (A*B) 2=row A 1*row B 1 := by
  unfold row at *
  rw [mul_comp,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (A.comp (X+1)).coeff i*(B.comp (X+1)).coeff j)]
  simp [sum_range_succ,add_comp,mul_comp,x,y]

theorem row_one_zero : row 1 0=1 := by simp [row]
theorem row_one_one : row 1 1=0 := by simp [row,coeff_one]

theorem row_nonempty2 {b : Finset β} {v : Lengths β} :
    row ((F a u-1)*(F b v-1)) 2=profile a u*profile b v := by
  rw [row_prod2 _ _ (by simp [row_sub,row_F0,row_one_zero])
    (by simp [row_sub,row_F0,row_one_zero])]
  simp [row_sub,row_F,row_one_one]

def count {ι : Type} (s : Finset ι) (h : ι → ℕ) (w : ℕ) : ℕ :=
  (s.filter fun i => h i=w).card

theorem histogram {ι : Type} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (∑ i ∈ s,(X:K)^(f i)).coeff k=(count s f k:ℚ) := by
  rw [finsetSum_coeff,count]
  simp only [coeff_X_pow,eq_comm (a:=k),← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem equal_probes {ι κ : Type} {r : Finset ι} {q : Finset κ}
    {m : ι → ℕ} {l : κ → ℕ} (e : (∑ i ∈ r,(X:K)^(m i))=∑ j ∈ q,(X:K)^(l j))
    (f : ℕ → ℝ) : (∑ i ∈ r, f (m i))=∑ j ∈ q, f (l j) := by
  classical
  let S := r.image m ∪ q.image l
  have a : Set.MapsTo m (↑r) (↑S) :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have b : Set.MapsTo l (↑q) (↑S) :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  rw [← sum_fiberwise_of_maps_to a,← sum_fiberwise_of_maps_to b]
  refine sum_congr rfl fun k _ => ?_
  have z := congrArg (fun t : K => t.coeff k) e
  rw [histogram,histogram] at z
  have c : count r m k=count q l k := Nat.cast_injective (R:=ℚ) z
  trans (count r m k:ℝ)*f k
  · rw [count,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  · rw [c,count,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]

end
end Splits

#print axioms Splits.row_add
#print axioms Splits.row_sub
#print axioms Splits.all_rows
#print axioms Splits.gen_coeff
#print axioms Splits.row_gen
#print axioms Splits.row_high
#print axioms Splits.row_singletons
#print axioms Splits.row_last
#print axioms Splits.row_F
#print axioms Splits.row_F0
#print axioms Splits.row_prod2
#print axioms Splits.row_one_zero
#print axioms Splits.row_one_one
#print axioms Splits.row_nonempty2
#print axioms Splits.histogram
#print axioms Splits.equal_probes

