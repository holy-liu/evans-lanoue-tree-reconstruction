import Mathlib.Algebra.Polynomial.Roots
import DeepGain

/-! A rational evaluation separating a finite list of polynomials.
The associated signed deletion is a real linear combination of
two probes, and can be iterated on an arbitrary retained mixture. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

abbrev Label := P →+* ℚ

theorem nonvanishing {R : Type} [CommRing R] [IsDomain R] [Infinite R]
    {f : R[X]} (h : f≠0) : ∃ y,f.eval y≠0 := by
  by_contra! q
  exact h (Polynomial.zero_of_eval_zero _ q)

theorem separate_marks (S : Finset P) :
    ∃ f : Label, Set.InjOn f (↑S) := by
  classical
  let T := (S.product S).filter fun e => e.1≠e.2
  let y : P := ∏ e ∈ T,(e.1-e.2)
  have n : y≠0 := prod_ne_zero_iff.mpr fun _ h => sub_ne_zero.mpr (mem_filter.mp h).2
  obtain ⟨r,e⟩ := nonvanishing n
  obtain ⟨w,t⟩ := nonvanishing e
  let f : Label := (evalRingHom w).comp (evalRingHom r)
  have z : f y≠0 := t
  rw [show y=∏ e ∈ T,(e.1-e.2) by rfl,map_prod] at z
  refine ⟨f,?_⟩
  intro u hu v hv h
  by_contra l
  have j : (u,v) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,l⟩
  exact prod_ne_zero_iff.mp z _ j (by rw [map_sub,h,sub_self])

def labelProbe (f : Label) : Probe :=
  (Rat.castHom ℝ).toAddMonoidHom.comp f.toAddMonoidHom

def labelOp (m M a : ℕ) (f : Label) (v : ℚ) : Operator :=
  fun n g => ((v:ℝ)/(a:ℝ)) • removeOp m n g-pivotTest m M (labelProbe f) n g

def labelWeight (d : Lengths α) (M : ℕ) (f : Label) (v : ℚ) (A : Finset α) : ℝ :=
  ↑(v-f (deep d M A))

theorem Crown.signed_steps (p : Crown s W d m) (h : Ceiling s d M) (g : Flat s d m a)
    (f : Label) (v : ℚ) : Steps s W m (big s d m) (labelWeight d M f v) (labelOp m M a f v) := by
  intro J sub n w
  change asLinear (rest s J) W (((v:ℝ)/(a:ℝ)) • removeOp m (rest s J).card w-
    pivotTest m M (labelProbe f) (rest s J).card w)=_
  rw [map_sub,map_smul]
  change (v:ℝ)/(a:ℝ)*nu (rest s J) W (removeOp m (rest s J).card w)-
    nu (rest s J) W (pivotTest m M (labelProbe f) (rest s J).card w)=_
  rw [p.steps p.pos J sub n w,p.mark_steps h (labelProbe f) J sub n w,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun C hc => ?_
  have e := (mem_sdiff.mp hc).1
  have t := g C e
  have z : (a:ℝ)≠0 := by rw [← t];exact_mod_cast (mem_big.mp e).2.1.ne'
  rw [stems,t,← mul_assoc,div_mul_cancel₀ _ z,labelWeight,Rat.cast_sub,sub_mul]
  rfl

end
end Splits

#print axioms Splits.nonvanishing
#print axioms Splits.separate_marks
#print axioms Splits.Crown.signed_steps

