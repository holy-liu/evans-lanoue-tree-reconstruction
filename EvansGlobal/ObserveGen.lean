import Average
import SubsetPoly

/-! A polynomial is determined by its real coefficient probes. This
lets us recover polynomials from laws, including sums in mixtures. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Polynomial RootBranch

abbrev Probe := P →+ ℝ

def probe (i j : ℕ) : Probe where
  toFun A := ((A.coeff i).coeff j : ℝ)
  map_zero' := by simp
  map_add' := by intros; simp [coeff_add]

theorem probes {A B : P} (e : ∀ f : Probe,f A=f B) : A=B := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  exact Rat.cast_injective (α:=ℝ) (e (probe i j))

def genTest (n : ℕ) (f : Probe) := all_test n (fun k w => f (term w k))

theorem gen_obs (s : Finset α) (W : Lengths α) (f : Probe) :
    nu s W (genTest s.card f)=f (gen s W) := by
  rw [genTest,nu_all,gen,map_sum]

theorem gen_eq (n : s.card=t.card) (z : nu s W=nu t V) : gen s W=gen t V := by
  apply probes
  intro f
  rw [← gen_obs,← gen_obs,n,z]

theorem gen_pair {a b : Finset α} {c e : Finset β}
    (m : ℕ) (na : a.card=m) (nb : b.card=m) (nc : c.card=m) (ne : e.card=m)
    (z : nu a W+nu b W=nu c V+nu e V) : gen a W+gen b W=gen c V+gen e V := by
  apply probes
  intro f
  rw [map_add,map_add,← gen_obs,← gen_obs,← gen_obs,← gen_obs,na,nb,nc,ne]
  exact congrFun z (genTest m f)

theorem probe_smul (f : Probe) (k : ℕ) (A : P) : f ((k:P)*A)=(k:ℝ)*f A := by
  rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul]

end
end Splits

#print axioms Splits.probes
#print axioms Splits.gen_obs
#print axioms Splits.gen_eq
#print axioms Splits.gen_pair
#print axioms Splits.probe_smul

