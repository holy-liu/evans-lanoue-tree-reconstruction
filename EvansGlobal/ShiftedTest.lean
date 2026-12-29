import Survivors

/-! Observing the full product of shifted factors directly from a
law, using linear operations only. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

def survivorsTest (k m a j : ℕ) (f : Probe) : Record → ℝ :=
  if j=k then (fun _ => f 1)
  else if j+1=k then (oneMass k a)⁻¹ • cutTest (k*m) m (fun _ => genTest m f)
  else ((j.factorial:ℝ)*(a^j:ℕ))⁻¹ •
    iterateOp (k*m) m (removeOp m) j (genTest (k*m-j*m) f)

theorem Crown.interior_sum (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (_le : 2≤k) (lt : j+1<k) (f : Probe) :
    nu s W (iterateOp (k*m) m (removeOp m) j (genTest (k*m-j*m) f))=
      ((j.factorial:ℝ)*(a^j:ℕ))*f (removalSum s W d m j) := by
  have c := p.size
  rw [eq] at c
  have u : m+j*m<s.card := by
    rw [c,add_comm,← Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right lt p.pos
  rw [← c,p.iterate (Finset.Subset.refl _) (p.steps p.pos) j u,
    p.toPlot.ordinary (Finset.Subset.refl _),z.named_sum,probe_smul,mul_assoc]

theorem Crown.observe_sum (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤k) (lt : j≤k) (f : Probe) :
    nu s W (survivorsTest k m a j f)=f (removalSum s W d m j) := by
  have ne := card_pos.mp (by omega : 0<(big s d m).card)
  have pos := z.mass ne
  rw [survivorsTest]
  split
  · next h =>
      rw [h,← eq,p.no_survivor,nu_const]
  · split
    · next h =>
        have n : oneMass k a≠0 := by
          unfold oneMass
          split <;> positivity
        have x := p.one_cut_total z eq le (genTest m f)
        have t : j=(big s d m).card-1 := by omega
        rw [t,p.pure_survivor ne,map_sum]
        change asLinear s W ((oneMass k a)⁻¹ • _)=_
        rw [map_smul]
        change (oneMass k a)⁻¹*nu s W _=_
        rw [x,inv_mul_cancel_left₀ n]
        exact sum_congr rfl fun C hC => by rw [← gen_obs,(mem_big.mp hC).2.2]
    · have n : (j.factorial:ℝ)*(a^j:ℕ)≠0 :=
        mul_ne_zero (fact_ne _) (by exact_mod_cast (pow_ne_zero j pos.ne'))
      change asLinear s W ((((j.factorial:ℝ)*(a^j:ℕ))⁻¹) • _)=_
      rw [map_smul]
      change ((j.factorial:ℝ)*(a^j:ℕ))⁻¹*nu s W _=_
      rw [p.interior_sum z eq le (by omega : j+1<k),inv_mul_cancel_left₀ n]

def shiftedTest (k m a : ℕ) (f : Probe) : Record → ℝ :=
  ∑ j ∈ range (k+1),(-1:ℝ)^j • survivorsTest k m a j f

theorem neg_probe (f : Probe) (A : P) (j : ℕ) : f ((-1:P)^j*A)=(-1:ℝ)^j*f A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    have u : (-1:P)*((-1:P)^j*A)=-((-1:P)^j*A) := by ring
    rw [u,map_neg,ih]
    ring

theorem Crown.observe_shift (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤k) (f : Probe) :
    nu s W (shiftedTest k m a f)=f (shifted d (big s d m)) := by
  rw [p.alternating (by omega),eq,map_sum]
  change asLinear s W (∑ j ∈ range (k+1),(-1:ℝ)^j • survivorsTest k m a j f)=_
  rw [map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [neg_probe,map_smul]
  exact congrArg ((-1:ℝ)^j * ·) (p.observe_sum z eq le (Nat.le_of_lt_succ (mem_range.mp hj)) f)

end
end Splits

#print axioms Splits.Crown.interior_sum
#print axioms Splits.Crown.observe_sum
#print axioms Splits.neg_probe
#print axioms Splits.Crown.observe_shift

