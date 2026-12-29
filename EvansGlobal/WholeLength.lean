import Centered

/-! For a common whole length the ordinary arm span reveals the
stem, so a cut can be reweighted by any function of the stem. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def Level (s : Finset α) (W d : Lengths α) (m l : ℕ) :=
  ∀ C ∈ big s d m,whole W d C=l

structure EvenEnds (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l : ℕ) : Prop extends Comparison s W d t V r m where
  left : Level s W d m l
  right : Level t V r m l

def byStem (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => d C=a

variable {a b l : ℕ}

omit [DecidableEq α] in
theorem byStem_sub (s : Finset α) (d : Lengths α) (m a : ℕ) :
    byStem s d m a ⊆ big s d m := filter_subset _ _

omit [DecidableEq α] in
theorem Level.stem (e : Level s W d m l) (h : C ∈ big s d m) : d C=l-W C := by
  rw [← e C h,whole,Nat.add_sub_cancel_left]

theorem EvenEnds.flip (k : EvenEnds s W d t V r m l) : EvenEnds t V r s W d m l :=
  ⟨k.toComparison.flip,k.right,k.left⟩

theorem Centered.reweight (p : Centered s W d m) (z : Level s W d m l)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (armTest s.card m (fun w => f (l-w)/((l-w:ℕ):ℝ)) g)=
      ∑ C ∈ big s d m,f (d C)*nu C W g := by
  rw [p.arm p.pos p.many]
  refine sum_congr rfl fun C hc => ?_
  have h : (d C:ℝ)≠0 := by exact_mod_cast (mem_big.mp hc).2.1.ne'
  rw [← z.stem hc,mul_div_cancel₀ _ h]

theorem EvenEnds.observed (k : EvenEnds s W d t V r m l) (f : ℕ → ℝ) (g : Record → ℝ) :
    (∑ C ∈ big s d m,f (d C)*nu C W g)=∑ C ∈ big t r m,f (r C)*nu C V g := by
  rw [← k.p.reweight k.left,← k.q.reweight k.right,k.size,k.equal]

theorem EvenEnds.card (k : EvenEnds s W d t V r m l) : (big s d m).card=(big t r m).card := by
  have e := k.observed (fun _ => 1) (fun _ => 1)
  simpa [nu_mass] using e

theorem EvenEnds.each (k : EvenEnds s W d t V r m l) (a : ℕ) (g : Record → ℝ) :
    (∑ C ∈ byStem s d m a,nu C W g)=∑ C ∈ byStem t r m a,nu C V g := by
  simpa [byStem,sum_filter,checkAt,ite_mul] using k.observed (checkAt a) g

theorem EvenEnds.freq (k : EvenEnds s W d t V r m l) (a : ℕ) :
    (byStem s d m a).card=(byStem t r m a).card := by
  simpa [nu_mass] using k.each a (fun _ => 1)

theorem EvenEnds.all_gen (k : EvenEnds s W d t V r m l) :
    (∑ C ∈ big s d m,gen C W)=∑ C ∈ big t r m,gen C V := by
  apply probes
  intro f
  have e := k.observed (fun _ => 1) (genTest m f)
  simp only [one_mul] at e
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp hT).2.2]
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp hT).2.2]

theorem EvenEnds.gen_each (k : EvenEnds s W d t V r m l) (a : ℕ) :
    (∑ C ∈ byStem s d m a,gen C W)=∑ C ∈ byStem t r m a,gen C V := by
  apply probes
  intro f
  have e := k.each a (genTest m f)
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp (mem_filter.mp hT).1).2.2]
  · refine sum_congr rfl fun T hT => ?_
    rw [← gen_obs,(mem_big.mp (mem_filter.mp hT).1).2.2]

theorem EvenEnds.cost_eq (k : EvenEnds s W d t V r m l) (j : ℕ)
    (n : m+j*m<s.card) :
    weightAt (big s d m) d j=weightAt (big t r m) r j :=
  weight_eq (k.p.all_eq k.q.toPlot k.p.pos k.size k.equal j n)


end
end Splits

#print axioms Splits.byStem_sub
#print axioms Splits.Level.stem
#print axioms Splits.EvenEnds.flip
#print axioms Splits.Centered.reweight
#print axioms Splits.EvenEnds.observed
#print axioms Splits.EvenEnds.card
#print axioms Splits.EvenEnds.each
#print axioms Splits.EvenEnds.freq
#print axioms Splits.EvenEnds.all_gen
#print axioms Splits.EvenEnds.gen_each
#print axioms Splits.EvenEnds.cost_eq

