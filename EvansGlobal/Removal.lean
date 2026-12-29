import Incidence
import ExposeArm

/-! Iterated selection of entire arms. Works for real weights, including
signed combinations of length and depth tests. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

abbrev Operator := ℕ → (Record → ℝ) → Record → ℝ

def Steps (s : Finset α) (W : Lengths α) (m : ℕ) (I : Finset (Finset α))
    (w : Finset α → ℝ) (f : Operator) :=
  ∀ J ⊆ I,m+m<(rest s J).card → ∀ g,nu (rest s J) W (f (rest s J).card g)=
    ∑ A ∈ I\J,w A*nu (rest s J\A) W g

def iterateOp (n m : ℕ) (f : Operator) : ℕ → (Record → ℝ) → Record → ℝ
  | 0,g => g
  | j+1,g => iterateOp n m f j (f (n-j*m) g)

def ensemble (s : Finset α) (W : Lengths α) (I : Finset (Finset α))
    (w : Finset α → ℝ) (j : ℕ) : Obs Record :=
  fun g => ∑ J ∈ I.powersetCard j,(∏ C ∈ J,w C)*nu (rest s J) W g

theorem Plot.iterate (p : Plot s W d m) (sub : I ⊆ big s d m)
    {w : Finset α → ℝ} {f : Operator} (step : Steps s W m I w f)
    (j : ℕ) (lt : m+j*m<s.card) (g : Record → ℝ) :
    nu s W (iterateOp s.card m f j g)=(j.factorial:ℝ)*ensemble s W I w j g := by
  induction j generalizing g with
  | zero => simp [iterateOp,ensemble]
  | succ j ih =>
    rw [Nat.succ_mul] at lt
    rw [iterateOp,ih (by omega)]
    have y := insert_count I j (fun J => (∏ C ∈ J,w C)*nu (rest s J) W g)
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(j+1:ℕ):ℝ),mul_assoc,ensemble,ensemble,← y]
    refine congrArg (_*·) (sum_congr rfl fun J hJ => ?_)
    obtain ⟨q,k⟩ := mem_powersetCard.mp hJ
    have n := p.left_size (q.trans sub)
    rw [k] at n
    rw [← n,step J q (by omega),mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert (mem_sdiff.mp hA).2,rest_insert]
    ring

theorem match_ensemble (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    {w : Finset α → ℝ} {w' : Finset β → ℝ} {f : Operator}
    (x : Steps s W m I w f) (y : Steps t V m I' w' f)
    (j : ℕ) (lt : m+j*m<s.card) :
    ensemble s W I w j=ensemble t V I' w' j := by
  funext g
  have h := p.iterate sub x j lt g
  rw [n,same,q.iterate sub' y j (lt.trans_eq n)] at h
  exact (mul_left_cancel₀ (fact_ne _) h).symm

def stems (d : Lengths α) (C : Finset α) : ℝ := d C

def removeOp (m : ℕ) : Operator := fun n => removeTest n m (fun _ => 1)
def endOp (m a : ℕ) : Operator := fun n => removeTest n m (checkAt a)

theorem Plot.steps (p : Plot s W d m) (pos : 0<m) :
    Steps s W m (big s d m) (stems d) (removeOp m) := by
  intro J sub lt g
  rw [removeOp,(p.on_rest sub).by_all pos lt,p.remaining sub]
  rfl

omit [DecidableEq α] in
theorem ends_sub (s : Finset α) (W d : Lengths α) (m a : ℕ) : ends s W d m a ⊆ big s d m :=
  filter_subset _ _

theorem Plot.class_steps (p : Plot s W d m) (pos : 0<m) (a : ℕ) :
    Steps s W m (ends s W d m a) (stems d) (endOp m a) := by
  intro J sub lt g
  have y := sub.trans (ends_sub _ _ _ _ _)
  rw [endOp,(p.on_rest y).by_end pos lt]
  have e : ends (rest s J) W d m a=ends s W d m a\J := by
    rw [ends,ends,p.remaining y]
    ext
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [e]
  rfl

theorem Plot.all_eq (p : Plot s W d m) (q : Plot t V r m) (pos : 0<m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (j : ℕ) (lt : m+j*m<s.card) :
    ensemble s W (big s d m) (stems d) j=ensemble t V (big t r m) (stems r) j :=
  match_ensemble p q n same (Finset.Subset.refl _) (Finset.Subset.refl _) (p.steps pos)
    (q.steps pos) j lt

theorem Plot.class_eq (p : Plot s W d m) (q : Plot t V r m) (pos : 0<m)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (a j : ℕ) (lt : m+j*m<s.card) :
    ensemble s W (ends s W d m a) (stems d) j=ensemble t V (ends t V r m a) (stems r) j :=
  match_ensemble p q n same (ends_sub _ _ _ _ _) (ends_sub _ _ _ _ _) (p.class_steps pos a)
    (q.class_steps pos a) j lt


end
end Splits

#print axioms Splits.Plot.iterate
#print axioms Splits.match_ensemble
#print axioms Splits.Plot.steps
#print axioms Splits.ends_sub
#print axioms Splits.Plot.class_steps
#print axioms Splits.Plot.all_eq
#print axioms Splits.Plot.class_eq

