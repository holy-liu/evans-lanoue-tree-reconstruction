import GainChain
import MarkPosition

/-! Formula (11) from permutation records. The roles of the forward prefix
and the reverse losses are explicit. The test f of one gain need not be linear.
The second argument g can inspect the entire retained prefix, including its order. -/
open Finset FirstCut UniformOrders GainChain
namespace DepthCut
noncomputable section
variable {α ι : Type} [DecidableEq α]

def mark (n j : ℕ) (f : ℝ → ℝ) (r : Record) : ℝ :=
  ∑ k ∈ range (n-j), MarkPosition.coeff (n-j) k * f (r (j+(k+1))-r (j+k))

def branch (s t : Finset α) (W : Finset α → ℝ) (w : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ v ∈ s \ t, (f (W (insert v t)-W t) - f (W (insert v t)-W t-w))

theorem fixed {s t : Finset α} {W : Finset α → ℝ} {I : Finset ι}
    {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (st : t ⊆ s) (tn : t.Nonempty) (big : 2 ≤ (s \ t).card)
    {u : List α} (hu : u ∈ orders t) (f : ℝ → ℝ) :
    ∑ v ∈ orders (s \ t), mark s.card t.card f (trace W (u++v)) =
      ((s.card-t.card-1).factorial:ℝ) * branch s t W (boundary s t I C w) f := by
  let F := fun A B : Finset α => f (W (t ∪ B) - W (t ∪ A))
  have e := MarkPosition.position (s \ t) F
  rw [card_sdiff_of_subset st] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine sum_congr rfl fun v _ => ?_
    unfold mark
    refine sum_congr rfl fun k _ => ?_
    dsimp only [F]
    rw [← len hu,extend,extend,(mem.mp hu).2]
  · apply congrArg ((↑(s.card-t.card-1).factorial : ℝ) * ·)
    refine sum_congr rfl fun v hv => ?_
    have h := contrast fit lam st tn big hv f
    simp only [F,union_insert,gain] at h ⊢
    exact h

def selected (s : Finset α) (W : Finset α → ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (j : ℕ)
    (f : ℝ → ℝ) (g : ℝ → Record → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, branch s t W (boundary s t I C w) f * raw t W (g (W s))

def tagged (n j : ℕ) (f : ℝ → ℝ) (g : ℝ → Record → ℝ) (r : Record) :=
  mark n j f r * g (r n) (cutRecord j r)

theorem selector {s : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (fit : Fits s W (W s) I C w) (lam : Compatible s I C)
    (j : ℕ) (hj : 0<j) (js : j+2 ≤ s.card)
    (f : ℝ → ℝ) (g : ℝ → Record → ℝ) :
    raw s W (tagged s.card j f g) =
     ((s.card-j-1).factorial:ℝ)*selected s W I C w j f g := by
  unfold selected raw
  rw [split_sum s j (by omega),mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,eq⟩ := mem_powersetCard.mp ht
  have tn := Finset.card_pos.mp (show 0<t.card by omega)
  have big : 2 ≤ (s \ t).card := by rw [card_sdiff_of_subset st]; omega
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have p := fixed fit lam st tn big hu f
  rw [eq] at p
  rw [← p,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  have q : cutRecord j (trace W (u++v)) = trace W u := by
    rw [← eq,← len hu,trunc]
  rw [tagged,z,q]

theorem transfer {β κ : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {W : Finset α → ℝ} {V : Finset β → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    {J : Finset κ} {D : κ → Finset β} {u : κ → ℝ}
    (p : Fits s W (W s) I C w) (q : Fits t V (V t) J D u)
    (ps : Compatible s I C) (qt : Compatible t J D)
    (n : s.card = t.card) (same : raw s W = raw t V)
    (j : ℕ) (hj : 0<j) (js : j+2 ≤ s.card) :
    selected s W I C w j = selected t V J D u j := by
  funext f g
  have a := selector p ps j hj js f g
  rw [same,n,selector q qt j hj (by omega) f g] at a
  have ne : ((t.card-j-1).factorial:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (t.card-j-1))
  exact (mul_left_cancel₀ ne a).symm

theorem off_split (s t : Finset α) (W : Finset α → ℝ) (f : ℝ → ℝ) :
    branch s t W 0 f=0 := by simp [branch]

theorem mark_factor (s t : Finset α) (W : Finset α → ℝ) (f : ℝ → ℝ)
    (w : ℝ) (mult : ∀ x, f (x+w) = f x * f w) :
    branch s t W w f = (f w - 1) * ∑ v ∈ s \ t, f (W (insert v t)-W t-w) := by
  unfold branch
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have e := mult (W (insert v t) - W t - w)
  rw [sub_add_cancel] at e
  rw [e]
  ring

end
end DepthCut

#print axioms DepthCut.fixed
#print axioms DepthCut.selector
#print axioms DepthCut.transfer
#print axioms DepthCut.off_split
#print axioms DepthCut.mark_factor

