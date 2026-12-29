import Plot

/-! Selecting a largest arm by its ordinary span or by its whole
rooted length. The latter selection retains the ordinary exterior law. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def whole (W d : Lengths α) (C : Finset α) := W C+d C

theorem Plot.top_mass (p : Plot s W d m) (x : C ∈ big s d m) :
    massRoot C d=whole W d C :=
  (p.lay.below (mem_big.mp x).1 (mem_big.mp x).2.1).stem_total

theorem Plot.lose (p : Plot s W d m) (i : m+m<s.card) (x : C ∈ big s d m) :
    W s=W (s\C)+whole W d C := by
  obtain ⟨sub,_,e⟩ := mem_big.mp x
  have z := p.lay.root_whole_left (p.to_arms x) (Finset.Subset.refl _)
  rw [union_sdiff_of_subset sub,← p.large (Finset.Subset.refl _) (by omega),
    ← p.grove.root_remainder (p.to_arms x) (Finset.Subset.refl _),
    ← p.large sdiff_subset (by rw [card_sdiff_of_subset sub,e];omega),add_comm] at z
  exact z

theorem nu_value (s : Finset α) (W : Lengths α) (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (fun r => f ⌊r s.card⌋₊*g r)=f (W s)*nu s W g := by
  rw [nu_full s W (fun c r => f ⌊c⌋₊*g r),Nat.floor_natCast]
  exact map_smul (asLinear s W) (f (W s)) g

def armTest (n m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  cutTest n m (fun _ r => f ⌊r m⌋₊*g r)

def removeTest (n m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  cutTest n (n-m) (fun l r => f (⌊l⌋₊-⌊r (n-m)⌋₊)*g r)

theorem Plot.arm (p : Plot s W d m) (pos : 0<m) (n : m+m<s.card)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (armTest s.card m f g)=
      ∑ C ∈ big s d m,(d C:ℝ)*f (W C)*nu C W g := by
  obtain ⟨u,q⟩ := p.valid
  rw [armTest,q.select m pos (by omega),mix,sum_big s u m _ (by intro C _ _ z;simp [z]),
    p.sides q pos n]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨sub,_,c⟩ := mem_big.mp hC
  rw [p.stable q sub (by omega) (by rw [card_sdiff_of_subset sub];omega)]
  have l := nu_value C W f g
  rw [c] at l
  rw [l,mul_assoc]

theorem Plot.remove (p : Plot s W d m) (pos : 0<m) (n : m+m<s.card)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    nu s W (removeTest s.card m f g)=
      ∑ C ∈ big s d m,(d C:ℝ)*f (whole W d C)*nu (s\C) W g := by
  obtain ⟨u,q⟩ := p.valid
  rw [removeTest,q.tagged _ (by omega) (by omega),mix,
    q.opposite_sum rfl (by omega) _ (by intro C _ _ z;simp [z]),p.sides q pos n]
  refine sum_congr rfl fun C hC => ?_
  have k := p.lose n hC
  obtain ⟨sub,_,c⟩ := mem_big.mp hC
  rw [q.complement sub,p.stable q sub (by omega) (by rw [card_sdiff_of_subset sub];omega),
      Nat.floor_natCast]
  have l := nu_value (s\C) W (fun v => f (W s-v)) g
  rw [card_sdiff_of_subset sub,c] at l
  rw [l,show W s-W (s\C)=whole W d C by omega,mul_assoc]

def ends (s : Finset α) (W d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => whole W d C=a

def starts (s : Finset α) (W d : Lengths α) (m a : ℕ) :=
  (big s d m).filter fun C => W C=a

def checkAt (a : ℕ) (k : ℕ) : ℝ := if k=a then 1 else 0

variable {a : ℕ}

theorem Plot.by_end (p : Plot s W d m) (pos : 0<m) (n : m+m<s.card) (a : ℕ)
    (g : Record → ℝ) :
    nu s W (removeTest s.card m (checkAt a) g)=
      ∑ C ∈ ends s W d m a,(d C:ℝ)*nu (s\C) W g := by
  rw [p.remove pos n,ends,sum_filter]
  simp [checkAt,ite_mul,mul_ite]

theorem Plot.by_start (p : Plot s W d m) (pos : 0<m) (n : m+m<s.card) (a : ℕ)
    (g : Record → ℝ) :
    nu s W (armTest s.card m (checkAt a) g)=
      ∑ C ∈ starts s W d m a,(d C:ℝ)*nu C W g := by
  rw [p.arm pos n,starts,sum_filter]
  simp [checkAt,ite_mul,mul_ite]

theorem Plot.by_all (p : Plot s W d m) (pos : 0<m) (n : m+m<s.card) (g : Record → ℝ) :
    nu s W (removeTest s.card m (fun _ => 1) g)=
      ∑ C ∈ big s d m,(d C:ℝ)*nu (s\C) W g := by
  simpa only [mul_one] using p.remove pos n (fun _ => 1) g


end
end Splits

#print axioms Splits.Plot.top_mass
#print axioms Splits.Plot.lose
#print axioms Splits.nu_value
#print axioms Splits.Plot.arm
#print axioms Splits.Plot.remove
#print axioms Splits.Plot.by_end
#print axioms Splits.Plot.by_start
#print axioms Splits.Plot.by_all

