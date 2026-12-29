import MarkClasses
import MarkEvaluation
import Smaller

/-! With a mark of multiplicity at least two, a signed deletion
isolates the ordinary law of the entire class. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

variable {f : Label} {v₀ : ℚ}

def color (s : Finset α) (d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :=
  (big s d m).filter fun A => f (deep d M A)=v

theorem color_sub (s : Finset α) (d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :
    color s d m M f v ⊆ big s d m := filter_subset _ _

theorem Highest.colors (k : Highest s W d t V r m l a M) (f : Label) (v : ℚ) :
    (color s d m M f v).card=(color t r m M f v).card :=
  k.same_marks (fun B => f B=v)

theorem Highest.signed (k : Highest s W d t V r m l a M)
    (f : Label) (v : ℚ) (j : ℕ) (le : j+2≤(big s d m).card) :
    ensemble s W (big s d m) (labelWeight d M f v) j=
    ensemble t V (big t r m) (labelWeight r M f v) j := by
  refine match_ensemble k.p.toPlot k.q.toPlot k.size k.equal (Finset.Subset.refl _)
    (Finset.Subset.refl _) (k.x.signed_steps k.lc k.left_flat f v)
    (k.y.signed_steps k.rc k.right_flat f v) _ ?_
  have g := Nat.mul_le_mul_right m le
  rw [add_mul,← k.x.size] at g
  have := k.p.pos
  omega

theorem select_class (s : Finset α) (W : Lengths α) (I : Finset (Finset α))
    (w : Finset α → ℝ) (L : Finset (Finset α)) (h : L ⊆ I)
    (z : ∀ A ∈ I,w A=0 ↔ A∈L) (g : Record → ℝ) :
    ensemble s W I w (I.card-L.card) g=(∏ A ∈ I\L,w A)*nu (rest s (I\L)) W g := by
  rw [ensemble,complements _ _ (card_le_card h)]
  rw [sum_eq_single_of_mem L (mem_powersetCard.mpr ⟨h,rfl⟩)]
  intro J hJ ne
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
  have miss : ¬L ⊆ J := fun l => ne (eq_of_subset_of_card_le l sz.le).symm
  obtain ⟨A,ha,x⟩ := not_subset.mp miss
  rw [prod_eq_zero (mem_sdiff.mpr ⟨h ha,x⟩) ((z _ (h ha)).mpr ha),zero_mul]

theorem label_zero (h : A ∈ big s d m) :
    labelWeight d M f v₀ A=0 ↔ A ∈ color s d m M f v₀ := by
  rw [labelWeight,color,mem_filter,and_iff_right h,Rat.cast_eq_zero,sub_eq_zero,eq_comm]

theorem signed_class (s : Finset α) (W d : Lengths α) (m M : ℕ) (f : Label) (v : ℚ) :
    ∃ x : ℝ,x≠0 ∧ ∀ g,ensemble s W (big s d m) (labelWeight d M f v)
      ((big s d m).card-(color s d m M f v).card) g=x*nu (retain s d m (color s d m M f v)) W g := by
  refine ⟨_,?_,select_class s W _ _ _ (color_sub s d m M f v) (fun _ h => label_zero h)⟩
  exact prod_ne_zero_iff.mpr fun A h => mt (label_zero (mem_sdiff.mp h).1).mp (mem_sdiff.mp h).2

theorem Highest.class_law (k : Highest s W d t V r m l a M)
    (le : 2≤(color s d m M f v₀).card) :
    nu (retain s d m (color s d m M f v₀)) W=nu (retain t r m (color t r m M f v₀)) V := by
  have z := card_le_card (color_sub s d m M f v₀)
  have h := k.signed f v₀ ((big s d m).card-(color s d m M f v₀).card) (by omega)
  obtain ⟨x,hx,X⟩ := signed_class s W d m M f v₀
  obtain ⟨y,_,Y⟩ := signed_class t V r m M f v₀
  have e (g : Record → ℝ) : x*nu (retain s d m (color s d m M f v₀)) W g=
      y*nu (retain t r m (color t r m M f v₀)) V g := by
    rw [← X,← Y,h,k.card,k.colors]
  have u := e (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at u
  subst y
  exact funext fun g => mul_left_cancel₀ hx (e g)

theorem Highest.part_class [Nonempty α] [Nonempty β]
    (k : Highest s W d t V r m l a M)
    (lo : 2≤(color s d m M f v₀).card) (hi : (color s d m M f v₀).card<(big s d m).card)
    (ih : ∀ n,2≤n → n<s.card → Recover n) :
    F s d=F t r :=
  k.smaller (color_sub _ _ _ _ _ _) (color_sub _ _ _ _ _ _) (k.colors f v₀)
    lo hi (k.class_law lo) ih

end
end Splits

#print axioms Splits.color_sub
#print axioms Splits.Highest.colors
#print axioms Splits.Highest.signed
#print axioms Splits.select_class
#print axioms Splits.label_zero
#print axioms Splits.signed_class
#print axioms Splits.Highest.class_law
#print axioms Splits.Highest.part_class

