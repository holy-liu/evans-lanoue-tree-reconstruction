import Downward

/-! A finite difference on two retained arms isolates the law of
the residual forest. The second difference of the ordinary polynomial
is then a product with that same residual factor. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {l : ℕ}

def sampleBase (j l m : ℕ) (g : Record → ℝ) := cutTest (l+j*m) l (fun _ => g)

theorem Plot.one_base (p : Plot s W d m) (pos : 0<m)
    (size : (base s d m).card=l) (lp : 0<l) (ha : A ∈ big s d m) (g : Record → ℝ) :
    nu (retain s d m {A}) W (sampleBase 1 l m g)=
      (d (base s d m):ℝ)*nu (base s d m) W g+mix A W d l g+
      (d A:ℝ)*nu (base s d m) W g := by
  have i := singleton_subset_iff.mpr ha
  have h := p.keep_card i
  rw [size,card_singleton,one_mul] at h
  rw [sampleBase,one_mul,(p.keep_plot _).both_sides lp pos h,p.mix_down i lp,
    p.keep_big i,sum_singleton,sum_singleton,← size,mix_whole]
  have x := keep_rest i
  simp [rest,gather] at x
  rw [x]

theorem Plot.pair_base (p : Plot s W d m) (pos : 0<m)
    (size : (base s d m).card=l) (lp : 0<l) (sub : I ⊆ big s d m)
    (k : I.card=2) (g : Record → ℝ) :
    nu (retain s d m I) W (sampleBase 2 l m g)=
      (d (base s d m):ℝ)*nu (base s d m) W g+∑ A ∈ I,mix A W d l g := by
  have h := p.keep_card sub
  rw [size,k] at h
  have y : big (retain s d m I) d (2*m)=∅ := by
    apply eq_empty_of_forall_notMem
    intro C hc
    obtain ⟨a,b,c⟩ := mem_big.mp hc
    have := (p.keep_plot I).width a b
    omega
  rw [sampleBase,(p.keep_plot _).both_sides lp (by omega : 0<2*m) h,p.mix_down sub lp,
    y,sum_empty,add_zero,← size,mix_whole]

def baseWeight (s : Finset α) (d : Lengths α) (m : ℕ) (I : Finset (Finset α)) :=
  (d (base s d m):ℝ)+∑ A ∈ I,(d A:ℝ)

theorem Plot.base_cut (p : Plot s W d m) (pos : 0<m)
    (size : (base s d m).card=l) (lp : 0<l) (sub : I ⊆ big s d m)
    (k : I.card=2) (g : Record → ℝ) :
    (∑ A ∈ I,nu (retain s d m {A}) W (sampleBase 1 l m g))-
      nu (retain s d m I) W (sampleBase 2 l m g)=
      baseWeight s d m I*nu (base s d m) W g := by
  rw [p.pair_base pos size lp sub k]
  rw [sum_congr rfl (fun A h => p.one_base pos size lp (sub h) g)]
  rw [sum_add_distrib,sum_add_distrib,sum_const,k,nsmul_eq_mul,baseWeight,add_mul,sum_mul]
  push_cast
  ring

theorem baseWeight_pos (sub : I ⊆ big s d m) (k : I.card=2) : 0<baseWeight s d m I := by
  apply add_pos_of_nonneg_of_pos (by positivity : 0≤(d (base s d m):ℝ))
  refine sum_pos (fun A ha => ?_) (card_pos.mp (by omega))
  exact_mod_cast (mem_big.mp (sub ha)).2.1

def shifted (d : Lengths α) (I : Finset (Finset α)) := ∏ A ∈ I,(F A d-1)

theorem shifted_spec (sub : I ⊆ big s d m) :
    (shifted d I).map constantCoeff=(X^m-1)^I.card := by
  rw [shifted,Polynomial.map_prod,← prod_const]
  refine prod_congr rfl fun A ha => ?_
  rw [Polynomial.map_sub,Polynomial.map_one,F_spec,(mem_big.mp (sub ha)).2.2]

theorem Plot.base_difference (p : Plot s W d m) (sub : I ⊆ big s d m)
    (k : I.card=2) :
    gen (retain s d m I) W-(∑ A ∈ I,gen (retain s d m {A}) W)+gen (base s d m) W=
      F (base s d m) d*shifted d I := by
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp k
  have a := sub (mem_insert_self _ _)
  have b := sub (mem_insert_of_mem (mem_singleton_self _))
  rw [p.keep_two a b ne,sum_pair ne,p.keep_one a,p.keep_one b,shifted,prod_pair ne,
    pairModel,singleModel,singleModel]
  ring

theorem fixed_law {a b : ℝ} (z : 0<a)
    (h : ∀ w : Record → ℝ, a*nu s W w=b*nu t V w) : nu s W=nu t V := by
  have e := h (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at e
  subst b
  exact funext fun w => mul_left_cancel₀ z.ne' (h w)

end
end Splits

#print axioms Splits.Plot.one_base
#print axioms Splits.Plot.pair_base
#print axioms Splits.Plot.base_cut
#print axioms Splits.baseWeight_pos
#print axioms Splits.shifted_spec
#print axioms Splits.Plot.base_difference
#print axioms Splits.fixed_law

