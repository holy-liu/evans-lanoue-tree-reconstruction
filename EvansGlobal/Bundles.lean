import Retained

/-! Unweighted mixtures of retained subforests. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a l : ℕ}

theorem appearance {R : Type} [CommSemiring R] (s : Finset α) (j : ℕ) (f : α → R) :
    (∑ I ∈ s.powersetCard (j+1),∑ i ∈ I,f i)=
      ((s.card-1).choose j:R)*∑ i ∈ s,f i := by
  rw [← incident s j (fun _ i => f i),← reorder_erase s s j (fun i _ => f i),mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem hi]

def bundle (s : Finset α) (W d : Lengths α) (m j : ℕ) : Obs Record :=
  fun g => ∑ I ∈ (big s d m).powersetCard j,nu (retain s d m I) W g

def uSum (s : Finset α) (W d : Lengths α) (m j : ℕ) :=
  ∑ I ∈ (big s d m).powersetCard j,gen (retain s d m I) W

theorem bundle_single (s : Finset α) (W d : Lengths α) (m : ℕ) (g : Record → ℝ) :
    bundle s W d m 1 g=∑ A ∈ big s d m,nu (retain s d m {A}) W g := by
  rw [bundle,powersetCard_one,sum_map];rfl

theorem uSum_single (s : Finset α) (W d : Lengths α) (m : ℕ) :
    uSum s W d m 1=∑ A ∈ big s d m,gen (retain s d m {A}) W := by
  rw [uSum,powersetCard_one,sum_map];rfl

theorem bundle_full (s : Finset α) (W d : Lengths α) (m : ℕ) :
    bundle s W d m (big s d m).card=nu s W := by
  funext g
  rw [bundle,powersetCard_self,sum_singleton,retain_all]

theorem Plot.bundle_gen (p : Plot s W d m) (j : ℕ) (f : Probe) :
    bundle s W d m j (genTest ((base s d m).card+j*m) f)=f (uSum s W d m j) := by
  rw [bundle,uSum,map_sum]
  refine sum_congr rfl fun I hi => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hi
  rw [← gen_obs,p.keep_card sub,k]

theorem equal_sum (p : Plot s W d m) (q : Plot t V r m) (c : (base s d m).card=(base t r m).card)
    (h : bundle s W d m j=bundle t V r m j) : uSum s W d m j=uSum t V r m j := by
  apply probes
  intro f
  rw [← p.bundle_gen,← q.bundle_gen,c,h]

def Flat (s : Finset α) (d : Lengths α) (m a : ℕ) :=
  ∀ C ∈ big s d m,d C=a

structure UniformEnds (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a : ℕ) : Prop extends EvenEnds s W d t V r m l where
  left_flat : Flat s d m a
  right_flat : Flat t r m a

omit [DecidableEq α] in
theorem Flat.mass (x : Flat s d m a) (h : (big s d m).Nonempty) : 0<a := by
  obtain ⟨C,hc⟩ := h
  rw [← x C hc]
  exact (mem_big.mp hc).2.1

theorem Flat.survive (x : Flat s d m a) (le : j≤(big s d m).card)
    (W : Lengths α) (g : Record → ℝ) :
    ensemble s W (big s d m) (stems d) ((big s d m).card-j) g=
      (a:ℝ)^((big s d m).card-j)*bundle s W d m j g := by
  rw [ensemble_stems,complements _ _ le,bundle,mul_sum]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hI
  rw [uniform_cost (fun C hC => x C (mem_sdiff.mp hC).1 :
    ∀ C ∈ big s d m\I,d C=a),card_sdiff_of_subset sub,k,Nat.cast_pow]
  rfl

theorem UniformEnds.bundle_eq (k : UniformEnds s W d t V r m l a)
    (le : j≤(big s d m).card) (lt : m<(base s d m).card+j*m) :
    bundle s W d m j=bundle t V r m j := by
  have x := k.p.base_total
  have y := k.p.many
  have r0 : m+((big s d m).card-j)*m<s.card := by rw [Nat.sub_mul];omega
  have h := k.p.all_eq k.q.toPlot k.p.pos k.size k.equal _ r0
  have z := k.left_flat.mass k.p.seen
  funext g
  have e := congrFun h g
  rw [k.left_flat.survive le,k.card,k.right_flat.survive (le.trans_eq k.card)] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast z.ne' : (a:ℝ)≠0)) e

end
end Splits

#print axioms Splits.appearance
#print axioms Splits.bundle_single
#print axioms Splits.uSum_single
#print axioms Splits.bundle_full
#print axioms Splits.Plot.bundle_gen
#print axioms Splits.equal_sum
#print axioms Splits.Flat.mass
#print axioms Splits.Flat.survive
#print axioms Splits.UniformEnds.bundle_eq

