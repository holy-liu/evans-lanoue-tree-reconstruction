import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-!
Equation (9) modulo a fixed prime factor. No factorization algorithm or
irreducibility of the whole arm is assumed. A single removal order per
multiplicity suffices. The argument uses all surviving subsets of that order.
-/
open Finset
namespace MarkCarriers
noncomputable section
open Classical
variable {I R : Type} [CommRing R]

def carriers (s : Finset I) (a : I → R) (q : R) : Finset I :=
  s.filter (fun i => q ∣ a i)

variable [DecidableEq I]

def term (s t : Finset I) (a g : I → R) (v : R) : R :=
  (∏ i ∈ t, (v - g i)) * ∏ i ∈ s \ t, a i

def marked (s : Finset I) (k : ℕ) (a g : I → R) (v : R) : R :=
  ∑ t ∈ s.powersetCard k, term s t a g v

omit [DecidableEq I] in
@[simp] theorem member {s : Finset I} {a : I → R} {q : R} {i : I} :
    i ∈ carriers s a q ↔ i ∈ s ∧ q ∣ a i := by
  simp [carriers]

theorem other_terms {s t : Finset I} {a : I → R} {q : R} (g : I → R) (v : R)
    (tmem : t ∈ s.powersetCard (carriers s a q).card)
    (ne : t ≠ carriers s a q) : q ∣ term s t a g v := by
  have miss : ¬carriers s a q ⊆ t := by
    intro h
    exact ne (eq_of_subset_of_card_le h (mem_powersetCard.mp tmem).2.le).symm
  obtain ⟨i,hi,nt⟩ := not_subset.mp miss
  obtain ⟨hs,dv⟩ := member.mp hi
  have h := dvd_prod_of_mem a (mem_sdiff.mpr ⟨hs,nt⟩)
  exact dvd_mul_of_dvd_right (dvd_trans dv h) _

theorem isolate (s : Finset I) (a g : I → R) (q v : R) :
    q ∣ marked s (carriers s a q).card a g v ↔ q ∣ term s (carriers s a q) a g v := by
  let c := carriers s a q
  have mc : c ∈ s.powersetCard c.card := mem_powersetCard.mpr
    ⟨filter_subset _ _,rfl⟩
  have dv : q ∣ ∑ t ∈ (s.powersetCard c.card).erase c, term s t a g v := by
    apply Finset.dvd_sum
    intro t mt
    exact other_terms g v (mem_erase.mp mt).2 (mem_erase.mp mt).1
  unfold marked
  rw [← Finset.sum_erase_add _ _ mc]
  exact dvd_add_right dv

theorem read (s : Finset I) (a g : I → R) (q : R) (p : Prime q)
    (diff : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬ q ∣ (g i-g j))
    (i : I) (hi : i ∈ s) :
    q ∣ marked s (carriers s a q).card a g (g i) ↔ q ∣ a i := by
  rw [isolate,term]
  constructor
  · intro h
    rcases p.dvd_or_dvd h with d|d
    · obtain ⟨j,hj,e⟩ := (p.dvd_finsetProd_iff _).mp d
      obtain ⟨js,jq⟩ := member.mp hj
      by_cases ij : i=j
      · exact ij.symm ▸ jq
      exact (diff i hi j js ij e).elim
    · obtain ⟨j,hj,e⟩ := (p.dvd_finsetProd_iff _).mp d
      obtain ⟨m,n⟩ := mem_sdiff.mp hj
      exact (n (member.mpr ⟨m,e⟩)).elim
  · intro d
    have hc : i ∈ carriers s a q := member.mpr ⟨hi,d⟩
    rw [prod_eq_zero hc (by simp),zero_mul]
    exact dvd_zero _

theorem assign (s : Finset I) (a a' g : I → R) (q : R) (p : Prime q)
    (diff : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬ q ∣ (g i-g j))
    (count : (carriers s a q).card = (carriers s a' q).card)
    (known : ∀ i ∈ s, marked s (carriers s a q).card a g (g i) =
      marked s (carriers s a q).card a' g (g i)) :
    carriers s a q = carriers s a' q := by
  ext i
  rw [member,member]
  apply and_congr_right
  intro hi
  rw [← read s a g q p diff i hi,known i hi,count,read s a' g q p diff i hi]

/-- A unique complementary occurrence labels the missing arm of a
factor of multiplicity r-1. -/
theorem complementary (s : Finset I) (a a' g : I → R) (q u : R) (p : Prime u)
    (diff : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬ u ∣ (g i-g j))
    (once : (carriers s a u).card = 1)
    (once' : (carriers s a' u).card = 1)
    (known : ∀ i ∈ s, marked s 1 a g (g i) = marked s 1 a' g (g i))
    (comp : carriers s a q = s \ carriers s a u)
    (comp' : carriers s a' q = s \ carriers s a' u) :
    carriers s a q = carriers s a' q := by
  have h := assign s a a' g u p diff (once.trans once'.symm) (by rwa [once])
  rw [comp,comp',h]

end
end MarkCarriers
#print axioms MarkCarriers.member
#print axioms MarkCarriers.other_terms
#print axioms MarkCarriers.isolate
#print axioms MarkCarriers.read
#print axioms MarkCarriers.assign
#print axioms MarkCarriers.complementary

