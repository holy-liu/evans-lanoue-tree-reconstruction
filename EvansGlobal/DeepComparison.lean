import DeepGain
import DeepProducts

/-! Reconstruction of all elementary symmetric functions of the
deepest-start marks. The first comes from an increment, and the
others from starts at two or more leaves. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

structure Highest (s : Finset α) (W d : Lengths α) (t : Finset β) (V r : Lengths β)
    (m l a M : ℕ) : Prop extends Homogeneous s W d t V r m l a where
  lc : Ceiling s d M
  rc : Ceiling t r M

theorem Highest.turn (k : Highest s W d t V r m l a M) :
    Highest t V r s W d m l a M := ⟨k.toHomogeneous.turn,k.rc,k.lc⟩

def elem {R : Type} [CommSemiring R] (s : Finset α) (f : α → R) (j : ℕ) :=
  ∑ A ∈ s.powersetCard j,∏ i ∈ A,f i

theorem Crown.read_all (p : Crown s W d m) (h : Ceiling s d M)
    (le : 2≤j) (f : Probe) :
    bundle s W d m j (startTest (j*m) j M f)=f (elem (big s d m) (deep d M) j) := by
  rw [bundle,elem,map_sum]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨sub,x⟩ := mem_powersetCard.mp hI
  have q := p.portion sub
  have z := q.size
  rw [p.keep_big sub,x] at z
  have v : j≤(retain s d m I).card := z.symm ▸ Nat.le_mul_of_pos_right j p.pos
  rw [← z,q.read_many (p.below h sub) le v,p.keep_big sub,deepProducts,← x,
    powersetCard_self,sum_singleton,Finset.sdiff_self,prod_empty,mul_one]

theorem Highest.sum_deep (k : Highest s W d t V r m l a M) :
    (∑ A ∈ big s d m,deep d M A)=∑ A ∈ big t r m,deep r M A := by
  apply probes
  intro f
  have z := k.x.gain_pivot k.p.many k.lc f (fun _ => 1)
  rw [k.size,k.equal,k.y.gain_pivot k.q.many k.rc] at z
  simpa only [map_sum,nu_mass,mul_one] using z.symm

theorem Highest.full_marks (k : Highest s W d t V r m l a M)
    (j : ℕ) (h : j≤(big s d m).card) :
    elem (big s d m) (deep d M) j=elem (big t r m) (deep r M) j := by
  by_cases z : j=0
  · simp [z,elem]
  by_cases w : j=1
  · rw [w,elem,elem,powersetCard_one,powersetCard_one,sum_map,sum_map]
    simpa only [Function.Embedding.coeFn_mk,prod_singleton] using k.sum_deep
  have le : 2≤j := by omega
  have hm := Nat.mul_le_mul_right m le
  have c := k.p.pos
  have e := k.bundle_eq h (by omega)
  apply probes
  intro f
  rw [← k.x.read_all k.lc le,← k.y.read_all k.rc le,e]

theorem penultimate_deep {g : P} (z : I.Nonempty) (h : ∀ i ∈ I,deep d M i=g) :
    deepProducts d M I (I.card-1)=g^(I.card-1)*∑ A ∈ I,F A d := by
  rw [deepProducts,omit_one I z,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sdiff_erase hA,
    prod_congr rfl (fun i hi => h i (mem_of_mem_erase hi) :
      ∀ i ∈ I.erase A,deep d M i=g),prod_const,card_erase_of_mem hA]
  simp

theorem Highest.common_mark (k : Highest s W d t V r m l a M) {g : P} (nz : g≠0)
    (x : ∀ A ∈ big s d m,deep d M A=g) (y : ∀ A ∈ big t r m,deep r M A=g) :
    F s d=F t r := by
  apply k.by_sum
  apply mul_left_cancel₀ (pow_ne_zero ((big s d m).card-1) nz)
  apply probes
  intro f
  have w := k.three
  have len : (big s d m).card-1≤s.card := (Nat.sub_le _ _).trans
    ((Nat.le_mul_of_pos_right _ k.p.pos).trans_eq k.x.size.symm)
  have v : 2≤(big s d m).card-1 := by omega
  have h := k.x.read_many k.lc v len f
  rw [k.size,k.equal,k.y.read_many k.rc v (len.trans_eq k.size),
    penultimate_deep k.p.seen x,k.card,penultimate_deep k.q.seen y] at h
  rw [k.card]
  exact h.symm

end
end Splits

#print axioms Splits.Highest.turn
#print axioms Splits.Crown.read_all
#print axioms Splits.Highest.sum_deep
#print axioms Splits.Highest.full_marks
#print axioms Splits.penultimate_deep
#print axioms Splits.Highest.common_mark

