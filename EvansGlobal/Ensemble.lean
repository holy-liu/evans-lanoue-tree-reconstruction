import Removal

/-! Positive masses, unsuppressed rooted products and their short
differences from the ordinary observables. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

def cost (d : Lengths α) (J : Finset (Finset α)) := ∏ A ∈ J,d A
def weightAt (I : Finset (Finset α)) (d : Lengths α) (j : ℕ) :=
  ∑ J ∈ I.powersetCard j,cost d J

def ordinaryAt (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ) : P :=
  ∑ J ∈ I.powersetCard j,(cost d J:P)*gen (rest s J) W

def rootedAt (s : Finset α) (d : Lengths α) (I : Finset (Finset α)) (j : ℕ) : P :=
  ∑ J ∈ I.powersetCard j,(cost d J:P)*F (rest s J) d

omit [DecidableEq α] in
theorem cost_pos (sub : J ⊆ big s d m) : 0<cost d J :=
  prod_pos fun _ h => (mem_big.mp (sub h)).2.1

omit [DecidableEq α] in
theorem weight_pos (sub : I ⊆ big s d m) : 0<weightAt I d j ↔ j≤I.card := by
  constructor
  · intro l
    by_contra q
    have e : I.powersetCard j=∅ :=
      not_nonempty_iff_eq_empty.mp (mt powersetCard_nonempty.mp q)
    simp [weightAt,e] at l
  · intro k
    exact sum_pos (fun _ h => cost_pos ((mem_powersetCard.mp h).1.trans sub))
      (powersetCard_nonempty.mpr k)

theorem ensemble_stems (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ)
    (g : Record → ℝ) :
    ensemble s W I (stems d) j g=
      ∑ J ∈ I.powersetCard j,(cost d J:ℝ)*nu (rest s J) W g := by
  simp only [ensemble,stems,cost,Nat.cast_prod]

theorem ensemble_mass (s : Finset α) (W d : Lengths α) (I : Finset (Finset α)) (j : ℕ) :
    ensemble s W I (stems d) j (fun _ => 1)=weightAt I d j := by
  simp only [ensemble_stems,nu_mass,mul_one,weightAt,Nat.cast_sum]

theorem weight_eq (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    weightAt I d j=weightAt I' r j := by
  have g := congrFun e (fun _ => 1)
  rw [ensemble_mass,ensemble_mass] at g
  exact Nat.cast_injective (R:=ℝ) g

theorem Plot.ordinary (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) (f : Probe) :
    ensemble s W I (stems d) j (genTest (s.card-j*m) f)=f (ordinaryAt s W d I j) := by
  rw [ensemble_stems,ordinaryAt,map_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨k,c⟩ := mem_powersetCard.mp hJ
  have z := p.left_size (k.trans sub)
  rw [c] at z
  rw [probe_smul,← z,gen_obs]

theorem ordinary_eq (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    ordinaryAt s W d I j=ordinaryAt t V r I' j := by
  apply probes
  intro f
  rw [← p.ordinary sub,← q.ordinary sub',n,e]

theorem short_product (n : ℕ) (L : P) : ((n:P)*L).natDegree≤L.natDegree := by
  apply natDegree_mul_le.trans
  simp

theorem Plot.short_removed (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    (rootedAt s d I j-ordinaryAt s W d I j).natDegree≤m := by
  rw [rootedAt,ordinaryAt,← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro J hJ
  have a := p.on_rest ((mem_powersetCard.mp hJ).1.trans sub)
  rw [← mul_sub]
  exact (short_product _ _).trans (a.lay.short a.bound)

theorem short_removed_eq (p : Plot s W d m) (q : Plot t V r m)
    (n : s.card=t.card) (sub : I ⊆ big s d m) (sub' : I' ⊆ big t r m)
    (e : ensemble s W I (stems d) j=ensemble t V I' (stems r) j) :
    (rootedAt s d I j-rootedAt t r I' j).natDegree≤m := by
  have g := p.short_removed sub j
  rw [ordinary_eq p q n sub sub' e] at g
  rw [show rootedAt s d I j-rootedAt t r I' j=
    (rootedAt s d I j-ordinaryAt t V r I' j)-(rootedAt t r I' j-ordinaryAt t V r I' j) by ring]
  exact (natDegree_sub_le _ _).trans (max_le g (q.short_removed sub' j))

theorem Plot.bound_removed (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    (rootedAt s d I j).natDegree≤s.card-j*m := by
  apply natDegree_sum_le_of_forall_le
  intro J hJ
  obtain ⟨k,c⟩ := mem_powersetCard.mp hJ
  apply (short_product _ _).trans
  rw [F_degree,p.left_size (k.trans sub),c]

theorem Plot.short_all (p : Plot s W d m) (q : Plot t V r m) (pos : 0<m)
    (n : s.card=t.card) (same : nu s W=nu t V) (j : ℕ) :
    (rootedAt s d (big s d m) j-rootedAt t r (big t r m) j).natDegree≤m := by
  by_cases k : m+j*m<s.card
  · exact short_removed_eq p q n (Finset.Subset.refl _) (Finset.Subset.refl _) (p.all_eq q pos n same j k)
  have h := p.bound_removed (Finset.Subset.refl _) j
  have l := q.bound_removed (Finset.Subset.refl _) j
  exact (natDegree_sub_le _ _).trans (max_le (h.trans (by omega)) (l.trans (by omega)))


end
end Splits

#print axioms Splits.cost_pos
#print axioms Splits.weight_pos
#print axioms Splits.ensemble_stems
#print axioms Splits.ensemble_mass
#print axioms Splits.weight_eq
#print axioms Splits.Plot.ordinary
#print axioms Splits.ordinary_eq
#print axioms Splits.short_product
#print axioms Splits.Plot.short_removed
#print axioms Splits.short_removed_eq
#print axioms Splits.Plot.bound_removed
#print axioms Splits.Plot.short_all

