import ResponseRows
/-! Class products, their degree and the normalization of the two
highest coefficients in the removal variable. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a l : ℕ}

omit [DecidableEq α] in
theorem uniform_cost (h : ∀ C ∈ I,d C=a) : cost d I=a^I.card := by
  rw [cost,prod_congr rfl h,prod_const]

omit [DecidableEq α] in
theorem uniform_mass (h : ∀ C ∈ I,d C=a) (j : ℕ) :
    weightAt I d j=I.card.choose j*a^j := by
  rw [weightAt]
  trans ∑ _J ∈ I.powersetCard j,a^j
  · refine sum_congr rfl fun J hJ => ?_
    obtain ⟨p,q⟩ := mem_powersetCard.mp hJ
    rw [uniform_cost (fun C hc => h C (p hc) : ∀ C ∈ J,d C=a),q]
  · rw [sum_const,smul_eq_mul,card_powersetCard]

omit [DecidableEq α] in
theorem stem_uniform (s : Finset α) (d : Lengths α) (m a : ℕ) :
    ∀ C ∈ byStem s d m a,d C=a := fun _ h => (mem_filter.mp h).2

theorem Plot.arm_size (p : Plot s W d m) (sub : I ⊆ big s d m) (j : ℕ) :
    ((armPoly d I).coeff j).natDegree≤I.card*m := by
  rw [arm_coeff]
  apply natDegree_sum_le_of_forall_le
  intro J _
  apply (short_product _ _).trans
  have e : I\J ⊆ big s d m := sdiff_subset.trans sub
  rw [← p.grove.product (e.trans p.to_arms),F_degree,p.picked_card e]
  exact Nat.mul_le_mul_right m (card_le_card sdiff_subset)

theorem Plot.arm_degree (p : Plot s W d m) (sub : I ⊆ big s d m) :
    ((armPoly d I).coeff 0).natDegree=I.card*m := by
  rw [arm_zero,← p.grove.product (sub.trans p.to_arms),F_degree,p.picked_card sub]

theorem Plot.arm_norm (p : Plot s W d m) (sub : I ⊆ big s d m) :
    ((armPoly d I).coeff 0).eval 1=1 := by
  rw [arm_zero,← p.grove.product (sub.trans p.to_arms),(F_normal _ _).value]

theorem oneAt_one (d : Lengths α) (h : I.Nonempty) :
    (oneAt I d).eval 1=(weightAt I d (I.card-1):K) := by
  rw [oneAt,eval_finsetSum,weightAt,omit_one I h,Nat.cast_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [eval_mul,eval_natCast,(F_normal _ _).value,mul_one]

theorem oneAt_size (sub : I ⊆ big s d m) (h : I.Nonempty) :
    (oneAt I d).natDegree=m := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro T hT
    exact (short_product _ _).trans (by rw [F_degree,(mem_big.mp (sub hT)).2.2])
  · have x := natDegree_map_le (p:=averageOne I d) (f:=constantCoeff)
    rw [average_spec sub h,natDegree_X_pow] at x
    exact x.trans (byMass_degree _ _)

theorem EvenEnds.top_weights (k : EvenEnds s W d t V r m l) (a : ℕ) :
    cost d (byStem s d m a)=cost r (byStem t r m a) := by
  rw [uniform_cost (stem_uniform s d m a),uniform_cost (stem_uniform t r m a),k.freq]

theorem EvenEnds.one_weights (k : EvenEnds s W d t V r m l) (a j : ℕ) :
    weightAt (byStem s d m a) d j=weightAt (byStem t r m a) r j := by
  rw [uniform_mass (stem_uniform s d m a),uniform_mass (stem_uniform t r m a),k.freq]

end
end Splits

#print axioms Splits.uniform_cost
#print axioms Splits.uniform_mass
#print axioms Splits.stem_uniform
#print axioms Splits.Plot.arm_size
#print axioms Splits.Plot.arm_degree
#print axioms Splits.Plot.arm_norm
#print axioms Splits.oneAt_one
#print axioms Splits.oneAt_size
#print axioms Splits.EvenEnds.top_weights
#print axioms Splits.EvenEnds.one_weights

