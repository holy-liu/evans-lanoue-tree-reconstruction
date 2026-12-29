import ArmLengths
/-! The defect between the rooted and ordinary subset sums is supported
on selections contained in a single arm. We record its exact value on
each possible real table, independent of the chosen leaf names. -/

open Finset Splits
namespace CenterCounts
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

def diff (w : Weights α) (A : Finset α) (f : ℕ → ℝ → R) (S : Finset α) :=
  f S.card (span true w A S)-f S.card (span false w A S)

theorem diff_sum (g : Grove A (live w)) (f : ℕ → ℝ → R) (S : Finset α) :
    (∑ B ∈ arms A (live w), if S ⊆ B then diff w A f S else 0)=diff w A f S := by
  by_cases e : S.Nonempty
  · by_cases h : ∃ B ∈ arms A (live w), S ⊆ B
    · obtain ⟨B,b,s⟩ := h
      rw [sum_eq_single_of_mem B b,if_pos s]
      intro D d n
      apply if_neg
      intro sd
      obtain ⟨x,hx⟩ := e
      exact disjoint_left.mp (g.disj d b n) (sd hx) (s hx)
    · push Not at h
      rw [sum_eq_zero (fun B b => if_neg (h B b))]
      simp [diff,mixed_span w A S h]
  · simp [not_nonempty_iff_eq_empty.mp e,diff]

theorem defect_sum (g : Grove A (live w)) (f : ℕ → ℝ → R) :
    table true w A f-table false w A f =
      ∑ B ∈ arms A (live w), (table true w B f-table false w B f) := by
  have lift (B : Finset α) (b : B ∈ arms A (live w)) :
      table true w B f-table false w B f =
       ∑ S ∈ A.powerset, if S ⊆ B then diff w A f S else 0 := by
    have p : A.powerset.filter (· ⊆ B)=B.powerset := by
      ext S
      exact mem_filter.trans ((and_iff_right_of_imp (fun h => mem_powerset.mpr
        (h.trans (arm_sub b)))).trans mem_powerset.symm)
    rw [table,table,← sum_sub_distrib,← sum_filter,p]
    refine sum_congr rfl fun S s => ?_
    rw [diff, local_span g b (mem_powerset.mp s),local_span g b (mem_powerset.mp s)]
  rw [sum_congr rfl lift,sum_comm,table,table,← sum_sub_distrib]
  exact sum_congr rfl fun S _ => (diff_sum g f S).symm

theorem span_map (e : α ↪ β) (h : ∀ D,w D=v (D.map e)) (r : Bool) (A S : Finset α) :
    span r w A S=span r v (A.map e) (S.map e) := by
  refine sum_bij (fun D _ => D.map e) ?_ (fun _ _ _ _ eq => map_injective e eq) ?_ ?_
  · intro D d
    simpa only [mem_cuts,live_iff,h,map_subset_map] using d
  · intro D d
    obtain ⟨sub,p⟩ := mem_cuts.mp d
    obtain ⟨B,b,rfl⟩ := subset_map_iff.mp sub
    exact ⟨B,mem_cuts.mpr ⟨b,by simpa only [live_iff,h] using p⟩,rfl⟩
  · intro D _
    simp only [cost,disjoint_map,map_subset_map,h]

theorem table_map (e : α ↪ β) (h : ∀ D,w D=v (D.map e)) (r : Bool)
    (A : Finset α) (f : ℕ → ℝ → R) :
    table r w A f=table r v (A.map e) f := by
  refine sum_bij (fun S _ => S.map e) ?_ (fun _ _ _ _ eq => map_injective e eq) ?_ ?_
  · intro S s
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp s))
  · intro S s
    obtain ⟨B,b,rfl⟩ := subset_map_iff.mp (mem_powerset.mp s)
    exact ⟨B,mem_powerset.mpr b,rfl⟩
  · intro S _
    rw [card_map,span_map e h]

def typeTable (r : Bool) (f : ℕ → ℝ → R) (c : ArmType) : R := by
  classical
  exact if q : c.Nonempty then table r (Classical.choose q).2 univ f else 0

def target (f : ℕ → ℝ → R) (c : ArmType) : R :=
  typeTable true f c - typeTable false f c

theorem code_eval (r : Bool) (f : ℕ → ℝ → R) (w : Weights α) (A : Finset α) :
    typeTable r f (code w A)=table r w A f := by
  have p := code_nonempty w A
  obtain ⟨e,h,x⟩ := Classical.choose_spec p
  rw [typeTable,dif_pos p,table_map e x,h]

end
end CenterCounts

#print axioms CenterCounts.diff_sum
#print axioms CenterCounts.defect_sum
#print axioms CenterCounts.span_map
#print axioms CenterCounts.table_map
#print axioms CenterCounts.code_eval

