import ArmCounts
import Mathlib.Data.Finset.Preimage

/-! Real lengths at the center. The integer indicator is used only to
index the positive sides. All costs in these formulas are real. The
Boolean flag includes the root when true. -/

open Finset Splits
namespace CenterCounts
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {w : Weights α} {v : Weights β} {A B S T : Finset α}
variable {R : Type} [CommRing R]

def live (w : Weights α) : Lengths α := fun D => if 0<w D then 1 else 0

omit [DecidableEq α] in
@[simp] theorem live_iff : 0<live w A ↔ 0<w A := by by_cases h : 0<w A <;> simp [live,h]

def cost (r : Bool) (w : Weights α) (S D : Finset α) : ℝ :=
  if Disjoint S D ∨ (r=false ∧ S ⊆ D) then 0 else w D

def span (r : Bool) (w : Weights α) (A S : Finset α) : ℝ :=
  ∑ D ∈ cuts A (live w), cost r w S D

def table (r : Bool) (w : Weights α) (A : Finset α) (f : ℕ → ℝ → R) : R :=
  ∑ S ∈ A.powerset, f S.card (span r w A S)

@[simp] theorem span_empty (r : Bool) (w : Weights α) (A : Finset α) :
    span r w A ∅=0 := by simp [span,cost]

theorem real_add (q : Apart A B (live w)) (e : live w ∅=0) (sa : S ⊆ A) (tb : T ⊆ B) :
    span true w (A∪B) (S∪T)=span true w A S+span true w B T := by
  have d : Disjoint (cuts A (live w)) (cuts B (live w)) := by
    refine disjoint_left.mpr fun D hA hB => ?_
    obtain ⟨x,p⟩ := mem_cuts.mp hA
    have y := (mem_cuts.mp hB).1
    have z : D=∅ := eq_empty_of_forall_notMem fun _ h => disjoint_left.mp q.1 (x h) (y h)
    rw [z,e] at p
    omega
  rw [span,q.partition,sum_union d,span,span]
  congr 1
  · refine sum_congr rfl fun D hD => ?_
    have k := q.1.symm.mono tb (mem_cuts.mp hD).1
    simp [cost,disjoint_union_left,k]
  · refine sum_congr rfl fun D hD => ?_
    have k := q.1.mono sa (mem_cuts.mp hD).1
    simp [cost,disjoint_union_left,k]

structure Character (f : ℕ → ℝ → R) : Prop where
  unit : f 0 0=1
  add : ∀ k l x y, f (k+l) (x+y)=f k x*f l y

theorem table_mul (q : Apart A B (live w)) (e : live w ∅=0)
    {f : ℕ → ℝ → R} (hf : Character f) :
    table true w (A∪B) f=table true w A f*table true w B f := by
  unfold table
  rw [sum_pairs q.1,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have sa := mem_powerset.mp hS
  have tb := mem_powerset.mp hT
  rw [real_add q e sa tb,card_union_of_disjoint (q.1.mono sa tb),hf.add]

theorem table_product (g : Grove A (live w)) {f : ℕ → ℝ → R} (hf : Character f)
    {L : Finset (Finset α)} (sub : L ⊆ arms A (live w)) :
    table true w (gather L) f=∏ D ∈ L,table true w D f := by
  induction L using Finset.induction_on with
  | empty => simp [gather,table,hf.unit]
  | @insert D L n ih =>
    have e : gather (insert D L) = D ∪ gather L := biUnion_insert
    rw [e,table_mul (g.peel sub n) g.empty hf,prod_insert n,ih (Finset.Subset.trans
      (subset_insert D L) sub)]

theorem global_product (g : Grove A (live w)) {f : ℕ → ℝ → R} (hf : Character f) :
    table true w A f=∏ D ∈ arms A (live w),table true w D f := by
  have p := table_product g hf (Finset.Subset.refl _)
  rwa [g.union_arms] at p

theorem local_span (g : Grove A (live w)) (b : B ∈ arms A (live w)) (s : S ⊆ B)
    (r : Bool) : span r w B S=span r w A S := by
  refine sum_subset (fun D h => mem_cuts.mpr
    ⟨(mem_cuts.mp h).1.trans (arm_sub b),(mem_cuts.mp h).2⟩) ?_
  intro D hD h
  obtain ⟨da,p⟩ := mem_cuts.mp hD
  have d : Disjoint B D := by
    by_contra q
    exact h (mem_cuts.mpr ⟨g.exhaust b p da q,p⟩)
  exact if_pos (.inl (d.mono_left s))

theorem mixed_span (w : Weights α) (A S : Finset α)
    (h : ∀ B ∈ arms A (live w), ¬ S ⊆ B) : span true w A S=span false w A S := by
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨da,p⟩ := mem_cuts.mp hD
  obtain ⟨B,b,db⟩ := above da p
  have ne : ¬ S ⊆ D := fun m => h B b (m.trans db)
  simp [cost,ne]

end
end CenterCounts

#print axioms CenterCounts.live_iff
#print axioms CenterCounts.span_empty
#print axioms CenterCounts.real_add
#print axioms CenterCounts.table_mul
#print axioms CenterCounts.table_product
#print axioms CenterCounts.global_product
#print axioms CenterCounts.local_span
#print axioms CenterCounts.mixed_span

