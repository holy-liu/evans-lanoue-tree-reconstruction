import UniformOrders

/-! An exact cut operation on unlabelled records, including on restrictions.
For every edge take both oriented leaf sets. If a nonempty set A has been
sampled, the missing length is the sum of the weights on sides disjoint from A.
This is the only hypothesis about geometry required in this module. The test
may keep the entire ordered prefix and both the old and new total lengths. -/

open Finset UniformOrders
namespace FirstCut
noncomputable section
variable {α ι : Type} [DecidableEq α]

abbrev Record := ℕ → ℝ
def trace (W : Finset α → ℝ) (l : List α) : Record :=
  fun k => W (l.take k).toFinset

def cutRecord (j : ℕ) (r : Record) : Record := fun k => r (min k j)

theorem trunc (W : Finset α → ℝ) (u v : List α) :
    cutRecord u.length (trace W (u++v))=trace W u := by
  funext k
  simp only [cutRecord,trace,List.take_append_of_le_length (min_le_right k u.length)]
  rcases le_total k u.length with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,List.take_length,List.take_of_length_le h]

theorem extend (W : Finset α → ℝ) (u v : List α) (k : ℕ) :
    trace W (u++v) (u.length+k) = W (u.toFinset ∪ (v.take k).toFinset) := by
  simp [trace,List.take_append,List.take_of_length_le]

def Fits (s : Finset α) (W : Finset α → ℝ) (L : ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) : Prop :=
  ∀ a ⊆ s, a.Nonempty → L-W a = ∑ i ∈ I, if Disjoint a (C i) then w i else 0

def boundary (s t : Finset α) (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ I, if C i ∩ s = s \ t then w i else 0

theorem cancel (s : Finset α) :
    ∑ a ∈ s.powerset, (-1:ℝ)^a.card = if s = ∅ then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : α => (-1:ℝ)) (fun _ => (1:ℝ)) s
  by_cases e : s = ∅
  · simp [e]
  · simpa [e] using h.symm

theorem one_side {s t : Finset α} (st : t ⊆ s) (C : Finset α) (w : ℝ) :
    (∑ A ∈ (s \ t).powerset, (-1:ℝ)^A.card *
      (if Disjoint (t ∪ A) C then w else 0)) =
      if C ∩ s = s \ t then w else 0 := by
  have e : C ∩ s = s \ t ↔ Disjoint t C ∧ (s \ t) ⊆ C := by
    constructor
    · intro h
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · intro x ht hc
        have m : x ∈ C ∩ s := mem_inter.mpr ⟨hc,st ht⟩
        rw [h] at m
        exact (mem_sdiff.mp m).2 ht
      · rw [← h]
        exact inter_subset_left
    · rintro ⟨dis,sub⟩
      ext x
      rw [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,fun m => disjoint_left.mp dis m h.1⟩,
        fun h => ⟨sub (mem_sdiff.mpr h),h.1⟩⟩
  simp only [e]
  by_cases d : Disjoint t C
  · have h : ((s \ t).powerset.filter (fun a => Disjoint a C)) =
        ((s \ t) \ C).powerset := by
      ext a
      simp only [mem_filter,mem_powerset,Finset.disjoint_left]
      constructor
      · rintro ⟨p,q⟩ i hi
        exact mem_sdiff.mpr ⟨p hi,q hi⟩
      · intro a
        exact ⟨fun _ hi => (mem_sdiff.mp (a hi)).1,fun _ hi => (mem_sdiff.mp (a hi)).2⟩
    simp only [Finset.disjoint_union_left,d,true_and,mul_ite,mul_zero,← sum_filter]
    rw [h,← sum_mul,cancel]
    by_cases b : (s \ t) ⊆ C <;> simp [sdiff_eq_empty_iff_subset,b]
  · simp [disjoint_union_left,d]

theorem boundary_eq {s t : Finset α} {W : Finset α → ℝ} {L : ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W L I C w) (st : t ⊆ s) (tn : t.Nonempty) :
    (∑ A ∈ (s \ t).powerset, (-1:ℝ)^A.card * (L-W (t ∪ A))) =
      boundary s t I C w := by
  calc
    _ = ∑ A ∈ (s \ t).powerset, ∑ i ∈ I, (-1:ℝ)^A.card *
        (if Disjoint (t ∪ A) (C i) then w i else 0) := by
      refine sum_congr rfl fun A hA => ?_
      have z := (mem_powerset.mp hA).trans sdiff_subset
      rw [h (t∪A) (union_subset st z) (tn.mono subset_union_left),mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => one_side st _ _

def select (n j : ℕ) (r : Record) : ℝ :=
  ∑ k ∈ range (n-j+1), ((n-j).choose k : ℝ) * ((-1:ℝ)^k * (r n - r (j+k)))

theorem observe_one {s t : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W (W s) I C w) (st : t ⊆ s) (tn : t.Nonempty)
    {u : List α} (hu : u ∈ orders t) :
    ∑ v ∈ orders (s \ t), select s.card t.card (trace W (u++v)) =
      ((s.card-t.card).factorial:ℝ)*boundary s t I C w := by
  let f := fun A : Finset α => (-1:ℝ)^A.card * (W s - W (t ∪ A))
  have a := all_subsets (s \ t) f
  rw [card_sdiff_of_subset st] at a
  rw [← boundary_eq h st tn]
  refine Eq.trans ?_ a
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  unfold select
  refine sum_congr rfl fun k hk => ?_
  have le : k≤v.length := by
    rw [len hv,card_sdiff_of_subset st]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  have nd : (v.take k).Nodup := by
    have q : (v.take k ++ v.drop k).Nodup := by
      rw [List.take_append_drop];exact (mem.mp hv).1
    exact (List.nodup_append.mp q).1
  have ke : (v.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]
  have step : trace W (u++v) (t.card+k) = W (t ∪ (v.take k).toFinset) := by
    rw [← len hu,extend,(mem.mp hu).2]
  dsimp only [f]
  rw [z,step,ke]

def raw (s : Finset α) (W : Finset α → ℝ) (g : Record → ℝ) :=
  ∑ l ∈ orders s, g (trace W l)

def tag (n j : ℕ) (g : ℝ → Record → ℝ) (r : Record) :=
  select n j r * g (r n) (cutRecord j r)

def sideMix (s : Finset α) (W : Finset α → ℝ)
    (I : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (j : ℕ)
    (g : ℝ → Record → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, boundary s t I C w * raw t W (g (W s))

/-- Formula (2) for an arbitrary prefix test in permutation-count units.
The observable left side depends on the length record alone. -/
theorem selector {s : Finset α} {W : Finset α → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    (h : Fits s W (W s) I C w) (j : ℕ) (hj : 0<j) (js : j ≤ s.card)
    (g : ℝ → Record → ℝ) :
    raw s W (tag s.card j g) =
     ((s.card-j).factorial:ℝ)*sideMix s W I C w j g := by
  unfold sideMix raw
  rw [split_sum s j js,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨st,eq⟩ := mem_powersetCard.mp ht
  have tn := Finset.card_pos.mp (show 0<t.card by omega)
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have p := observe_one h st tn hu
  rw [eq] at p
  rw [← p,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have full := concat st hu hv
  have z : trace W (u++v) s.card = W s := by
    rw [trace,← len full,List.take_length,(mem.mp full).2]
  have q : cutRecord j (trace W (u++v)) = trace W u := by
    rw [← eq,← len hu,trunc]
  rw [tag,z,q]

theorem transfer {β κ : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {W : Finset α → ℝ} {V : Finset β → ℝ}
    {I : Finset ι} {C : ι → Finset α} {w : ι → ℝ}
    {J : Finset κ} {D : κ → Finset β} {u : κ → ℝ}
    (p : Fits s W (W s) I C w) (q : Fits t V (V t) J D u)
    (n : s.card = t.card) (same : raw s W = raw t V)
    (j : ℕ) (hj : 0<j) (js : j ≤ s.card) :
    sideMix s W I C w j = sideMix t V J D u j := by
  funext g
  have a := selector p j hj js g
  rw [same,n,selector q j hj (by omega) g] at a
  have ne : ((t.card-j).factorial:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (t.card-j))
  exact (mul_left_cancel₀ ne a).symm

end
end FirstCut
#print axioms FirstCut.trunc
#print axioms FirstCut.extend
#print axioms FirstCut.cancel
#print axioms FirstCut.one_side
#print axioms FirstCut.boundary_eq
#print axioms FirstCut.observe_one
#print axioms FirstCut.selector
#print axioms FirstCut.transfer

