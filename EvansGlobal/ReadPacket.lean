import Sequential
import EdgeLoss

/-! Reading a rooted subset polynomial from the leading total of a
sequential observation. Only nonempty restoring subsets are needed. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open EdgeLoss RootBranch

abbrev LossProbe := ℕ → ℕ → ℝ

def spot (x : ℝ) (j : LossProbe) : LossTest :=
  fun k w z => spike w x * (if k=0 then 0 else j k z)

theorem spot_open (x : ℝ) (j : LossProbe) : OpenTest (spot x j) := by
  intro w z; simp [spot]

def instances (A : Finset α) (u : Lengths α) (j : LossProbe) :=
  ∑ C ∈ A.powerset, if C.card=0 then 0 else j C.card (massRoot A u-root A u C)

def unitTest (b : ℕ) : LossProbe := fun k _ => if k=b then 1 else 0

theorem instances_mass (a : A.card=b) (pos : 0<b) (u : Lengths α) :
    instances A u (unitTest b)=1 := by
  rw [instances,sum_eq_single_of_mem A (mem_powerset.mpr (Finset.Subset.refl _))]
  · simp [unitTest,a,pos.ne']
  · intro T ht n
    have z := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,n⟩)
    simp [unitTest,(z.trans_eq a).ne]

theorem instances_probe (A : Finset α) (u : Lengths α) (j : Probe) :
    instances A u (fun k w => j (term (massRoot A u-w) k))=j (F A u)-j 1 := by
  rw [F,gen,map_sum,instances]
  have ha : ∅ ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  rw [← sum_erase_add _ _ ha,← sum_erase_add A.powerset (fun C => j (term (root A u C) C.card)) ha,
    root_empty,card_empty,if_pos rfl,add_zero,show term 0 0=1 by simp [term,Z],add_sub_cancel_right]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨n,sub⟩ := mem_erase.mp hC
  have l : root A u C≤massRoot A u := root_mono A u (mem_powerset.mp sub)
  rw [if_neg (mt card_eq_zero.mp n),Nat.sub_sub_self l]

theorem F_instances (r : massRoot A u=massRoot A' v) (y : instances A u=instances A' v) :
    F A u=F A' v := by
  apply probes;intro j
  suffices j (F A u)-j 1=j (F A' v)-j 1 by linarith
  rw [← instances_probe,← instances_probe,r,y]

theorem F_instances_sum (r : massRoot A u=massRoot A' v) (s : massRoot B u=massRoot A' v)
    (t : massRoot B' v=massRoot A' v)
    (y : ∀ j, instances A u j+instances B u j=instances A' v j+instances B' v j) :
    F A u+F B u=F A' v+F B' v := by
  apply probes;intro j
  rw [map_add,map_add]
  have l := y (fun k w => j (term (massRoot A' v-w) k))
  have c := instances_probe A u j
  have d := instances_probe B u j
  have e := instances_probe B' v j
  rw [r] at c
  rw [s] at d
  rw [t] at e
  rw [c,d,e,instances_probe] at l
  linarith

theorem packet_spot (A : Finset α) (u : Lengths α) (a : ℕ) (x : ℝ) (j : LossProbe) :
    packet A u a (spot x j)=spike ((massRoot A u:ℝ)+a) x * instances A u j := by
  simp [packet,instances,spot,mul_sum]

theorem pulse_spot (A : Finset α) (u : Lengths α) (e a : ℕ) (x : ℝ) (j : LossProbe) :
    pulse A u e a (spot x j)=EdgeLoss.jump e a (massRoot A u) x * instances A u j := by
  simp only [pulse,charge,packet_spot,EdgeLoss.jump,Nat.cast_zero,add_zero]
  ring

theorem strip_shift (A : Finset α) (u : Lengths α) {C : Finset α}
    (sub : C ⊆ A) (ne : C.Nonempty) :
    root A u C=root A (strip A u) C+u A := by
  by_cases z : 0<u A
  · have h := root_stem z sub ne
    omega
  have n : u A=0 := by omega
  have q : strip A u=u := by
    funext B
    by_cases k : B=A <;> simp [strip,k,n]
  rw [q,n,add_zero]

theorem strip_mass (n : A.Nonempty) (u : Lengths α) :
    massRoot A u=massRoot A (strip A u)+u A := strip_shift _ _ (Finset.Subset.refl _) n

theorem strip_instances (A : Finset α) (u : Lengths α) : instances A u=instances A (strip A u) := by
  funext j
  refine sum_congr rfl fun C hC => ?_
  rcases C.eq_empty_or_nonempty with e|n
  · simp [e]
  have k := mem_powerset.mp hC
  rw [strip_mass (n.mono k),strip_shift _ _ k n,Nat.add_sub_add_right]


end
end Splits

#print axioms Splits.spot_open
#print axioms Splits.instances_mass
#print axioms Splits.instances_probe
#print axioms Splits.F_instances
#print axioms Splits.F_instances_sum
#print axioms Splits.packet_spot
#print axioms Splits.pulse_spot
#print axioms Splits.strip_shift
#print axioms Splits.strip_mass
#print axioms Splits.strip_instances

