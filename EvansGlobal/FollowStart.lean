import Seeds

/-! Testing extensions of a fixed prefix by a marked subset of
the suffix. The starting offset can be chosen before the extension. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

open UniformOrders

def follow (n j w : ℕ) (f : Probe) (r : Record) :=
  ∑ k ∈ range (n-j+1), ((n-j).choose k:ℝ)*f (term (⌊r (j+k)⌋₊-w) k)

theorem follow_sum (W : Lengths α) (f : Probe) (w : ℕ) {x : List α}
    (hx : x ∈ orders A) (c : n=A.card+B.card) :
    (∑ y ∈ orders B,follow n A.card w f (trace (val W) (x++y)))=
      (B.card.factorial:ℝ)*f (gen B (fun T => W (A∪T)-w)) := by
  have k := all_subsets B (fun T => f (term (W (A∪T)-w) T.card))
  rw [gen,map_sum]
  refine Eq.trans ?_ k
  refine sum_congr rfl fun y hy => ?_
  rw [follow,show n-A.card=B.card by omega]
  refine sum_congr rfl fun j hj => ?_
  have t : trace (val W) (x++y) (A.card+j)=(W (A∪(y.take j).toFinset):ℝ) := by
    rw [← len hx,extend,(UniformOrders.mem.mp hx).2,val]
  have nd : (y.take j).Nodup := (UniformOrders.mem.mp hy).1.take
  have le : j≤y.length := (Nat.le_of_lt_succ (mem_range.mp hj)).trans_eq (len hy).symm
  simp only [t,Nat.floor_natCast,List.toFinset_card_of_nodup nd,List.length_take,min_eq_left le]

def readStart (n j M : ℕ) (f : Probe) (r : Record) :=
  if ⌊r j⌋₊=j*M then follow n j 0 f r else 0

def startTest (n j M : ℕ) (f : Probe) (r : Record) :=
  (n.choose j:ℝ)*readStart n j M f r*1

theorem fixed_start (W : Lengths α) (f : Probe) (M : ℕ)
    (sub : A ⊆ s) (h : A.card=j) {x : List α} (hx : x ∈ orders A) :
    (∑ y ∈ orders (s\A),readStart s.card j M f (trace (val W) (x++y)))=
      ((s.card-j).factorial:ℝ)*f (if W A=j*M then extensions s W A else 0) := by
  subst j
  have c := card_sdiff_of_subset sub
  have z (y : List α) : ⌊trace (val W) (x++y) A.card⌋₊=W A := by
    rw [trace,← len hx,List.take_left,(UniformOrders.mem.mp hx).2,val,Nat.floor_natCast]
  simp only [readStart,z]
  by_cases e : W A=A.card*M
  · simp only [if_pos e]
    have k := follow_sum (B:=s\A) (n:=s.card) W f 0 hx (by have := card_le_card sub;omega)
    simpa only [c,Nat.sub_zero,extensions] using k
  · simp [e]

theorem start_obs (s : Finset α) (W : Lengths α) (M : ℕ) (le : j≤s.card) (f : Probe) :
    nu s W (startTest s.card j M f)=f (anchors s W M j) := by
  have k := prefix_average s W le (readStart s.card j M f) (fun _ => 1)
    (fun A => f (if W A=j*M then extensions s W A else 0))
    (fun _ sub sz _ h => fixed_start _ _ _ sub sz h)
  simp only [nu_mass,mul_one] at k
  unfold startTest
  simpa only [anchors,map_sum,mul_one] using k

end
end Splits

#print axioms Splits.follow_sum
#print axioms Splits.fixed_start
#print axioms Splits.start_obs

