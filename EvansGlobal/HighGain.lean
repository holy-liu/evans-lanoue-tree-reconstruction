import HalfJoin
import JointStep

/-! Isolate the gains above both half heights. With arbitrary high tests
the mixed prefixes contribute nothing. The inverse test reads one rooted
sample sum from the two possible directions of entry. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Translate RootBranch
variable {e M : ℕ} {h : Triple} {f : Query}

def extra (a : Finset α) (u : Lengths α) (f : Query) (x : Finset α) :=
  if x=∅ then 0 else f x.card (value a u x)

def rootedSum (a : Finset α) (u : Lengths α) (f : Query) :=
  ∑ x ∈ a.powerset, extra a u f x

theorem Join.single (j : Join a b W u e) (high : High M h) (r : Reads b u e h f)
    {x : Finset α} (hx : x ⊆ a) :
    jump (a∪b) W x h=jump a W x h+extra a u f x := by
  rcases x.eq_empty_or_nonempty with x0|nx
  · simp [x0,jump,extra,high.1]
  have t : (a∪b)\x = (a\x)∪b := by
    ext i
    have k : i ∈ b → i ∉ x := fun m w => disjoint_left.mp j.apart (hx w) m
    simp only [mem_sdiff,mem_union]
    tauto
  have z := r _ (card_pos.mpr nx) (W x) (value a u x) (j.left.gap hx)
  rw [jump,t,sum_union (j.apart.mono_left sdiff_subset),jump,extra,if_neg nx.ne_empty,← z]
  refine congrArg (_+·) (sum_congr rfl fun i hi => ?_)
  rw [j.enter hx nx hi]

theorem Join.mixed (j : Join a b W u e) (high : High M h)
    (l : ∀ i ∈ a,depths a u i≤M) (r : ∀ i ∈ b,depths b u i≤M)
    {x y : Finset α} (hx : x ⊆ a) (hy : y ⊆ b) (nx : x.Nonempty) (ny : y.Nonempty) :
    jump (a∪b) W (x∪y) h=0 := by
  refine sum_eq_zero fun i hi => high.2 _ _ _ ?_
  rcases mem_union.mp (mem_sdiff.mp hi).1 with u0|u0
  · exact (j.increase hx hy nx ny u0).trans (Nat.add_le_add_left (l i u0) _)
  · rw [union_comm x y]
    exact (j.flip.increase hy hx ny nx u0).trans (Nat.add_le_add_left (r i u0) _)

theorem Join.isolate (j : Join a b W u e) (high : High M h)
    (l : ∀ i ∈ a,depths a u i≤M) (r : ∀ i ∈ b,depths b u i≤M)
    (x : Reads a u e h f) (y : Reads b u e h f) :
    pairs (a∪b) W h = (pairs a W h+pairs b W h)+(rootedSum a u f+rootedSum b u f) := by
  let G (c z : Finset α) := jump c W z h+extra c u f z
  have t (i : Finset α) (hi : i ⊆ a) (k : Finset α) (hk : k ⊆ b) :
      jump (a∪b) W (i∪k) h = (if k=∅ then G a i else 0)+(if i=∅ then G b k else 0) := by
    rcases i.eq_empty_or_nonempty with z|ni
    · rw [z,empty_union,union_comm,j.flip.single high x hk]
      simp [G,jump,extra,high.1]
    rcases k.eq_empty_or_nonempty with z|nk
    · rw [z,union_empty,j.single high y hi]
      simp [G,ni.ne_empty]
    · simp [j.mixed high l r hi hk ni nk,ni.ne_empty,nk.ne_empty]
  unfold pairs rootedSum
  rw [sum_pairs j.apart]
  trans ∑ i ∈ a.powerset, ∑ k ∈ b.powerset,
    ((if k=∅ then G a i else 0)+(if i=∅ then G b k else 0))
  · exact sum_congr rfl fun i hi => sum_congr rfl fun k hk =>
      t i (mem_powerset.mp hi) k (mem_powerset.mp hk)
  simp_rw [sum_add_distrib]
  rw [sum_comm (s:=a.powerset) (t:=b.powerset)
    (f:=fun i k => if i=∅ then G b k else 0)]
  simp [G,sum_add_distrib]
  ring

theorem read_polynomial (a : Finset α) (u : Lengths α) (χ : Probe) :
    rootedSum a u (fun k w => χ (term w k))=χ (child a u)-χ 1 := by
  rw [child,F,gen,map_sum]
  have h : ∅ ∈ a.powerset := mem_powerset.mpr (empty_subset _)
  rw [rootedSum,← add_sum_erase _ _ h,
    ← add_sum_erase _ (fun A => χ (term (root a (strip a u) A) A.card)) h,
    card_empty,root_empty,show term 0 0=1 by simp [term],add_sub_cancel_left]
  rw [show extra a u (fun k w => χ (term w k)) ∅=0 by simp [extra],zero_add]
  refine sum_congr rfl fun A ha => ?_
  rw [extra,if_neg (mem_erase.mp ha).1]
  rfl

variable {c : Finset β}

theorem Good.pairs_halves (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (x : Balanced s u a) (y : Balanced t v c) (h : Triple) :
    pairs a W h+pairs (s\a) W h=pairs c V h+pairs (t\c) V h := by
  have k : a.card=c.card := by have := x.2;have := y.2;omega
  rw [← watch_eq,← watch_eq,← watch_eq,← watch_eq,p.half_card x,q.half_card y,k]
  exact congrFun (p.edge_law q n same x y) (watch c.card h)

theorem Good.equal_depths_sum (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a) (y : Balanced t v c)
    (d : D a u=D (s\a) u) :
    child a u+child (s\a) u=child c v+child (t\c) v := by
  obtain ⟨dc,dd⟩ := BalancedDepth.same_profile _ _ _
    (show D a u+D a u=D c v+D (t\c) v by
      simpa only [← d] using p.depth_sum q n same k x y)
    (show D a u*D a u=D c v*D (t\c) v by
      simpa only [← d] using p.depth_product q n same k x y)
  obtain ⟨i,hi,ma⟩ := a.exists_max_image (depths a u) (p.proper x.1).1
  have mx : Highest a (depths a u) (depths a u i) := ⟨ma,i,hi,rfl⟩
  apply probes
  intro χ
  let f : Query := fun k w => χ (term w k)
  obtain ⟨h,hh,r⟩ := inverse_test mx x.1 f
  have d1 := (p.join k x).isolate hh mx.1 (depths_bound d mx) r (r.other d)
  have r' : Reads a u (v c) h f := by rwa [← p.edge_length q n same x y]
  have d2 := (q.join (k.trans_eq n) y).isolate hh (depths_bound dc mx) (depths_bound dd mx)
    (r'.other dc) (r'.other dd)
  rw [union_sdiff_of_subset (p.proper x.1).sub,pairs_eq n same,
    p.pairs_halves q n same x y] at d1
  rw [union_sdiff_of_subset (q.proper y.1).sub,d1] at d2
  have eq := add_left_cancel d2
  unfold f at eq
  simp only [read_polynomial] at eq
  rw [map_add,map_add]
  linarith

theorem Good.equal_depths [Nonempty β] (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (k : 2<s.card) (x : Balanced s u a)
    (d : D a u=D (s\a) u) : Same s u t v := by
  obtain ⟨c,y⟩ := p.edge q n same x
  exact p.edge_finish q n same k x y (p.equal_depths_sum q n same k x y d)

end
end Splits

#print axioms Splits.Join.single
#print axioms Splits.Join.mixed
#print axioms Splits.Join.isolate
#print axioms Splits.read_polynomial
#print axioms Splits.Good.pairs_halves
#print axioms Splits.Good.equal_depths_sum
#print axioms Splits.Good.equal_depths

