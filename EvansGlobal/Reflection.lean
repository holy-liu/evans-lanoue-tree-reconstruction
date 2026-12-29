import Positions
import Paired

/-! Detect an attachment by the first surviving total. If two positions
give the same response, reflection preserves the whole rooted half. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open RootBranch EdgeLoss
variable {e l i j : ℕ}

theorem MapOn.self (A : Finset α) (u : Lengths α) : MapOn A u A u id :=
  ⟨fun _ _ _ _ k => k,by simp,by simp⟩

theorem reflect_of_lt (p : 0<e) (lt : i<j) (hj : j≤l)
    (n : C.card=m) (d : D.card=m) (pos : 0<m)
    (k : ∀ x a,response e l (anchor C u) (anchor D u) i (packetFn C u a) (packetFn D u a) x =
      response e l (anchor C u) (anchor D u) j (packetFn C u a) (packetFn D u a) x) :
    across (child C u) (child D u) l i=across (child C u) (child D u) l j := by
  obtain ⟨e,h,g⟩ := endpoints (unitTest m) (packetFn C u) (packetFn D u)
    (u:=(anchor C u:ℝ)) (v:=(anchor D u:ℝ)) (e:=(e:ℝ)) (s:=(i:ℝ)) (r:=(j:ℝ)) (l:=(l:ℝ))
    (by exact_mod_cast p) (Nat.cast_nonneg _) (by exact_mod_cast lt) (by exact_mod_cast hj)
    (instances_mass n pos _) (instances_mass d pos _) k
  have a : i+j=l := by exact_mod_cast e
  have b : child C u=child D u := F_instances (Nat.cast_injective (R:=ℝ) h) g
  rw [across,across,b,show l-i=j by omega,show l-j=i by omega,mul_comm]

theorem reflect_equal (p : 0<e) (hi : i≤l) (hj : j≤l)
    (n : C.card=m) (d : D.card=m) (pos : 0<m)
    (k : ∀ x a,response e l (anchor C u) (anchor D u) i (packetFn C u a) (packetFn D u a) x =
      response e l (anchor C u) (anchor D u) j (packetFn C u a) (packetFn D u a) x) :
    across (child C u) (child D u) l i=across (child C u) (child D u) l j := by
  rcases lt_trichotomy i j with z|z|z
  · exact reflect_of_lt p z hj n d pos k
  · rw [z]
  · exact (reflect_of_lt p z hi n d pos (fun x a => (k x a).symm)).symm

theorem Paired.off_diagonal (k : Paired s A B W u t A' B' V v h m b)
    (low : m≤b) (ne : nu A W≠nu B W)
    (x : Balanced A (restrict s u A) C)
    {f : α → β} (a : MapOn A (restrict s u A) A' (restrict t v A') f) :
    child A u=child A' v := by
  have g := k.p.placed low
  obtain ⟨i,hi,pi,si⟩ := g.coordinates g x (MapOn.self _ _)
  obtain ⟨j,hj,pj,sj⟩ := g.coordinates (k.q.placed low) x a
  rw [pi,pj]
  refine reflect_equal k.p.edge.1 hi hj (g.internal_size x)
    (g.internal_size (g.good.bisect x)) k.p.peak.pos ?_
  intro ξ a
  rw [← si,← sj,k.read ne (spot_open _ _)]


end
end Splits

#print axioms Splits.MapOn.self
#print axioms Splits.reflect_of_lt
#print axioms Splits.reflect_equal
#print axioms Splits.Paired.off_diagonal

