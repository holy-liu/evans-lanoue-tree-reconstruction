import Major

/-! For any set of largest arms with the same stem length, the selector
reads the sum of all exterior laws weighted by depth inside the removed
arm. This works in either centroid regime. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open DepthCut

theorem Good.mark_side (p : Good s W u) (k : 0<u C) (f : ℕ → ℝ) :
    branch s (s\C) (val W) (u C) (invTest (u C) f) = depthCount C u f := by
  unfold branch depthCount
  rw [Finset.sdiff_sdiff_eq_self (p.proper k).sub]
  refine sum_congr rfl fun i hi => ?_
  let d := root C (strip C u) {i}
  have h : val W (insert i (s\C))-val W (s\C) = ((u C+d:ℕ):ℝ) := by
    have r := p.restored (p.proper k) (singleton_subset_iff.mpr hi)
    rw [union_comm,singleton_union,root_stem k (singleton_subset_iff.mpr hi) (singleton_nonempty _)] at r
    rw [val,val,r,Nat.cast_add,add_sub_cancel_left]
  rw [h,show ((u C+d:ℕ):ℝ)-(u C:ℝ)=(d:ℝ) by rw [Nat.cast_add,add_sub_cancel_left]]
  simp only [invTest,Nat.floor_natCast]
  exact invert _ k _ _

def Consistent (s : Finset α) (u : Lengths α) (m e : ℕ) :=
  ∀ C ∈ big s u m, u C=e

def depthOut (s : Finset α) (W u : Lengths α) (m : ℕ) (f : ℕ → ℝ) (g : Record → ℝ) :=
  ∑ T ∈ big s u m,depthCount T u f*nu (s\T) W g

theorem Good.depth_read {e : ℕ} (p : Good s W u) (le : m≤s.card) (q : Consistent s u m e)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    selected s (val W) (cuts s u) id (val u) (s.card-m) (invTest e f) (fun _ => g)=
      ((s.card-m).factorial:ℝ)*depthOut s W u m f g := by
  unfold selected depthOut
  rw [p.opposite_sum rfl le _ (by
    intro T sub _ w
    rw [p.bound sub,w]
    simp [branch]),mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨sub,k,c⟩ := mem_big.mp hT
  rw [p.bound sdiff_subset,p.complement sub,← q T hT,p.mark_side k,integrate,
    card_sdiff_of_subset sub,c]
  ring

theorem Good.depth_transfer {e : ℕ} (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V)
    (lt : m<s.card) (two : 2≤m) (a : Consistent s u m e) (d : Consistent t v m e)
    (f : ℕ → ℝ) (g : Record → ℝ) : depthOut s W u m f g=depthOut t V v m f g := by
  have r : selected s (val W) (cuts s u) id (val u) (s.card-m)=
      selected t (val V) (cuts t v) id (val v) (s.card-m) :=
    DepthCut.transfer p.fit q.fit p.lam q.lam n ((same_nu n).mpr same) (s.card-m)
      (by omega) (by omega)
  have z := p.depth_read lt.le a f g
  rw [r,n,q.depth_read (by omega) d] at z
  exact (mul_left_cancel₀ (fact_ne _) z).symm

theorem Major.consistent (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    {e : ℕ} (l : u C=e) (r : u D=e) : Consistent s u m e := by
  intro T hT
  rw [x.both y,mem_insert,mem_singleton] at hT
  rcases hT with f|f
  · rw [f,l]
  · rw [f,r]

theorem Major.read_out (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (f : ℕ → ℝ) (g : Record → ℝ) :
    depthOut s W u m f g=depthCount C u f*nu (s\C) W g+depthCount D u f*nu (s\D) W g := by
  rw [depthOut,x.both y,sum_pair (x.diff y)]

theorem Major.exterior_law (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (st : u C=u D) (eq : u C=v C') (eq' : u D=v D')
    (l : Splits.D C u=Splits.D C' v) (r : Splits.D D u=Splits.D D' v)
    (ne : Splits.D C u≠Splits.D D u) : nu (s\C) W=nu (t\C') V := by
  obtain ⟨j,hj⟩ : ∃ j,(Splits.D C u).coeff j ≠ (Splits.D D u).coeff j := by
    by_contra! z
    exact ne (Polynomial.ext z)
  have n : ((Splits.D C u).coeff j:ℝ) ≠ ((Splits.D D u).coeff j:ℝ) :=
    fun e => hj (Rat.cast_injective e)
  have i := x.pos
  have o := x.high
  have w := x.peak.minor
  funext g
  have z := x.tree.depth_transfer a.tree (x.same_n a.toHalves) same (m:=m) (by omega)
    (by omega) (x.consistent y rfl st.symm) (a.consistent d eq.symm (by omega))
    (fun k => if k=j then 1 else 0) g
  rw [x.read_out y,a.read_out d] at z
  simp only [D_count,← l,← r] at z
  have b := congrFun (x.mix_eq a.toHalves same) g
  rw [x.double_out y,a.double_out d,← eq,← eq',← st,← mul_add,← mul_add] at b
  have t : (u C:ℝ)≠0 := by exact_mod_cast x.st.ne'
  exact (BalancedDepth.recover_half _ _ _ _ _ _ n.symm (mul_left_cancel₀ t b) (by linarith)).1


end
end Splits

#print axioms Splits.Good.mark_side
#print axioms Splits.Good.depth_read
#print axioms Splits.Good.depth_transfer
#print axioms Splits.Major.consistent
#print axioms Splits.Major.read_out
#print axioms Splits.Major.exterior_law

