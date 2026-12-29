import Placement
import JointProduct

/-! A common coordinate system on the balanced edge of an unrooted
half. Its two rooted endpoint laws do not depend on the attachment. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open RootBranch EdgeLoss
variable {r : Lengths α} {w : Lengths β} {f : α → β}

theorem MapOn.mass (a : MapOn s u t v f) : massRoot s u=massRoot t v := by
  rw [massRoot,massRoot,a.root_eq (Finset.Subset.refl _),a.onto]

theorem MapOn.instances (a : MapOn s u t v f) : Splits.instances s u=Splits.instances t v := by
  funext j
  refine a.sum_subsets _ _ fun T hT => ?_
  rw [a.size_sub hT,a.mass,a.root_eq hT]

theorem Placed.local_map (p : Placed A W u r m) (q : Placed A' V v w m)
    (x : Balanced A r C) (a : MapOn A r A' w f) :
    MapOn C (strip C u) (C.image f) (strip (C.image f) v) f := by
  have sub := (p.good.proper x.1).sub
  refine ⟨a.injSub sub,rfl,?_⟩
  intro T k
  by_cases z : T=C
  · simp [z,strip]
  have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨k,z⟩)
  have eq := x.2
  have e := a.size_sub (k.trans sub)
  have d := a.size_sub sub
  have i : T.image f≠C.image f := fun t => by rw [t,d] at e;omega
  rw [strip,strip,if_neg z,if_neg i,p.agree (k.trans sub) (by omega),a.eq T (k.trans sub),
    q.agree (a.on_sub (k.trans sub)) (by rw [← a.size];omega)]

theorem Placed.sum_sides (p : Placed A W u r m) (x : Balanced A r C)
    (e : ℕ) (j : LossTest) :
    signal A u m e j=pulse C u e (u (A\C)) j+pulse (A\C) u e (u C) j := by
  have k := p.good.proper x.1
  let y (T : Finset α) := pulse (A\T) u e (strip A u T) j
  have z (T : Finset α) (n : strip A u T=0) : y T=0 := by simp [y,n,pulse,charge]
  have t := p.internal_size x
  have b : (∑ T ∈ A.powersetCard C.card,y T)=y C+y (A\C) := by
    apply p.good.halves x
    intro T sub d
    apply z
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,p.form.empty]
    by_cases l : T=A
    · simp [l,strip]
    have pr : Proper A T := ⟨h,Finset.ssubset_iff_subset_ne.mpr ⟨sub,l⟩⟩
    rw [unstrip pr (Finset.Subset.refl _)]
    rw [p.edge_sum pr] at d
    omega
  rw [t,sum_big A u m y (by intro T _ _ n;exact z _ (by simp [strip,n]))] at b
  have e' : signal A u m e j=∑ T ∈ big A u m,y T := by
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨_,_,sz⟩ := mem_big.mp hT
    have n : T≠A := by
      intro l;rw [l] at sz;have := k.lt;omega
    simp [y,strip,n]
  rw [e',b]
  simp only [y,unstrip k (Finset.Subset.refl _),unstrip k.opp (Finset.Subset.refl _),
    Finset.sdiff_sdiff_eq_self k.sub,add_comm]

theorem F_with_stem (A : Finset α) (u : Lengths α) :
    F A u=1+Z (u A)*(child A u-1) :=
  gen_stem _ _ _ _ (root_empty _ _) (root_empty _ _) fun _ k n =>
    (strip_shift _ _ k n).trans (Nat.add_comm _ _)

def across (X Y : P) (l i : ℕ) :=
  (1+Z i*(X-1))*(1+Z (l-i)*(Y-1))

def anchor (C : Finset α) (u : Lengths α) := massRoot C (strip C u)
def packetFn (C : Finset α) (u : Lengths α) := instances C (strip C u)

def AtPlace (A : Finset α) (u : Lengths α) (m : ℕ) (C D : Finset β) (v : Lengths β) (l i : ℕ) :=
  i≤l ∧ child A u=across (child C v) (child D v) l i ∧
    ∀ (e : ℕ) (x : ℝ) (j : LossProbe),
    signal A u m e (spot x j)=response e l (anchor C v) (anchor D v) i
      (packetFn C v j) (packetFn D v j) x

theorem Placed.coordinates (p : Placed A W u r m) (q : Placed A' V v w m)
    (x : Balanced A r C) (a : MapOn A r A' w f) :
    ∃ i, AtPlace A' v m C (A\C) u (r C) i := by
  have k := (p.good.proper x.1).sub
  have y := a.balanced p.good x
  have z := q.good.proper y.1
  have g := p.local_map q x a
  have d := p.local_map q (p.good.bisect x) a
  rw [a.diff k] at d
  have dist : r C=v (C.image f)+v (A'\C.image f) := by rw [a.eq C k,q.edge_sum z]
  refine ⟨v (C.image f),by omega,?_,?_⟩
  · rw [q.mul y,F_with_stem,F_with_stem (A'\_),across,dist,Nat.add_sub_cancel_left]
    unfold child
    rw [g.F_eq,d.F_eq]
  · intro e ξ j
    rw [q.sum_sides y,pulse_spot,pulse_spot,strip_mass z.1,strip_mass z.opp.1,
      strip_instances (C.image f) v,strip_instances (A'\C.image f) v,
      ← g.mass,← d.mass,← g.instances,← d.instances,dist]
    simp only [response,anchor,packetFn,Nat.cast_add,add_sub_cancel_left]


end
end Splits

#print axioms Splits.MapOn.mass
#print axioms Splits.MapOn.instances
#print axioms Splits.Placed.local_map
#print axioms Splits.Placed.sum_sides
#print axioms Splits.F_with_stem
#print axioms Splits.Placed.coordinates

