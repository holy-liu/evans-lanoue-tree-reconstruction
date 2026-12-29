import CutLaw
import Centroid
import GlobalProduct
import ObserveGen

/-! The maximal strict side size can be read from the law. For a unique
centroid these sides are exactly the largest top-level branches. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Polynomial RootBranch
variable {m : ℕ}

def big (s : Finset α) (u : Lengths α) (m : ℕ) :=
  (cuts s u).filter fun A => A.card=m

structure Peak (s : Finset α) (u : Lengths α) (m : ℕ) : Prop where
  pos : 0<m
  minor : m*2<s.card
  seen : (big s u m).Nonempty
  maximal : ∀ A, 0<u A → A.card*2<s.card → A.card ≤ m

omit [DecidableEq α] in
theorem mem_big : a ∈ big s u m ↔ a ⊆ s ∧ 0<u a ∧ a.card=m := by
  simp [big,mem_cuts,and_assoc]

theorem Good.peak (p : Good s W u) (n : 2<s.card) : ∃ m, Peak s u m := by
  let B := (cuts s u).filter (fun a => a.card*2<s.card)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<s.card)
  have w : {x} ∈ B := mem_filter.mpr ⟨(p.active _).mpr (p.pendant n.le hx),by simpa using n⟩
  obtain ⟨a,h,k⟩ := B.exists_max_image Finset.card ⟨_,w⟩
  obtain ⟨hA,j⟩ := mem_filter.mp h
  have z := p.proper ((p.active _).mp hA)
  exact ⟨a.card,card_pos.mpr z.1,j,⟨a,mem_filter.mpr ⟨hA,rfl⟩⟩,
    fun b hb b' => k b (mem_filter.mpr ⟨(p.active _).mpr hb,b'⟩)⟩

theorem Peak.transfer (x : Peak s u m) (p : Good s W u) (q : Good t V v)
    (n : s.card=t.card) (same : nu s W=nu t V) : Peak t v m := by
  refine ⟨x.pos,x.minor.trans_eq n,?_,?_⟩
  · obtain ⟨a,h⟩ := x.seen
    obtain ⟨_,k,c⟩ := mem_big.mp h
    obtain ⟨b,l,d⟩ := p.other q n same k
    exact ⟨b,mem_big.mpr ⟨(q.proper l).sub,l,d.trans c⟩⟩
  · intro b k r
    obtain ⟨a,e,d⟩ := q.other p n.symm same.symm k
    exact d.ge.trans (x.maximal a e (by rw [d,n];exact r))

omit [DecidableEq α] in
theorem short_pos (s : Finset α) (u : Lengths α) (A : Finset α) :
    0<short s u A ↔ A.card*2<s.card ∧ 0<u A := by
  unfold short
  split <;> simp_all

theorem Peak.bound (x : Peak s u m) : Bound s (short s u) m := by
  intro a ha
  obtain ⟨p,q⟩ := (short_pos s u _).mp (arm_pos ha)
  exact x.maximal _ q p

theorem Peak.tops (x : Peak s u m) :
    big s u m=(arms s (short s u)).filter fun A => A.card=m := by
  ext A
  rw [mem_big,mem_filter]
  constructor
  · rintro ⟨l,p,c⟩
    refine ⟨mem_arms.mpr ⟨l,(short_pos _ _ _).mpr ⟨by rw [c];exact x.minor,p⟩,?_⟩,c⟩
    intro B _ k ab
    obtain ⟨z,q⟩ := (short_pos _ _ _).mp k
    exact eq_of_subset_of_card_le ab ((x.maximal B q z).trans_eq c.symm)
  · rintro ⟨h,i⟩
    exact ⟨arm_sub h,((short_pos _ _ _).mp (arm_pos h)).2,i⟩

theorem Peak.arm (x : Peak s u m) (ha : a ∈ big s u m) : a ∈ arms s (short s u) := by
  rw [x.tops] at ha;exact (mem_filter.mp ha).1

omit [DecidableEq α] in
theorem Peak.weight (x : Peak s u m) (ha : a ∈ big s u m) : short s u a = u a := by
  exact if_pos (by rw [(mem_big.mp ha).2.2];exact x.minor)

theorem Peak.congr (x : Peak s u m) (ha : a ∈ big s u m) :
    F a (short s u)=F a u := by
  apply F_congr
  intro B hB
  have z := card_le_card hB
  have i := (mem_big.mp ha).2.2
  have y := x.minor
  exact if_pos (by omega)

theorem Peak.dvd (x : Peak s u m) (p : Good s W u) (ha : a ∈ big s u m) :
    F a u ∣ F s (short s u) := by
  have n : 2<s.card := by have := x.pos;have := x.minor;omega
  rw [← x.congr ha,(p.trimmed n).expand]
  exact dvd_prod_of_mem _ (x.arm ha)

theorem Peak.common [Nonempty β] {c : Finset β} (x : Peak s u m)
    (p : Good s W u) (q : Good t V v) (n : s.card=t.card) (same : nu s W=nu t V)
    (ctr : Central s u) (ha : a ∈ big s u m) (hc : c ∈ big t v m) (e : F a u=F c v) :
    Same s u t v := by
  have k : 2<s.card := by have := x.pos;have := x.minor;omega
  have l := k.trans_eq n
  have y := x.transfer p q n same
  have d := p.central_transfer q n same ctr
  refine center_unique p q k l ctr d ?_
  apply common_factor (p.layout (p.centroid k ctr)) (q.layout (q.centroid l d))
    x.bound y.bound (gen_eq n same) (F a u) ?_ (F_normal _ _).value (x.dvd p ha)
  · rw [e];exact y.dvd q hc
  · rw [F_degree,(mem_big.mp ha).2.2]

end
end Splits

#print axioms Splits.mem_big
#print axioms Splits.Good.peak
#print axioms Splits.Peak.transfer
#print axioms Splits.short_pos
#print axioms Splits.Peak.bound
#print axioms Splits.Peak.tops
#print axioms Splits.Peak.arm
#print axioms Splits.Peak.weight
#print axioms Splits.Peak.congr
#print axioms Splits.Peak.dvd
#print axioms Splits.Peak.common

