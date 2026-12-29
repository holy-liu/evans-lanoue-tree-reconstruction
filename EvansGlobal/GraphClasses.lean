import Recovery
import HighGain
import SmallCases

/-! Unconditional graph theorems for the balanced equal-profile class
and for stars. Only the first tree is assumed to be in the class.
The second tree is arbitrary. Heights can be measured using span
increments; the central edge length is added to both profiles. -/

open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {a b : Finset (Leaf G)}

def ScalarChange (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (u : Sym2 V → ℕ) (f : ℝ → ℝ) :=
  ∀ S : Finset (Sym2 V), (∀ e ∈ S,e ∈ G.edgeSet) →
    f (∑ e ∈ S,ℓ e)=∑ e ∈ S,castLen u e

theorem change_gap {u : Sym2 V → ℕ} {f : ℝ → ℝ} (p : ScalarChange G ℓ u f) (h : b ⊆ a) :
    f (metric G ℓ a - metric G ℓ b)=(spans G u a:ℝ)-(spans G u b:ℝ) := by
  have k := sub_edges G h
  have e := p (edges G a\edges G b) (fun _ he => actual G (mem_sdiff.mp he).1)
  rw [sum_sdiff_eq_sub k,sum_sdiff_eq_sub k] at e
  rw [metric_eq,metric_eq,e]
  simp [spans,castLen]

theorem via_integer (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (law : lengthLaw G ℓ=lengthLaw H m)
    (recover : ∀ (u : Sym2 V → ℕ) (f : ℝ → ℝ), IsReducedTree G (castLen u) →
      ScalarChange G ℓ u f →
      ∀ {Y : Type} [DecidableEq Y] [Nonempty Y] {t : Finset Y} {R v : Lengths Y},
      Good t R v → (univ : Finset (Leaf G)).card=t.card →
      nu univ (spans G u)=nu t R → Same univ (splitWeights G u) t v) :
    rigid G ℓ H m := by
  obtain ⟨u,v,_,_,p,q,r,eq,f,cert⟩ := transport _ _ _ _ g h law
  obtain ⟨k,z⟩ := extract _ _ _ _ p q r
  have x : (univ : Finset (Leaf G)).card=(univ : Finset (Leaf H)).card := by simpa using k
  have : Nonempty (Leaf H) := Fintype.card_pos_iff.mp ((by decide : 0<2).trans_le h.2.1)
  have t := recover u f p cert (graph_good q) x ((same_nu x).mp (by
    unfold Splits.law;rw [real_spans,real_spans];exact z))
  obtain ⟨σ,d⟩ := t.equiv
  obtain ⟨φ,y⟩ := rigid_of_weights p q σ d
  exact ⟨φ,fun e he => ((eq e he _ (φ.map_mem_edgeSet_iff.mpr he)).mp (y e he).symm).symm⟩

def LeafSide (G : SimpleGraph V) [DecidableRel G.Adj] (a : Finset (Leaf G)) : Prop :=
  ∃ e ∈ G.edgeSet, ∃ U, Side G e U ∧ ∀ x : Leaf G, x ∈ a ↔ x.val ∈ U

theorem split_pos {u : Sym2 V → ℕ} (g : IsReducedTree G (castLen u)) :
    LeafSide G a ↔ 0<splitWeights G u a := by
  constructor
  · rintro ⟨e,he,U,h,z⟩
    obtain ⟨i,hi,ei,zi⟩ := zone_of_side g.1 he h
    have k : a=leavesIn G i := by ext x;rw [z,mem_leavesIn,zi]
    rw [k,weight_exact g hi,ei]
    exact (Nat.cast_pos (α:=ℝ)).mp (g.2.2.2 e he)
  · intro p
    obtain ⟨_,i,hi,y⟩ := ((as_system g).active _ _).mp p
    rw [inter_univ] at y
    exact ⟨i.1,actual G (mem_product.mp hi).1,zone G i,zone_ok G g.1 hi,
      fun x => by rw [← y,mem_leavesIn]⟩

def increment (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (a : Finset (Leaf G)) (i : Leaf G) :=
  metric G ℓ (insert i (univ\a))-metric G ℓ (univ\a)

def EqualProfiles (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (a : Finset (Leaf G)) : Prop :=
  ∀ f : ℝ → ℝ, (∑ i ∈ a, f (increment G ℓ a i)) =
    ∑ i ∈ univ\a, f (increment G ℓ (univ\a) i)

theorem profile_cert {u : Sym2 V → ℕ} {f : ℝ → ℝ} (p : ScalarChange G ℓ u f)
    (g : IsReducedTree G (castLen u)) (k : 2<(univ : Finset (Leaf G)).card)
    (x : Balanced univ (splitWeights G u) a) (m : EqualProfiles G ℓ a) :
    D a (splitWeights G u)=D (univ\a) (splitWeights G u) := by
  let d := splitWeights G u
  have h := graph_good g
  have b := h.bisect x
  have w := h.complement (subset_univ a)
  have elem {B : Finset (Leaf G)} (z : Balanced univ d B) {i : Leaf G} (hi : i∈B) :
      f (increment G ℓ B i)=(d B:ℝ)+(depths B d i:ℝ) := by
    rw [increment,change_gap p (subset_insert _ _),h.across k z hi,Nat.cast_add,
      Nat.cast_add,add_sub_cancel_right]
    rfl
  apply Polynomial.ext
  intro j
  let χ (i : ℕ) : ℝ := if i=j then 1 else 0
  let ψ (w : ℝ) := χ ⌊f w - (d a:ℝ)⌋₊
  have t {B : Finset (Leaf G)} (z : Balanced univ d B) (e : d B=d a) :
      (∑ i ∈ B,ψ (increment G ℓ B i))=depthCount B d χ := by
    refine sum_congr rfl fun i hi => ?_
    simp only [ψ,elem z hi,e,add_sub_cancel_left,Nat.floor_natCast]
    rfl
  have q := m ψ
  rw [t x rfl,t b w] at q
  unfold χ at q
  rw [D_count,D_count] at q
  exact Rat.cast_injective q

/-- A graph theorem with arbitrary positive real edge lengths. -/
theorem equal_profiles (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (law : lengthLaw G ℓ=lengthLaw H m) (x : LeafSide G a)
    (ha : a.card*2=Fintype.card (Leaf G)) (d : EqualProfiles G ℓ a) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet,m (Sym2.map φ e)=ℓ e := by
  apply via_integer g h law
  intro u f p c Y _ _ t R v q n same
  have s := graph_good p
  have j : 2≤(univ : Finset (Leaf G)).card := by rw [card_univ];exact g.2.1
  rcases j.eq_or_lt with k|k
  · exact s.two_unique q k.symm (n.symm.trans k.symm) same
  have z : Balanced univ (splitWeights G u) a :=
    ⟨(split_pos p).mp x,by rw [ha,card_univ]⟩
  exact s.equal_depths q n same k z (profile_cert c p k z d)

/-- All splits of a star have one singleton side. -/
def Star (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a, LeafSide G a → a.card=1 ∨ (univ\a).card=1

theorem star (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (law : lengthLaw G ℓ=lengthLaw H m) (x : Star G) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet,m (Sym2.map φ e)=ℓ e := by
  apply via_integer g h law
  intro u f p _ Y _ _ t R v q n same
  have s := graph_good p
  have j : 2≤(univ : Finset (Leaf G)).card := by rw [card_univ];exact g.2.1
  rcases j.eq_or_lt with k|k
  · exact s.two_unique q k.symm (n.symm.trans k.symm) same
  have small (A : Finset (Leaf G)) (z : 0<splitWeights G u A) :
      A.card=1 ∨ (univ : Finset (Leaf G)).card-A.card=1 := by
    have l := x _ ((split_pos p).mpr z)
    rwa [card_sdiff_of_subset (subset_univ _)] at l
  have ctr : Central univ (splitWeights G u) := by
    intro A z
    have := small A z.1
    have y := z.2
    omega
  obtain ⟨r,tall⟩ := s.peak k
  obtain ⟨A,hA⟩ := tall.seen
  obtain ⟨_,pa,sz⟩ := mem_big.mp hA
  have := small A pa
  have lt := tall.minor
  have z : r=1 := by omega
  rw [z] at tall
  exact tall.star s q n same ctr

end
end ELModel

#print axioms ELModel.change_gap
#print axioms ELModel.via_integer
#print axioms ELModel.split_pos
#print axioms ELModel.profile_cert
#print axioms ELModel.equal_profiles
#print axioms ELModel.star

