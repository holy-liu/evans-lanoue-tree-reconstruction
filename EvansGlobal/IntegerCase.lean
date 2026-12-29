import GraphCuts
import EdgeReduction

/-! The positive-integer and positive-real versions of the graph question
are equivalent. In particular, a collision of joint laws yields an integer
collision with the original graphs, and with no new edge isometries. -/
open Finset SimpleGraph PermutationLaw
namespace ELModel
noncomputable section
open scoped Classical

theorem encode_sums {α : Type} [Fintype α] (x : α → ℝ) (p : ∀ i, 0<x i) :
    ∃ (w : α → ℕ) (f : ℝ → ℝ), (∀ i,0<w i) ∧
      (∀ s : Finset α, f (∑ a ∈ s,x a) = ∑ a ∈ s,(w a:ℝ)) ∧
      (∀ i j, (w i:ℝ)=(w j:ℝ) ↔ x i=x j) := by
  obtain ⟨w,pos,eq,_⟩ := EdgeReduction.integer_lengths x p
  let f (r : ℝ) := if h : ∃ s : Finset α, ∑ a ∈ s, x a = r then
      ((∑ a ∈ h.choose, w a : ℕ) : ℝ) else 0
  refine ⟨w,f,pos,?_,?_⟩
  · intro s
    have h : ∃ t : Finset α, ∑ a ∈ t,x a = ∑ a ∈ s,x a := ⟨s,rfl⟩
    rw [show f _ = ((∑ a ∈ h.choose, w a : ℕ) : ℝ) from dif_pos h,
        (eq _ _).mp h.choose_spec,Nat.cast_sum]
  · intro i j
    simpa using (eq {i} {j}).symm

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
variable (H : SimpleGraph W) [DecidableRel H.Adj] (m : Sym2 W → ℝ)

theorem push_length (d : Sym2 V → ℝ) (f : ℝ → ℝ)
    (p : ∀ s : Finset (Leaf G), f (metric G ℓ s) = metric G d s) :
    lengthLaw G d = (lengthLaw G ℓ).map (List.map f) := by
  rw [← law_eq,← law_eq]
  unfold distribution
  rw [PMF.map_comp]
  congr 1
  funext σ
  simp [data,listForm,List.map_map,Function.comp_def,FirstCut.trace,p]

omit [DecidableEq V] in
theorem push_integer {α : Type} (i : Sym2 V ↪ α) (x : α → ℝ) (w : α → ℕ) (f : ℝ → ℝ)
    (a : ∀ e ∈ G.edgeSet, x (i e)=ℓ e)
    (p : ∀ s : Finset α, f (∑ b ∈ s,x b)=∑ b ∈ s,(w b:ℝ)) :
    ∀ s : Finset (Leaf G), f (metric G ℓ s) = metric G (fun e => (w (i e):ℝ)) s := by
  intro s
  have b := p ((edges G s).map i)
  rw [sum_map,sum_map] at b
  have k : (∑ e ∈ edges G s,x (i e))=∑ e ∈ edges G s,ℓ e :=
    sum_congr rfl fun e he => a e (actual G he)
  rw [metric_eq,metric_eq,← k,b]

def rigid (G : SimpleGraph V) (ℓ : Sym2 V → ℝ)
    (H : SimpleGraph W) (m : Sym2 W → ℝ) : Prop :=
  ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, m (Sym2.map φ e)=ℓ e

def castLen {A : Type} (d : Sym2 A → ℕ) : Sym2 A → ℝ := fun e => (d e:ℝ)

theorem transport (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (law : lengthLaw G ℓ=lengthLaw H m) :
    ∃ (u : Sym2 V → ℕ) (v : Sym2 W → ℕ),
      (∀ i, 0<u i) ∧ (∀ i, 0<v i) ∧
      IsReducedTree G (castLen u) ∧ IsReducedTree H (castLen v) ∧
      lengthLaw G (castLen u)=lengthLaw H (castLen v) ∧
      (∀ e ∈ G.edgeSet, ∀ d ∈ H.edgeSet,
        castLen u e=castLen v d ↔ ℓ e=m d) ∧
      ∃ f : ℝ → ℝ, ∀ S : Finset (Sym2 V), (∀ e ∈ S,e ∈ G.edgeSet) →
        f (∑ e ∈ S,ℓ e)=∑ e ∈ S,castLen u e := by
  let A := Sym2 V ⊕ Sym2 W
  let i : Sym2 V ↪ A := ⟨Sum.inl,Sum.inl_injective⟩
  let j : Sym2 W ↪ A := ⟨Sum.inr,Sum.inr_injective⟩
  let x : A → ℝ := Sum.elim (fun e => if e ∈ G.edgeSet then ℓ e else 1)
    (fun e => if e ∈ H.edgeSet then m e else 1)
  have a (e) (he : e ∈ G.edgeSet) : x (i e) = ℓ e := if_pos he
  have b (e) (he : e ∈ H.edgeSet) : x (j e) = m e := if_pos he
  have pos : ∀ q,0<x q := by
    intro q
    cases q with
    | inl e =>
      by_cases z : e ∈ G.edgeSet
      · exact (a e z).symm ▸ g.2.2.2 e z
      · simp [x,z]
    | inr e =>
      by_cases z : e ∈ H.edgeSet
      · exact (b e z).symm ▸ h.2.2.2 e z
      · simp [x,z]
  obtain ⟨w,f,wp,sum,eq⟩ := encode_sums x pos
  refine ⟨w ∘ i,w ∘ j,fun e => wp _,fun e => wp _,
    ⟨g.1,g.2.1,g.2.2.1,fun e _ => Nat.cast_pos.mpr (wp _)⟩,
    ⟨h.1,h.2.1,h.2.2.1,fun e _ => Nat.cast_pos.mpr (wp _)⟩,?_,?_,?_⟩
  · have r := push_length G ℓ (castLen (w ∘ i)) f (push_integer G ℓ i x w f a sum)
    have t := push_length H m (castLen (w ∘ j)) f (push_integer H m j x w f b sum)
    rw [r,t,law]
  · intro e he d hd
    exact (eq (i e) (j d)).trans (by rw [a e he,b d hd])
  · refine ⟨f,fun S sub => ?_⟩
    have y := sum (S.map i)
    rw [sum_map,sum_map] at y
    have c : (∑ e ∈ S,x (i e))=∑ e ∈ S,ℓ e := sum_congr rfl fun e he => a _ (sub e he)
    rw [c] at y
    exact y

def IntegerCase : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (P : SimpleGraph A) [DecidableRel P.Adj]
    (a : Sym2 A → ℕ) {B : Type} [Fintype B] [DecidableEq B] (Q : SimpleGraph B)
    [DecidableRel Q.Adj] (b : Sym2 B → ℕ),
    (∀ i, 0<a i) → (∀ i, 0<b i) →
    IsReducedTree P (castLen a) → IsReducedTree Q (castLen b) →
    lengthLaw P (castLen a) = lengthLaw Q (castLen b) →
    rigid P (castLen a) Q (castLen b)

def RealCase : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (P : SimpleGraph A) [DecidableRel P.Adj]
    (a : Sym2 A → ℝ) {B : Type} [Fintype B] [DecidableEq B] (Q : SimpleGraph B)
    [DecidableRel Q.Adj] (b : Sym2 B → ℝ),
    IsReducedTree P a → IsReducedTree Q b → lengthLaw P a = lengthLaw Q b →
    rigid P a Q b

theorem reduction : RealCase ↔ IntegerCase := by
  constructor
  · intro real A _ _ P _ a B _ _ Q _ b _ _
    exact real P _ Q _
  · intro nat A _ _ P _ a B _ _ Q _ b g h l
    obtain ⟨u,v,u0,v0,g',h',l',eq,_⟩ := transport P a Q b g h l
    obtain ⟨φ,hφ⟩ := nat P u Q v u0 v0 g' h' l'
    refine ⟨φ,fun e he => ?_⟩
    exact ((eq e he _ (φ.map_mem_edgeSet_iff.mpr he)).mp (hφ e he).symm).symm

end
end ELModel

#print axioms ELModel.encode_sums
#print axioms ELModel.push_length
#print axioms ELModel.push_integer
#print axioms ELModel.transport
#print axioms ELModel.reduction

