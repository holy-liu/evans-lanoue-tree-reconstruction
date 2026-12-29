import RealSplits

/-! Counts of actual centroid arms. Each arm is encoded by all enumerations
of its leaves and all weights in the resulting rooted hierarchy. The
balanced edge is rooted at its midpoint, so its stem weight is halved.
The split alignment theorem matches every arm at once. -/
open Finset
namespace CenterCounts
noncomputable section

variable {α β : Type}
abbrev Weights (α : Type) := Finset α → ℝ

def toward [Fintype α] (w : Weights α) (A : Finset α) : ℝ :=
  if 2*A.card < Fintype.card α then w A
  else if 2*A.card = Fintype.card α then w A/2 else 0

def Arm (w : Weights α) (A : Finset α) : Prop :=
  0 < w A ∧ ∀ B, 0 < w B → A ⊆ B → A=B

abbrev Presentation := Σ n : ℕ, Finset (Fin n) → ℝ
abbrev ArmType := Set Presentation

def code (w : Weights α) (A : Finset α) : ArmType :=
  {p | ∃ τ : Fin p.1 ↪ α, univ.map τ=A ∧ ∀ S,p.2 S=w (S.map τ)}

theorem code_nonempty (w : Weights α) (A : Finset α) : (code w A).Nonempty := by
  let e := (Fintype.equivFin (↥A)).symm
  let τ := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  refine ⟨⟨_,fun S => w (S.map τ)⟩,τ,?_,fun _ => rfl⟩
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).2
  · intro hx
    obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,mem_univ _,congrArg Subtype.val h⟩

theorem same_tables {w : Weights α} {v : Weights β} {A : Finset α} {B : Finset β}
    (h : code w A=code v B) :
    ∃ (n : ℕ) (e : Fin n ↪ α) (f : Fin n ↪ β),
      univ.map e=A ∧ univ.map f=B ∧ ∀ S : Finset (Fin n),w (S.map e)=v (S.map f) := by
  obtain ⟨p,hp⟩ := code_nonempty w A
  have hq : p ∈ code v B := h ▸ hp
  obtain ⟨e,he,se⟩ := hp
  obtain ⟨f,hf,sf⟩ := hq
  exact ⟨_,e,f,he,hf,fun S => (se S).symm.trans (sf S)⟩

def Aligned (w : Weights α) (v : Weights β) (σ : α ≃ β) : Prop :=
  ∀ A,w A=v (A.map σ.toEmbedding)

variable {w : Weights α} {v : Weights β} {σ : α ≃ β}

theorem back (σ : α ≃ β) (A : Finset α) :
    (A.map σ.toEmbedding).map σ.symm.toEmbedding=A := by
  ext x
  simp [Finset.mem_map_equiv]

theorem Aligned.reverse (h : Aligned w v σ) : Aligned v w σ.symm := by
  intro B
  rw [h]
  exact congrArg v (back σ.symm B).symm

theorem Aligned.arm (h : Aligned w v σ) {A : Finset α} (a : Arm w A) :
    Arm v (A.map σ.toEmbedding) := by
  refine ⟨by rw [← h];exact a.1,fun B b sub => ?_⟩
  have k : (A.map σ.toEmbedding).map σ.symm.toEmbedding ⊆ B.map σ.symm.toEmbedding :=
    map_subset_map.mpr sub
  rw [back] at k
  rw [h.reverse] at b
  have e := congrArg (Finset.map σ.toEmbedding) (a.2 _ b k)
  exact e.trans (back σ.symm B)

theorem Aligned.includes (h : Aligned w v σ) (A : Finset α) :
    code w A ⊆ code v (A.map σ.toEmbedding) := by
  rintro p ⟨e,he,t⟩
  refine ⟨e.trans σ.toEmbedding,by rw [← map_map,he],fun S => ?_⟩
  rw [t,h,map_map]

theorem Aligned.match_code (h : Aligned w v σ) (A : Finset α) :
    code w A=code v (A.map σ.toEmbedding) := by
  apply Set.Subset.antisymm (h.includes A)
  have k := h.reverse.includes (A.map σ.toEmbedding)
  rwa [back] at k

variable [Fintype α] [Fintype β]

theorem Aligned.inward (h : Aligned w v σ) : Aligned (toward w) (toward v) σ := by
  intro A
  simp only [toward,card_map,Fintype.card_congr σ,h A]

def armsOf (w : Weights α) (c : ArmType) : Finset (Finset α) := by
  classical
  exact univ.filter (fun A => Arm w A ∧ code w A=c)

theorem armsOf_iff {c : ArmType} {A : Finset α} :
    A ∈ armsOf w c ↔ Arm w A ∧ code w A=c := by
  classical
  simp [armsOf]

theorem Aligned.mem (h : Aligned w v σ) {c : ArmType} {A : Finset α}
    (a : A ∈ armsOf w c) : A.map σ.toEmbedding ∈ armsOf v c := by
  obtain ⟨a,e⟩ := armsOf_iff.mp a
  exact armsOf_iff.mpr ⟨h.arm a,(h.match_code A).symm.trans e⟩

theorem Aligned.count (h : Aligned w v σ) (c : ArmType) :
    (armsOf w c).card=(armsOf v c).card := by
  exact card_bij' (fun A _ => A.map σ.toEmbedding) (fun B _ => B.map σ.symm.toEmbedding)
    (fun _ a => h.mem a) (fun _ b => h.reverse.mem b)
    (fun A _ => back σ A) (fun B _ => back σ.symm B)

end
end CenterCounts
open CenterCounts

open SimpleGraph Finset Splits
namespace ELModel
noncomputable section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {u : Sym2 V → ℕ} {v : Sym2 W → ℕ} {A : Finset (Leaf G)}

def armCount (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) (c : ArmType) : ℕ :=
  (armsOf (toward (splitReal G ℓ)) c).card

theorem feasible_counts (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (observed : lengthLaw G ℓ=lengthLaw H m) :
    armCount G ℓ=armCount H m := by
  obtain ⟨σ,e⟩ := split_alignment g h observed
  exact funext (Aligned.count (Aligned.inward (σ := σ) e))

theorem feasible_kernel (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (observed : lengthLaw G ℓ=lengthLaw H m) {E : Type*} [AddCommGroup E]
    (T : Finset ArmType) (target : ArmType → E) :
    ∑ c ∈ T, ((armCount G ℓ c:ℤ) - armCount H m c) • target c = 0 := by
  simp [feasible_counts g h observed]

end
end ELModel

#print axioms CenterCounts.code_nonempty
#print axioms CenterCounts.same_tables
#print axioms CenterCounts.back
#print axioms CenterCounts.Aligned.reverse
#print axioms CenterCounts.Aligned.arm
#print axioms CenterCounts.Aligned.includes
#print axioms CenterCounts.Aligned.match_code
#print axioms CenterCounts.Aligned.inward
#print axioms CenterCounts.armsOf_iff
#print axioms CenterCounts.Aligned.mem
#print axioms CenterCounts.Aligned.count

#print axioms ELModel.feasible_counts
#print axioms ELModel.feasible_kernel

