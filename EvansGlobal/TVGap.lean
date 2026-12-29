import RecordEvents
import Reconstruction

/-! A quantitative consequence for exact record probabilities. The
separating event tests a parity of coordinate equalities. -/
namespace ELModel
open RecordGap Finset FirstCut UniformOrders PermutationLaw
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
variable {H : SimpleGraph W} [DecidableRel H.Adj] {m : Sym2 W → ℝ}
variable {n : ℕ}

theorem sign_test (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (cs : Fintype.card (Leaf G)=n) (ct : Fintype.card (Leaf H)=n)
    (ne : lengthLaw G ℓ≠lengthLaw H m) :
    ∃ B ⊆ times n, ∃ x, (2:ℝ)^n ≤ 2*|statistic G ℓ (fun y => coin B x (pad n y)) -
      statistic H m (fun y => coin B x (pad n y))| := by
  obtain ⟨x,z⟩ := separated_event cs ct ne
  obtain ⟨B,sub,b⟩ := gap (card_univ.trans cs) (card_univ.trans ct) (time_le n) z
  exact ⟨B,sub,x,by rw [stat_pad g cs,stat_pad h ct];exact b⟩

def flag (E : Set (List ℝ)) (z : List ℝ) : ℝ := by
  classical
  exact if z ∈ E then 1 else 0

def probability (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (E : Set (List ℝ)) : ℝ :=
  statistic G ℓ (flag E) / ((Fintype.card (Leaf G)).factorial:ℝ)

def parityEvent (n : ℕ) (B : Finset ℕ) (x : Record) : Set (List ℝ) :=
  {z | coin B x (pad n z)=1}

theorem sign_stat (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ)
    (cs : Fintype.card (Leaf G)=n) (B : Finset ℕ) (x : Record) :
    statistic G ℓ (fun y => coin B x (pad n y)) =
      2*statistic G ℓ (flag (parityEvent n B x)) - (n.factorial:ℝ) := by
  have e (z : List ℝ) : coin B x (pad n z)=2*flag (parityEvent n B x) z-1 := by
    have h := magnitude B x (pad n z)
    rw [flag,parityEvent,Set.mem_ofPred_eq]
    split
    · next eq => rw [eq];norm_num
    · next ne =>
        rcases abs_choice (coin B x (pad n z)) with hx|hx
        · exact (ne (hx.symm.trans h)).elim
        · linarith
  unfold statistic
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,number,← cs]

theorem tv_gap (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (cs : Fintype.card (Leaf G)=n) (ct : Fintype.card (Leaf H)=n)
    (ne : lengthLaw G ℓ≠lengthLaw H m) :
    ∃ B ⊆ times n, ∃ x, (2:ℝ)^(n-2)/n.factorial ≤
      |probability G ℓ (parityEvent n B x) - probability H m (parityEvent n B x)| := by
  obtain ⟨B,sub,x,b⟩ := sign_test g h cs ct ne
  have z := g.2.1.trans_eq cs
  rw [sign_stat G ℓ cs,sign_stat H m ct,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  have fact : (2:ℝ)^n=2*(2*2^(n-2)) := by
    calc
      (2:ℝ)^n = (2:ℝ)^(2+(n-2)) := by rw [Nat.add_sub_of_le z]
      _ = 2*(2*2^(n-2)) := by rw [pow_add];ring
  rw [fact] at b
  refine ⟨B,sub,x,?_⟩
  rw [probability,probability,cs,ct,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ)≤n.factorial)]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem stable_reconstruction (g : IsReducedTree G ℓ) (h : IsReducedTree H m)
    (cs : Fintype.card (Leaf G)=n) (ct : Fintype.card (Leaf H)=n)
    (close : ∀ E, |probability G ℓ E - probability H m E| < (2:ℝ)^(n-2)/n.factorial) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, m (Sym2.map φ e) = ℓ e := by
  apply reconstruction G ℓ H m g h
  by_contra ne
  obtain ⟨B,_,x,b⟩ := tv_gap g h cs ct ne
  exact (close (parityEvent n B x)).not_ge b

end
end ELModel

#print axioms ELModel.sign_test
#print axioms ELModel.sign_stat
#print axioms ELModel.tv_gap
#print axioms ELModel.stable_reconstruction

