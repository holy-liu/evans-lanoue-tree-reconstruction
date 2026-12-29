import Positions
import Paired

/-! Two independently placed copies of the same unrooted half. The
depth equations and the common leading coefficient determine the pair. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open RootBranch Polynomial JointProduct

def rawPart (A : Finset α) (u : Lengths α) : P := (child A u-1).comp (X+1)
def zp (i : ℕ) : K := (1+X)^i
def moving (U V : P) (l i : ℕ) := position U V (Z l*(U*V)) (zp i) (zp (l-i))

theorem raw_top (n : A.card=h) (p : 0<h) (u : Lengths α) :
    (rawPart A u).coeff h=zp (anchor A u) := by
  rw [rawPart,sub_comp,one_comp,coeff_sub,coeff_one,if_neg p.ne',sub_zero,child,F,gen_coeff,
    ← n,powersetCard_self,sum_singleton]
  rfl

theorem zp_ne (i : ℕ) : zp i≠0 := fun w => Z_ne i (by rw [Z,show ((1+X)^i:K)=0 from w,map_zero])

theorem raw_one (A : Finset α) (u : Lengths α) :
    (rawPart A u).coeff 1=(Splits.D A u).comp (X+1) := by
  rw [rawPart,sub_comp,one_comp,coeff_sub,coeff_one,if_neg (by decide : (1:ℕ)≠0),sub_zero]
  rw [Splits.D,← row_F,row,comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X]
  rfl

theorem D_ne_zero (n : A.Nonempty) (u : Lengths α) : Splits.D A u ≠ 0 := by
  intro z
  have a := congrArg (fun t : K => t.eval 1) z
  simp only [Splits.D,profile,eval_finsetSum,eval_pow,eval_X,one_pow,eval_zero,
    sum_const,nsmul_eq_mul,mul_one] at a
  exact n.ne_empty (card_eq_zero.mp (Nat.cast_injective (R:=ℚ) (a.trans Nat.cast_zero.symm)))

theorem raw_one_ne (n : A.Nonempty) (u : Lengths α) : (rawPart A u).coeff 1≠0 := by
  rw [raw_one]
  intro e
  have g := congrArg (fun p : K => p.comp (X-1)) e
  apply D_ne_zero n u
  simpa [comp_assoc,add_comp] using g

theorem AtPlace.raw {l i : ℕ} (k : AtPlace A u m C' D' v l i) :
    rawPart A u=moving (rawPart C' v) (rawPart D' v) l i := by
  have e : Z l=Z i*Z (l-i) := by rw [← Z_add,Nat.add_sub_of_le k.1]
  rw [rawPart,k.2.1,across,moving,position,e,rawPart,rawPart]
  simp only [Z,zp,sub_comp,add_comp,mul_comp,one_comp,C_comp]
  ring

theorem moving_first {U V : P} {l i j : ℕ}
    (p : (moving U V l i).coeff 1=(moving U V l j).coeff 1) :
    zp i*U.coeff 1+zp (l-i)*V.coeff 1=zp j*U.coeff 1+zp (l-j)*V.coeff 1 := by
  simp only [moving,position,coeff_add,coeff_C_mul] at p
  exact add_right_cancel p

theorem raw_injective (e : rawPart A u=rawPart A' v) : child A u=child A' v := by
  have g := congrArg (fun p : P => p.comp (X-1)) e
  simpa [rawPart,comp_assoc,add_comp] using g

theorem Paired.on_diagonal [Nonempty β]
    (k : Paired s A B W u t A' B' V v h m b) (eq : nu A W=nu B W)
    {l i j i' j' : ℕ} (nn : D.Nonempty)
    (a : AtPlace A u m C D u l i) (d : AtPlace B u m C D u l j)
    (a' : AtPlace A' v m C D u l i') (d' : AtPlace B' v m C D u l j') :
    Same s u t v := by
  have first : (rawPart A u).coeff 1=(rawPart A' v).coeff 1 := by rw [raw_one,raw_one,k.dx]
  have second : (rawPart B u).coeff 1=(rawPart B' v).coeff 1 := by rw [raw_one,raw_one,k.dy]
  have prod : rawPart A u*rawPart B u=rawPart A' v*rawPart B' v := by
    simp only [rawPart,← mul_comp,k.p.product k.q k.same]
  have hpos : 0<h := k.p.pos.trans k.p.bt
  have y := raw_top k.p.flip.size hpos u
  have z := raw_top k.q.size hpos v
  have c : anchor B u=anchor A' v := by
    have j := total_observed (k.p.flip.size.trans k.q.size.symm) (eq.symm.trans k.left)
    rw [k.p.flip.halfspan,k.q.halfspan] at j
    exact j
  rw [a.raw,a'.raw] at first
  rw [d.raw,d'.raw] at second
  rw [a.raw,d.raw,a'.raw,d'.raw] at prod
  rw [d.raw,c] at y
  rw [a'.raw] at z
  have r := two_positions _ _ _ _ _ _ _ _ _ _ _ _ _ (raw_one_ne nn u)
    (moving_first first) (moving_first second) prod h _ (zp_ne _) y z
  rcases r with e|e
  · exact k.p.by_one k.q k.same (raw_injective (a.raw.trans (e.1.trans a'.raw.symm)))
  · exact k.p.by_one k.q.flip k.same (raw_injective (a.raw.trans (e.1.trans d'.raw.symm)))


end
end Splits

#print axioms Splits.raw_top
#print axioms Splits.zp_ne
#print axioms Splits.raw_one
#print axioms Splits.D_ne_zero
#print axioms Splits.raw_one_ne
#print axioms Splits.AtPlace.raw
#print axioms Splits.moving_first
#print axioms Splits.raw_injective
#print axioms Splits.Paired.on_diagonal

