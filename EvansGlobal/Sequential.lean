import MarkedSums

/-! The sequential-cut observation. Each rooted packet is tested against
the full ordered law of the opposite half. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


variable {f : LossTest}

def sequenceTest (h b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  deleteTest (h+h) b f (cutTest (h+h-b) h (fun _ => g))

def corrected (s : Finset α) (W u : Lengths α) (h b : ℕ) (f : LossTest) (g : Record → ℝ) :=
  nu s W (sequenceTest h b f g)-mix s W u (h+b) (deleteTest (h+b) b f g)

def centralPart (A : Finset α) (W : Lengths α) (h b : ℕ) (f : LossTest) :=
  nu A W (deleteTest h b f (fun _ => 1))

theorem Halves.before_after (p : Halves s A B W u h m b) (f : LossTest) (g : Record → ℝ) :
    corrected s W u h b f g =
      ((u A:ℝ)*(∑ D ∈ B.powersetCard b,lossMark s D W f)*nu A W g+
        (u B:ℝ)*(∑ D ∈ A.powersetCard b,lossMark s D W f)*nu B W g)+
       ∑ C ∈ big s u m,(u C:ℝ)*outer s C W b f g := by
  have n := p.full
  have i := p.gap
  have j := p.bt
  have hp : 0<h := by omega
  have a := delete_cut p.tree (b:=b) (by omega) hp (by omega) f g
  change _=edgeAfter s W u h b (fun D => lossMark s D W f) g at a
  rw [nested p.tree hp p.pos (by omega) p.skip] at a
  have r (H : Finset α → ℝ) (hz : ∀ C ⊆ s,u C=0 → H C=0) :
      (∑ C ∈ s.powersetCard h,H C)=H A+H B := by
    rw [← p.size,p.tree.halves p.edge _ hz,← p.right]
  rw [n] at a
  rw [corrected,sequenceTest,a,r _ (by intro C _ k;simp [k]),← p.right,← p.flip.right,
    add_sub_assoc,mix,← sum_sub_distrib,p.tree.opposite_sum (m:=m) (by omega) (by omega)
      _ (by intro C _ _ k;simp [k])]
  refine congrArg (_+·) (sum_congr rfl fun C hc => ?_)
  obtain ⟨sub,_,k⟩ := mem_big.mp hc
  have y : (s\C).card=h+b := by rw [card_sdiff_of_subset sub,k];omega
  rw [p.tree.complement sub,outer,y,mul_sub]

theorem Halves.segment (p : Halves s A B W u h m b) (z : OpenTest f) (g : Record → ℝ) :
    (u B:ℝ)*(∑ D ∈ A.powersetCard b,lossMark s D W f)*nu B W g+
      (∑ C ∈ big A u m,(u C:ℝ)*outer s C W b f g)=
       ((u A:ℝ)*centralPart A W h b f+signal A u m (u A) f)*nu B W g := by
  have r := p.center_sum z
  rw [p.central,eq_add_of_sub_eq r,signal,centralPart]
  have o : (∑ C ∈ big A u m,(u C:ℝ)*outer s C W b f g)=
      (∑ C ∈ big A u m,(u C:ℝ)*charge (A\C) u (u A) f)*nu B W g := by
    rw [sum_mul]
    exact sum_congr rfl fun _ hc => by rw [p.outer_sum hc z,mul_assoc]
  rw [o]
  simp only [pulse,sum_add_distrib,← mul_sum]
  ring

theorem Halves.sequential (p : Halves s A B W u h m b) (z : OpenTest f) (g : Record → ℝ) :
    corrected s W u h b f g =
       ((u A:ℝ)*centralPart A W h b f+signal A u m (u A) f)*nu B W g+
       ((u B:ℝ)*centralPart B W h b f+signal B u m (u B) f)*nu A W g := by
  rw [p.before_after,p.split_big,sum_union p.dis_big,← p.segment z,← p.flip.segment z]
  ring

theorem Halves.seq_equal (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (z : OpenTest f) (g : Record → ℝ) :
    signal A u m (u A) f*nu B W g+signal B u m (u B) f*nu A W g=
      signal A' v m (v A') f*nu B W g+signal B' v m (v B') f*nu A W g := by
  have n := p.full.trans q.full.symm
  have l := p.bt
  have c : corrected s W u h b f g=corrected t V v h b f g := by
    rw [corrected,corrected,same,p.tree.transfer q.tree n same (h+b) (by omega)
        (by rw [p.full];omega)]
  have e := p.tree.edge_length q.tree n same p.edge q.edge
  have e' := p.tree.edge_length q.tree n same p.flip.edge q.flip.edge
  rw [p.sequential z,q.sequential z] at c
  simp only [centralPart,← left,← right,add_mul] at c
  have a : (u A:ℝ)=(v A':ℝ) := by rw [e]
  have a' : (u B:ℝ)=(v B':ℝ) := by rw [e']
  rw [a,a'] at c
  linarith

theorem Halves.seq_sum (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V)
    (z : OpenTest f) :
    signal A u m (u A) f+signal B u m (u B) f=
      signal A' v m (v A') f+signal B' v m (v B') f := by
  simpa only [nu_mass,mul_one] using p.seq_equal q same left right z (fun _ => 1)

theorem Halves.seq_one (p : Halves s A B W u h m b)
    (q : Halves t A' B' V v h m b) (same : nu s W=nu t V)
    (left : nu A W=nu A' V) (right : nu B W=nu B' V) (ne : nu A W≠nu B W)
    (z : OpenTest f) :
    signal A u m (u A) f=signal A' v m (v A') f := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp ne
  apply mul_right_cancel₀ (sub_ne_zero.mpr hg)
  have r := p.seq_equal q same left right z g
  have l := congrArg (·*nu A W g) (p.seq_sum q same left right z)
  linarith


end
end Splits

#print axioms Splits.Halves.before_after
#print axioms Splits.Halves.segment
#print axioms Splits.Halves.sequential
#print axioms Splits.Halves.seq_equal
#print axioms Splits.Halves.seq_sum
#print axioms Splits.Halves.seq_one

