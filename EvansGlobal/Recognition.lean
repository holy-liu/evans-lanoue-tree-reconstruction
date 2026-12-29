import Major
import Unmix

/-! Reading the largest arms from the sequential signal. With distinct
ordinary half laws the arms are labelled. With equal laws we obtain a
pair up to interchange, with one possible repeated parameter pair. -/

open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W : Lengths α} {v V : Lengths β} {h m b : ℕ}


open EdgeLoss

theorem Major.real_edge (x : Major s A B C W u h m b) : (0:ℝ)<u A :=
  by exact_mod_cast x.edge.1
theorem Major.real_stem (x : Major s A B C W u h m b) : (0:ℝ)<u C :=
  by exact_mod_cast x.st

theorem Major.indexed (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (eq : ∀ ξ j,signal A u m (u A) (spot ξ j)=signal A' v m (u A) (spot ξ j)) :
    u C=v C' ∧ F (A\C) u=F (A'\C') v := by
  have k := one_arm (u:=(massRoot (A\C) u:ℝ)) (u':=(massRoot (A'\C') v:ℝ))
    (unitTest b) (instances (A\C) u) (instances (A'\C') v) x.real_edge x.real_stem a.real_stem
    x.weight a.weight (fun ξ j => by rw [← x.own,← a.own,eq])
  exact ⟨Nat.cast_injective (R:=ℝ) k.2.1,F_instances (Nat.cast_injective (R:=ℝ) k.1) k.2.2⟩

theorem Paired.has_other (k : Paired s A B W u t A' B' V v h m b)
    (x : Major s A B C W u h m b) (ne : nu A W≠nu B W) :
    ∃ C', Major t A' B' C' V v h m b ∧ u C=v C' ∧ F (A\C) u=F (A'\C') v := by
  have g : (big A' v m).Nonempty := by
    by_contra z
    have h := x.presence
    rw [k.read ne (spot_open _ _),signal,not_nonempty_iff_eq_empty.mp z,sum_empty] at h
    exact (lt_irrefl _ h)
  obtain ⟨C',hw⟩ := g
  have a : Major t A' B' C' V v h m b := ⟨k.q,x.high,hw⟩
  exact ⟨C',a,x.indexed a fun _ _ => k.read ne (spot_open _ _)⟩

theorem Major.indist (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) (ξ : ℝ) (j : LossProbe) :
    signal A u m (u A) (spot ξ j)+signal B u m (u A) (spot ξ j)=
      signal A' v m (u A) (spot ξ j)+signal B' v m (u A) (spot ξ j) := by
  have k := x.seq_sum a.toHalves same l r (spot_open ξ j)
  rwa [x.central,a.central,← x.end_length a.toHalves same] at k

theorem Major.single_pair (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V)
    (z : big B u m=∅) (z' : big B' v m=∅) : F (A\C) u=F (A'\C') v := by
  refine (x.indexed a (fun ξ j => ?_)).2
  simpa only [signal,z,z',sum_empty,add_zero] using x.indist a same l r ξ j

theorem Major.exclusive (x : Major s A B C W u h m b) (a : Major t A' B' C' V v h m b)
    (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) (z : big B u m=∅) :
    False := by
  have k := congrFun (x.mix_eq a.toHalves same) (fun _ => 1)
  rw [x.only_out z,a.double_out d,nu_mass,nu_mass,nu_mass,mul_one,mul_one,mul_one] at k
  refine single_double (x:=(massRoot (A\C) u:ℝ)) (y:=(massRoot (A'\C') v:ℝ))
    (z:=(massRoot (B'\D') v:ℝ)) x.real_edge x.real_stem a.real_stem d.real_stem
    x.weight a.weight d.weight k ?_
  intro ξ j
  have e := x.indist a same l r ξ j
  rw [x.own,a.own,d.own,signal,z,sum_empty,add_zero] at e
  exact e

def Matched (A B C D : Finset α) (u : Lengths α) (A' B' C' D' : Finset β) (v : Lengths β) :=
  u C=v C' ∧ u D=v D' ∧ ((F (A\C) u=F (A'\C') v ∧ F (B\D) u=F (B'\D') v) ∨
    (u C=u D ∧ F (A\C) u+F (B\D) u=F (A'\C') v+F (B'\D') v))

theorem tandem_match (k : Tandem (u C) (u D) (massRoot (A\C) u) (massRoot (B\D) u)
    (instances (A\C) u) (instances (B\D) u)
    (v C') (v D') (massRoot (A'\C') v) (massRoot (B'\D') v)
    (instances (A'\C') v) (instances (B'\D') v)) : Matched A B C D u A' B' C' D' v := by
  obtain ⟨a,b,l,r,h⟩ := k
  have g := Nat.cast_injective (R:=ℝ) l
  have f := Nat.cast_injective (R:=ℝ) r
  refine ⟨Nat.cast_injective a,Nat.cast_injective b,?_⟩
  rcases h with ⟨p,q⟩|⟨t,e,y⟩
  · exact .inl ⟨F_instances g p,F_instances f q⟩
  · have j := (Nat.cast_injective (R:=ℝ) e).symm.trans g
    exact .inr ⟨Nat.cast_injective t,F_instances_sum g j (f.symm.trans j) y⟩

theorem Major.match_both (x : Major s A B C W u h m b) (y : Major s B A D W u h m b)
    (a : Major t A' B' C' V v h m b) (d : Major t B' A' D' V v h m b)
    (same : nu s W=nu t V) (l : nu A W=nu A' V) (r : nu B W=nu B' V) :
    Matched A B C D u A' B' C' D' v ∨ Matched A B C D u B' A' D' C' v := by
  have k := congrFun (x.mix_eq a.toHalves same) (fun _ => 1)
  simp only [x.double_out y,a.double_out d,nu_mass,mul_one] at k
  refine Or.imp tandem_match tandem_match (coupled x.real_edge x.real_stem y.real_stem
    a.real_stem d.real_stem x.weight y.weight a.weight d.weight k ?_)
  intro ξ j
  have e := x.indist a same l r ξ j
  rw [x.own,y.own,a.own,d.own] at e
  exact e


end
end Splits

#print axioms Splits.Major.real_edge
#print axioms Splits.Major.real_stem
#print axioms Splits.Major.indexed
#print axioms Splits.Paired.has_other
#print axioms Splits.Major.indist
#print axioms Splits.Major.single_pair
#print axioms Splits.Major.exclusive
#print axioms Splits.tandem_match
#print axioms Splits.Major.match_both

