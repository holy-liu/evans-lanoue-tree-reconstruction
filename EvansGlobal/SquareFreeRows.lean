import Mathlib.FieldTheory.Separable
import Jets

/-! A polynomial with degree-preserving squarefree specialization.
All statements use the original subset variable. Scalar factors that
depend only on edge length need no assignment. -/
open Polynomial RootBranch
namespace Splits
noncomputable section
variable {A B D q p : P} {m : ℕ} {w : K}

structure SimpleAt (A : P) (m : ℕ) : Prop where
  pos : 0<m
  deg : A.natDegree=m
  shape : spec A=X^m-1

theorem spec_mul (A B : P) : spec (A*B)=spec A*spec B := Polynomial.map_mul _
theorem spec_dvd (h : A ∣ B) : spec A ∣ spec B := Polynomial.map_dvd constantCoeff h

theorem SimpleAt.regular (s : SimpleAt A m) : Squarefree (spec A) := by
  rw [s.shape]
  simpa using (separable_X_pow_sub_C (1:ℚ) (n:=m)
    (by exact_mod_cast s.pos.ne') one_ne_zero).squarefree

theorem SimpleAt.nz (s : SimpleAt A m) : A≠0 := by
  intro z
  have h := s.deg
  rw [z,natDegree_zero] at h
  exact s.pos.ne h

theorem SimpleAt.special (s : SimpleAt A m) : spec A≠0 ∧ (spec A).natDegree=m := by
  rw [s.shape]
  exact ⟨GlobalSingle.nonzero _ s.pos,GlobalSingle.sub_one_degree _ s.pos⟩

theorem SimpleAt.subdegree (s : SimpleAt A m) (h : q ∣ A) :
    (spec q).natDegree=q.natDegree := by
  obtain ⟨D,rfl⟩ := h
  have w := s.special
  rw [spec_mul] at w
  have n := s.nz
  have z := s.deg
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
  obtain ⟨c,e⟩ := mul_ne_zero_iff.mp w.1
  rw [natDegree_mul a b] at z
  rw [natDegree_mul c e] at w
  have u : (spec q).natDegree≤q.natDegree := natDegree_map_le
  have v : (spec D).natDegree≤D.natDegree := natDegree_map_le
  omega

theorem SimpleAt.simple (s : SimpleAt A m) (pos : 0<q.natDegree) : ¬q*q ∣ A := by
  intro d
  have a := (dvd_mul_right q q).trans d
  have x := s.subdegree a
  have y := spec_dvd d
  rw [spec_mul] at y
  exact pos.ne' (x.symm.trans (natDegree_eq_zero_of_isUnit (s.regular _ y)))

theorem SimpleAt.prime_under (s : SimpleAt A m) (pos : 0<q.natDegree) (h : q ∣ A) :
    ∃ w : K,Prime w ∧ w ∣ spec q := by
  have n : spec q≠0 := ne_zero_of_dvd_ne_zero s.special.1 (spec_dvd h)
  obtain ⟨w,i,e⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun u : IsUnit (spec q) => pos.ne' ((s.subdegree h).symm.trans
      (natDegree_eq_zero_of_isUnit u))) n
  exact ⟨w,i.prime,e⟩

theorem prime_lift (pr : Prime w) (n : spec B≠0) (h : w ∣ spec B) :
    ∃ p : P,Prime p ∧ p ∣ B ∧ w ∣ spec p := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n (by simp [spec])).elim
  | h₂ x u =>
      have v : IsUnit (spec x) := u.map (Polynomial.mapRingHom constantCoeff)
      exact (pr.not_dvd_one (h.trans v.dvd)).elim
  | h₃ x p _ pp ih =>
      rw [spec_mul] at n h
      rcases pr.dvd_or_dvd h with i|i
      · exact ⟨p,pp,dvd_mul_right _ _,i⟩
      · obtain ⟨q,v,d,r⟩ := ih (mul_ne_zero_iff.mp n).2 i
        exact ⟨q,v,dvd_mul_of_dvd_right d _,r⟩

theorem SimpleAt.lift (s : SimpleAt A m) (pr : Prime w) (h : w ∣ spec A) :
    ∃ p : P,Prime p ∧ p ∣ A ∧ w ∣ spec p ∧ 0<p.natDegree := by
  obtain ⟨p,hp,d,v⟩ := prime_lift pr s.special.1 h
  refine ⟨p,hp,d,v,Nat.pos_of_ne_zero ?_⟩
  intro x
  have n := ne_zero_of_dvd_ne_zero s.special.1 (spec_dvd d)
  have z : IsUnit (spec p) := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree n,s.subdegree d,x];rfl)
  exact pr.not_dvd_one (v.trans z.dvd)

theorem SimpleAt.exclusion (s : SimpleAt A m) (pr : Prime w) (hw : w ∣ spec q)
    (hy : w ∣ spec p) (pq : Prime q) (nd : ¬q ∣ p) (h : q ∣ A) : ¬ p ∣ A := by
  rintro ⟨D,e⟩
  rw [e] at h
  have d : p*q ∣ A := e.symm ▸ mul_dvd_mul_left p ((pq.dvd_or_dvd h).resolve_left nd)
  have k := spec_dvd d
  rw [spec_mul] at k
  exact pr.not_isUnit (s.regular _ ((mul_dvd_mul hy hw).trans k))

end
end Splits

#print axioms Splits.spec_mul
#print axioms Splits.spec_dvd
#print axioms Splits.SimpleAt.regular
#print axioms Splits.SimpleAt.nz
#print axioms Splits.SimpleAt.special
#print axioms Splits.SimpleAt.subdegree
#print axioms Splits.SimpleAt.simple
#print axioms Splits.SimpleAt.prime_under
#print axioms Splits.prime_lift
#print axioms Splits.SimpleAt.lift
#print axioms Splits.SimpleAt.exclusion

