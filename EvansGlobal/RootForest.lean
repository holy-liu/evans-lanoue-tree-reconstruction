import RootBranch

/-! Recover a rooted forest with integer edge lengths. A valid child polynomial
corresponds to either a tip or a branching vertex. The root of a forest may have
just one outgoing branch. Multisets remove any ordering of siblings. -/
open Polynomial
open RootBranch
namespace RootForest
noncomputable section
abbrev Child := {F : P // Inside F}
abbrev Item := ℕ × Child
def code (a : Item) := stem a.1 a.2.val
def join (s : Multiset Item) : P := (s.map code).prod

theorem prime_item (a : Item) : Prime (code a) := stem_prime a.2.property _
theorem normal_item (a : Item) : Normal (code a) := (stem_basic a.2.property _).1
theorem pos_item (a : Item) : 0 < (code a).natDegree := by
  rw [code,(stem_basic a.2.property _).2]
  exact a.2.property.pos

@[simp] theorem empty : join 0 = 1 := by simp [join]
@[simp] theorem cons (a : Item) (s : Multiset Item) :
    join (a ::ₘ s) = code a * join s := by simp [join]

theorem normal_prod {A B : P} (f : Normal A) (g : Normal B) :
    Normal (A*B) := by
  constructor
  · rw [eval_mul,f.value,g.value,one_mul]
  · rw [Polynomial.map_mul,f.spec,g.spec,natDegree_mul (nz f) (nz g),pow_add]

theorem normal (s : Multiset Item) : Normal (join s) := by
  induction s using Multiset.induction_on with
  | empty => rw [empty]; constructor <;> simp
  | cons a s h => rw [cons]; exact normal_prod (normal_item a) h

theorem size (s : Multiset Item) : s.card ≤ (join s).natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s h =>
    rw [cons,Multiset.card_cons,natDegree_mul (nz (normal_item a)) (nz (normal s))]
    have p := pos_item a
    omega

theorem internal (s : Multiset Item) (h : 2 ≤ s.card) : Inside (join s) := by
  refine ⟨normal s,lt_of_lt_of_le (by omega : 0<s.card) (size s),?_⟩
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a t _ =>
    rw [Multiset.card_cons] at h
    have tp : 0 < (join t).natDegree := lt_of_lt_of_le (by omega) (size t)
    rw [cons,mul_coeff_zero,first_mul,zero_const (normal_item a) (pos_item a),
      zero_const (normal t) tp]
    ring

theorem item_dvd {a b : Item} (h : code a ∣ code b) : a=b := by
  obtain ⟨u,hu⟩ := (prime_item a).irreducible.associated_of_dvd
    (prime_item b).irreducible h
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have v := congrArg (fun p : P => p.eval 1) hu
  simp only [eval_mul,eval_C,(normal_item a).value,(normal_item b).value,one_mul] at v
  rw [v,map_one,mul_one] at hu
  obtain ⟨x,y⟩ := stem_inj a.2.property b.2.property hu
  exact Prod.ext x (Subtype.ext y)

theorem locate (a : Item) (s : Multiset Item) (h : code a ∣ join s) : a ∈ s := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [empty] at h
    exact ((prime_item a).not_isUnit (isUnit_of_dvd_one h)).elim
  | cons b t ih =>
    rw [cons] at h
    rcases (prime_item a).dvd_or_dvd h with d|d
    · rw [item_dvd d]
      exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih d)

theorem injective : Function.Injective join := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t eq
    have h := size t
    rw [← eq,empty,natDegree_one] at h
    exact (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm
  | cons a s ih =>
    intro t eq
    rw [cons] at eq
    have mem := locate a t (eq ▸ dvd_mul_right (code a) (join s))
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem mem
    rw [cons] at eq
    rw [ih (mul_left_cancel₀ (nz (normal_item a)) eq)]

end
end RootForest

#print axioms RootForest.normal_prod
#print axioms RootForest.normal
#print axioms RootForest.size
#print axioms RootForest.internal
#print axioms RootForest.item_dvd
#print axioms RootForest.locate
#print axioms RootForest.injective

