import Average
import Orientation

/-! The cut operation with its exact normalization, including the joint
total and the entire retained record. The support is observable because
all weights of actual edges are strictly positive. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


def cutTest (n j : ℕ) (g : ℝ → Record → ℝ) (r : Record) :=
  (n.choose j:ℝ)*FirstCut.tag n j g r

def mix (s : Finset α) (W u : Lengths α) (j : ℕ) : Obs Record :=
  fun g => ∑ A ∈ s.powersetCard j, (u A:ℝ)*nu A W g

theorem Good.bound (g : Good s W u) (ha : a ⊆ s) :
    FirstCut.boundary s a (cuts s u) id (val u)=(u a:ℝ) := by
  unfold FirstCut.boundary
  have z (B : Finset α) (hb : B ∈ cuts s u) : id B ∩ s=B :=
    inter_eq_left.mpr (mem_cuts.mp hb).1
  trans ∑ B ∈ cuts s u, if B=s\a then val u B else 0
  · exact sum_congr rfl fun B hb => by rw [z B hb]
  simp only [sum_ite_eq',val,g.active,g.complement ha]
  by_cases p : 0<u a
  · rw [if_pos p]
  · have q : u a=0 := by omega
    simp [q]

theorem Good.tagged (p : Good s W u) (j : ℕ) (hj : 0<j) (js : j ≤ s.card)
    (g : ℝ → Record → ℝ) :
    nu s W (cutTest s.card j g) = mix s W u j (g (W s)) := by
  have h := FirstCut.selector p.fit j hj js g
  unfold sideMix at h
  have z : raw s (val W) (cutTest s.card j g) =
      (s.card.choose j:ℝ)*raw s (val W) (FirstCut.tag s.card j g) := by
    unfold raw cutTest
    rw [mul_sum]
  rw [integrate] at z
  rw [h] at z
  have q : (∑ A ∈ s.powersetCard j, boundary s A (cuts s u) id (fun i => (u i:ℝ)) *
      raw A (val W) (g (val W s))) = (j.factorial:ℝ)*mix s W u j (g (W s)) := by
    rw [mix,mul_sum]
    refine sum_congr rfl fun A ha => ?_
    obtain ⟨k,n⟩ := mem_powersetCard.mp ha
    change boundary s A (cuts s u) id (val u) * _=_
    rw [p.bound k,integrate,n]
    unfold val
    ring
  rw [q] at z
  apply mul_left_cancel₀ (fact_ne s.card)
  rw [z]
  have c : (s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial=s.card.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial js
  calc
    _ = ((s.card.choose j:ℝ)*j.factorial*(s.card-j).factorial)*mix s W u j (g (W s)) := by ring
    _ = _ := by rw [c]

theorem Good.select (p : Good s W u) (j : ℕ) (hj : 0<j) (js : j ≤ s.card)
    (f : Record → ℝ) :
    nu s W (cutTest s.card j (fun _ => f)) = mix s W u j f :=
  p.tagged j hj js (fun _ => f)

theorem Good.transfer (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (j : ℕ) (hj : 0<j) (js : j ≤ s.card) :
    mix s W u j=mix t V v j := by
  funext f
  rw [← p.select j hj js,← q.select j hj (js.trans_eq n),n,eq]

theorem mass (s : Finset α) (W u : Lengths α) (j : ℕ) :
    mix s W u j (fun _ => 1)=((∑ A ∈ s.powersetCard j,u A : ℕ):ℝ) := by
  simp only [mix,nu_mass,mul_one,Nat.cast_sum]

theorem Good.mass_eq (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (j : ℕ) (hj : 0<j) (js : j ≤ s.card) :
    (∑ A ∈ s.powersetCard j,u A)=∑ B ∈ t.powersetCard j,v B := by
  have h := congrFun (p.transfer q n eq j hj js) (fun _ => 1)
  rw [mass,mass] at h
  exact Nat.cast_injective (R:=ℝ) h

theorem Good.other (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (ha : 0<u a) : ∃ b, 0<v b ∧ b.card=a.card := by
  have r := p.proper ha
  have z : 0<∑ A ∈ s.powersetCard a.card,u A :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,mem_powersetCard.mpr ⟨r.sub,rfl⟩,ha⟩
  rw [p.mass_eq q n eq _ (card_pos.mpr r.1) r.lt.le] at z
  obtain ⟨b,hb,k⟩ := Finset.sum_pos_iff.mp z
  exact ⟨b,k,(mem_powersetCard.mp hb).2⟩

theorem Good.edge (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (ha : Balanced s u a) : ∃ b, Balanced t v b := by
  obtain ⟨b,k,c⟩ := p.other q n eq ha.1
  exact ⟨b,k,by rw [c,ha.2,n]⟩

theorem Good.central_transfer (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (eq : nu s W=nu t V) (c : Central s u) : Central t v := by
  intro b hb
  obtain ⟨a,h⟩ := q.edge p n.symm eq.symm hb
  exact c a h

end
end Splits

#print axioms Splits.Good.bound
#print axioms Splits.Good.tagged
#print axioms Splits.Good.select
#print axioms Splits.Good.transfer
#print axioms Splits.mass
#print axioms Splits.Good.mass_eq
#print axioms Splits.Good.other
#print axioms Splits.Good.edge
#print axioms Splits.Good.central_transfer

