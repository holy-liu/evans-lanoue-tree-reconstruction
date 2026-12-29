import Peak
import BalancedProduct

/-! Pendant lengths, the two-leaf base case, and arbitrary weighted stars. -/

open Finset FirstCut UniformOrders
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s a b : Finset α} {t : Finset β} {u W d : Lengths α} {v V : Lengths β}


open Polynomial RootBranch

theorem complements {R : Type} [AddCommMonoid R] (s : Finset α) (j : ℕ) (js : j≤s.card)
    (f : Finset α → R) :
    (∑ A ∈ s.powersetCard (s.card-j),f A)=∑ B ∈ s.powersetCard j,f (s\B) := by
  refine sum_bij' (fun A _ => s\A) (fun B _ => s\B) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨x,y⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset x];omega⟩
  · intro A h
    obtain ⟨x,y⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset x,y]⟩
  · exact fun A h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun A h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro A h
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1]

theorem Good.pendant_obs (p : Good s W u) (n : 2 ≤ s.card) (f : ℕ → ℝ) :
    nu s W (size_test s.card (s.card-1) (fun z => f (W s-z))) =
      ∑ A ∈ s.powersetCard 1,f (u A) := by
  rw [nu_size _ _ _ (by omega),complements _ _ (by omega)]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨x,c⟩ := mem_powersetCard.mp ha
  have z : A ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨x,by intro eq; rw [eq] at c;omega⟩
  have h := p.deletion z
  have k : total A u=u A := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp c
    have r : ({i} : Finset α).powerset={∅,{i}} := by
      rw [show ({i} : Finset α)=insert i ∅ from rfl,powerset_insert]
      simp
    simp [total,r,p.zero]
  rw [k] at h
  rw [← h,Nat.add_sub_cancel_left]

theorem Good.find_pendant (p : Good s W u) (q : Good t V v) (n : s.card=t.card)
    (same : nu s W=nu t V) (r : 2 ≤ s.card) (ha : a ∈ big s u 1) :
    ∃ c ∈ big t v 1,u a=v c := by
  let f : ℕ → ℝ := fun z => if z=u a then 1 else 0
  have h := p.pendant_obs r f
  rw [total_observed n same,n,same,q.pendant_obs (r.trans_eq n) f] at h
  obtain ⟨as',ap,ac⟩ := mem_big.mp ha
  have ne : 0<∑ A ∈ s.powersetCard 1,f (u A) :=
    sum_pos' (fun i _ => by unfold f;split <;> simp)
      ⟨a,mem_powersetCard.mpr ⟨as',ac⟩,by simp [f]⟩
  rw [← h] at ne
  by_contra! no
  have z : (∑ B ∈ t.powersetCard 1,f (v B))=0 := by
    refine sum_eq_zero fun B hb => if_neg fun e => ?_
    obtain ⟨bt,bc⟩ := mem_powersetCard.mp hb
    exact no B (mem_big.mpr ⟨bt,by rwa [e],bc⟩) e.symm
  exact ne.ne' z

theorem Peak.star [Nonempty β] (x : Peak s u 1)
    (p : Good s W u) (q : Good t V v) (n : s.card=t.card) (same : nu s W=nu t V)
    (ctr : Central s u) : Same s u t v := by
  have k : 2<s.card := x.minor
  have y := x.transfer p q n same
  obtain ⟨a,ha⟩ := x.seen
  obtain ⟨c,hc,z⟩ := p.find_pendant q n same k.le ha
  apply x.common p q n same ctr ha hc
  have a1 := (mem_big.mp ha).2.2
  have c1 := (mem_big.mp hc).2.2
  have l := (p.trimmed k).down (arm_sub (x.arm ha))
  have r := (q.trimmed (k.trans_eq n)).down (arm_sub (y.arm hc))
  rw [← x.congr ha,← y.congr hc,F_stem _ _ (arm_pos (x.arm ha)),
      F_stem _ _ (arm_pos (y.arm hc)),l.child_tip a1,r.child_tip c1,
      x.weight ha,y.weight hc,z]

theorem Good.two_unique (p : Good s W u) (q : Good t V v) (n : s.card=2)
    (m : t.card=2) (same : nu s W=nu t V) : Same s u t v := by
  obtain ⟨i,j,ij,hi⟩ := card_eq_two.mp n
  obtain ⟨l,r,lr,hl⟩ := card_eq_two.mp m
  subst s t
  let f (x : α) := if x=i then l else r
  have x : Balanced {i,j} u {i} := ⟨p.pendant n.ge (by simp),by rw [n];simp⟩
  have y : Balanced {l,r} v {l} := ⟨q.pendant m.ge (by simp),by rw [m];simp⟩
  have e := p.edge_length q (n.trans m.symm) same x y
  have k : u {j}=u {i} := by
    have h := p.complement (a:={i}) (by simp)
    rw [show ({i,j} : Finset α)\{i}={j} by
      ext z
      by_cases k : z=i
      · simp [k,ij]
      · simp [k]] at h
    exact h
  have w : v {r}=v {l} := by
    have h := q.complement (a:={l}) (by simp)
    rw [show ({l,r} : Finset β)\{l}={r} by
      ext z
      by_cases k : z=l
      · simp [k,lr]
      · simp [k]] at h
    exact h
  have g : ({i,j} : Finset α).image f={l,r} := by simp [f,Ne.symm ij]
  refine ⟨f,?_,g,?_⟩
  · intro b hb c hc eq
    simp only [mem_coe,mem_insert,mem_singleton] at hb hc
    rcases hb with k|k <;> rcases hc with z|z
    · rw [k,z]
    · simp [k,z,f,Ne.symm ij,lr] at eq
    · simp [k,z,f,Ne.symm ij,Ne.symm lr] at eq
    · rw [k,z]
  · intro A hA
    by_cases z : A={i,j}
    · rw [z,g,p.top,q.top]
    have d := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA,z⟩)
    rcases A.eq_empty_or_nonempty with u0|u0
    · rw [u0,image_empty,p.zero,q.zero]
    have pos := card_pos.mpr u0
    obtain ⟨b,rfl⟩ := card_eq_one.mp (by omega : A.card=1)
    have bi := singleton_subset_iff.mp hA
    rcases mem_insert.mp bi with b0|b0
    · simp [b0,f,e]
    · rw [mem_singleton.mp b0,image_singleton,k,e]
      simp [f,Ne.symm ij,w]

theorem recover_two : Recover 2 := by
  intro α β _ _ _ _ s t W u V v p q n m h
  exact p.two_unique q n m ((same_nu (n.trans m.symm)).mp h)

end
end Splits

#print axioms Splits.complements
#print axioms Splits.Good.pendant_obs
#print axioms Splits.Good.find_pendant
#print axioms Splits.Peak.star
#print axioms Splits.Good.two_unique
#print axioms Splits.recover_two

