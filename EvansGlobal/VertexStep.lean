import PrimeCounts

/-! No factor can change its label. A hypothetical exception forces
a complementary prime to occur once on one side and at least twice
on the other, contradicting equality of the full products. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

variable {f : Label}

theorem Distinct.assign (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (eq : label d M f A=label r M f A')
    (q : P) (p : Prime q) (pos : 0<q.natDegree) (g : q ∣ armPart d A) :
    q ∣ armPart r A' := by
  by_contra bad
  have restRight := k.all_other x y eq p pos g bad
  have sx := arm_simple k.p.pos x
  have sy := arm_simple k.p.pos y
  obtain ⟨w,pr,u⟩ := sx.prime_under pos g
  have w0 := u.trans (spec_dvd g)
  rw [sx.shape,← sy.shape] at w0
  obtain ⟨b,hb,bd,uw,pb⟩ := sy.lift pr w0
  have nd : ¬q ∣ b := fun z => bad (z.trans bd)
  have ny : ∀ B ∈ big t r m,B≠A' → ¬ b ∣ armPart r B :=
    fun B j v => (arm_simple k.q.pos j).exclusion pr u uw p nd (restRight B j v)
  have nx := sx.exclusion pr u uw p nd g
  have once := one_in_product y hb bd (sy.simple pb) ny
  have twice := two_in_product x k.three (k.turn.all_other y x eq.symm hb pb bd nx)
  rw [k.total_parts] at twice
  exact once twice

theorem Distinct.matched (k : Distinct s W d t V r m l a M f)
    (x : A ∈ big s d m) (y : A' ∈ big t r m) (eq : label d M f A=label r M f A') :
    F A d=F A' r :=
  sub_left_inj.mp ((arm_simple k.p.pos x).rigid (arm_simple k.q.pos y)
    (k.equal_lead x y) (k.assign x y eq))

theorem Distinct.conclude (k : Distinct s W d t V r m l a M f) : F s d=F t r := by
  obtain ⟨A,x⟩ := k.p.seen
  obtain ⟨B,y,e⟩ := k.witness x
  apply k.subclass (singleton_subset_iff.mpr x) (singleton_subset_iff.mpr y)
    (singleton_nonempty _)
  rw [prod_singleton,prod_singleton]
  exact k.matched x y e

theorem Comparison.unique [Nonempty α] [Nonempty β] (k : Comparison s W d t V r m)
    (ih : ∀ n,2≤n → n<s.card → Recover n) :
    F s d=F t r := by
  by_contra z
  obtain ⟨l,a,x,e⟩ := k.reduce z
  have y : Homogeneous s W d t V r m l a := ⟨x,e⟩
  obtain ⟨M,f,h⟩ := y.last_case ih z
  exact z h.conclude

end
end Splits

#print axioms Splits.Distinct.assign
#print axioms Splits.Distinct.matched
#print axioms Splits.Distinct.conclude
#print axioms Splits.Comparison.unique

