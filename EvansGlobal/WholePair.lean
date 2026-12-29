import PairDeck

/-! Distinct whole lengths with a small residual forest.
All matching is by finish, including when both arms have the same
ordinary span. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch

variable {a b : ℕ}

theorem Comparison.weighted_arm (k : Comparison s W d t V r m) :
    (∑ A ∈ big s d m,(d A:P)*gen A W)=∑ A ∈ big t r m,(r A:P)*gen A V := by
  apply probes
  intro f
  have z := k.p.arm k.p.pos k.p.many (fun _ => 1) (genTest m f)
  rw [k.size,k.equal,k.q.arm k.q.pos k.q.many] at z
  simp only [mul_one] at z
  rw [map_sum,map_sum]
  refine Eq.trans ?_ (z.symm.trans ?_)
  · refine sum_congr rfl fun A hA => ?_
    rw [probe_smul,← gen_obs,(mem_big.mp hA).2.2]
  · refine sum_congr rfl fun A hA => ?_
    rw [probe_smul,← gen_obs,(mem_big.mp hA).2.2]

theorem Comparison.one_mark (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (ne : whole W d A≠whole W d B)
    (a : whole W d A=whole V r A') (b : whole W d B=whole V r B') :
    d A=r A' ∧ nu (s\A) W=nu (t\A') V := by
  have nx : ends s W d m (whole W d A)={A} := x.filt (whole W d) ne
  have ny : ends t V r m (whole W d A)={A'} := by
    rw [a];exact y.filt (whole V r) (by rw [← a,← b];exact ne)
  have h (g : Record → ℝ) : (d A:ℝ)*nu (s\A) W g=(r A':ℝ)*nu (t\A') V g := by
    have j := k.p.by_end k.p.pos k.p.many (whole W d A) g
    rw [k.size,k.equal,k.q.by_end k.q.pos k.q.many,nx,ny,sum_singleton,sum_singleton] at j
    exact j.symm
  have c := h (fun _ => 1)
  rw [nu_mass,nu_mass,mul_one,mul_one] at c
  exact ⟨Nat.cast_injective (R:=ℝ) c,fixed_law (by exact_mod_cast (mem_big.mp x.fst).2.1) h⟩

theorem TopPair.bundle_one (x : TopPair s d m A B) (W : Lengths α) (g : Record → ℝ) :
    bundle s W d m 1 g=nu (s\B) W g+nu (s\A) W g := by
  rw [bundle_single,x.tops,sum_pair x.ne,x.rev.without,x.without]

theorem TopPair.bundle_two (x : TopPair s d m A B) (W : Lengths α) :
    bundle s W d m 2=nu s W := by
  have h := bundle_full s W d m
  rw [x.card] at h
  exact h

theorem TopPair.shifted_pair (x : TopPair s d m A B) :
    pairsPoly s d m=(F A d-1)*(F B d-1) := by
  have c : (big s d m).powersetCard 2={big s d m} := by rw [← x.card,powersetCard_self]
  rw [pairsPoly,c,sum_singleton,shifted,x.tops,prod_pair x.ne]

theorem Comparison.named_deck (k : Comparison s W d t V r m)
    (x : TopPair s d m A B) (y : TopPair t r m A' B')
    (g : nu (s\A) W=nu (t\A') V) (h : nu (s\B) W=nu (t\B') V) :
    PairDeck s W d t V r m := by
  refine ⟨k,x.card.trans y.card.symm,x.card.ge,?_,?_,?_⟩
  · have := x.size k.p.toPlot;have := k.p.many;omega
  · funext f
    rw [x.bundle_one,y.bundle_one,g,h]
  · rw [x.bundle_two,y.bundle_two,k.equal]

theorem weighted_total {U V U' V' : P}
    (pos : 0<m) (pa : 0<a) (pb : 0<b)
    (q : U'.map constantCoeff=X^m) (r : V.map constantCoeff=X^m)
    (mul : (U-1)*(V-1)=(U'-1)*(V'-1))
    (sum : (a:P)*U+(b:P)*V=(a:P)*U'+(b:P)*V') :
    U*V=U'*V' := by
  have z : U+V=U'+V' := by
    by_cases e : a=b
    · rw [← e,← mul_add,← mul_add] at sum
      exact mul_left_cancel₀ (by exact_mod_cast pa.ne' : (a:P)≠0) sum
    have l : (b:P)*(V-1)-(a:P)*(U'-1)≠0 := by
      intro h
      have w := congrArg (fun J : P => J.map constantCoeff) (sub_eq_zero.mp h)
      simp only [Polynomial.map_mul,Polynomial.map_natCast,Polynomial.map_sub,
        Polynomial.map_one,r,q] at w
      exact e ((Nat.cast_injective (R:=K) (mul_right_cancel₀ (GlobalSingle.nonzero _ pos) w)).symm)
    have t : (U-U')*((b:P)*(V-1)-(a:P)*(U'-1))=0 := by
      linear_combination (b:P)*mul - (U'-1)*sum
    have j := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right l)
    rw [j] at sum
    rw [j,mul_left_cancel₀ (by exact_mod_cast pb.ne' : (b:P)≠0) (add_left_cancel sum)]
  linear_combination mul+z

end
end Splits

#print axioms Splits.Comparison.weighted_arm
#print axioms Splits.Comparison.one_mark
#print axioms Splits.TopPair.bundle_one
#print axioms Splits.TopPair.bundle_two
#print axioms Splits.TopPair.shifted_pair
#print axioms Splits.Comparison.named_deck
#print axioms Splits.weighted_total

