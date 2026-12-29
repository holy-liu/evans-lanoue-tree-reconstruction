import Alternating

/-! Observing a single surviving arm. In the two-arm case each
orientation is counted twice because both half stems project to the
same undirected edge. -/
open Finset FirstCut
namespace Splits
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {s A B C D : Finset α} {t A' B' C' D' : Finset β}
    {u W d : Lengths α} {v V r : Lengths β} {m n j k : ℕ}
    {I J L : Finset (Finset α)} {I' J' L' : Finset (Finset β)}
open Polynomial RootBranch
variable {M l a b : ℕ} {i : α}

def oneMass (k a : ℕ) : ℝ := if k=2 then (a:ℝ)+a else a

theorem Crown.opp (p : Crown s W d m) (x : TopPair s d m A B) : s\A=B := by
  rw [x.without,p.retain_eq (singleton_subset_iff.mpr x.snd)]
  simp [gather]

theorem Crown.one_cut_total (p : Crown s W d m) (z : Flat s d m a)
    (eq : (big s d m).card=k) (le : 2≤k) (g : Record → ℝ) :
    nu s W (cutTest (k*m) m (fun _ => g))=
      oneMass k a*∑ A ∈ big s d m,nu A W g := by
  have c := p.size
  rw [eq] at c
  have l := Nat.mul_le_mul_right m le
  have y := p.pos
  by_cases h : k=2
  · obtain ⟨A,B,nx,w⟩ := card_eq_two.mp (eq.trans h)
    have x : TopPair s d m A B := ⟨nx,w⟩
    rw [h,two_mul] at c
    rw [oneMass,if_pos h,h,two_mul,p.both_sides y y c,mix_as_sum,w,
      sum_pair nx,sum_pair nx,sum_pair nx,p.opp x,p.opp x.rev,z _ x.fst,z _ x.snd]
    ring
  · have n : 3*m≤k*m := Nat.mul_le_mul_right _ (by omega)
    have e : big s d (s.card-m)=∅ := by
      apply eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨u,v,w⟩ := mem_big.mp ht
      have := p.width u v;omega
    rw [oneMass,if_neg h,show k*m=m+(s.card-m) by omega,
      p.both_sides y (by omega) (by omega),mix_as_sum,e,sum_empty,add_zero,mul_sum]
    exact sum_congr rfl fun A ha => by rw [z _ ha]

theorem Crown.pure_survivor (p : Crown s W d m) (h : (big s d m).Nonempty) :
    removalSum s W d m ((big s d m).card-1)=∑ A ∈ big s d m,gen A W := by
  · rw [removalSum,complements _ _ (card_pos.mpr h),powersetCard_one,sum_map]
    refine sum_congr rfl fun A hA => ?_
    change gen (retain s d m {A}) W=gen A W
    rw [p.retain_eq (singleton_subset_iff.mpr hA)]
    simp [gather]

theorem Crown.no_survivor (p : Crown s W d m) :
    removalSum s W d m (big s d m).card=1 := by
  rw [removalSum,powersetCard_self,sum_singleton,show rest s (big s d m)=∅ from p.full]
  simp [gen,p.lay.zero,term]

theorem Flat.named_sum (z : Flat s d m a) (W : Lengths α) (j : ℕ) :
    ordinaryAt s W d (big s d m) j=((a^j:ℕ):P)*removalSum s W d m j := by
  rw [ordinaryAt,removalSum,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨x,w⟩ := mem_powersetCard.mp hJ
  rw [uniform_cost (fun C hC => z C (x hC) : ∀ C ∈ J,d C=a),w]

end
end Splits

#print axioms Splits.Crown.opp
#print axioms Splits.Crown.one_cut_total
#print axioms Splits.Crown.pure_survivor
#print axioms Splits.Crown.no_survivor
#print axioms Splits.Flat.named_sum

