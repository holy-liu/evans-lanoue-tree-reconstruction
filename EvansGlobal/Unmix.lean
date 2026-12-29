import TwoPulses

/-! Two corrections with coincident leading totals, including coincident
stem lengths and cancellation at the central charge. -/

open EdgeLoss
namespace EdgeLoss
noncomputable section
variable {ι : Type} {i : ι} {p q r s : ι → ℝ}
variable {e a b c d x y z w : ℝ}

theorem tandem_reverse (k : Tandem a b x y p q c d z w r s) :
    Tandem c d z w r s a b x y p q := by
  obtain ⟨rfl,rfl,rfl,rfl,g⟩ := k
  rcases g with ⟨rfl,rfl⟩|⟨t,h,g⟩
  · exact ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,rfl,.inr ⟨t,h,fun i => (g i).symm⟩⟩

theorem coincide_stem (ep : 0<e) (ha : 0<a)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e c d x x r s u j) :
    a=c ∨ a=d := by
  by_contra n
  obtain ⟨n,m⟩ := not_or.mp n
  have l := h (x+a) i
  have z : spike x (x+a)=0 := if_neg (by linarith)
  have g : spike (x+a) (x+a)=1 := if_pos rfl
  have j : spike (x+c) (x+a)=0 := if_neg (by intro w;exact n (by linarith))
  have k : spike (x+d) (x+a)=0 := if_neg (by intro w;exact m (by linarith))
  simp only [duplex,fp,fq,fr,fs,mul_one,jump,z,g,j,k] at l
  have w := congrArg (·*spike (x+e) (x+a)) t
  have v : 0≤spike (x+b) (x+a) := by unfold spike;split <;> norm_num
  linarith [mul_nonneg ep.le v]

theorem unmix_first (ep : 0<e) (ha : 0<a) (ab : a≠b) (ae : a≠e)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e a b x x r s u j) :
    p=r := by
  funext j
  have l := h (x+a) j
  have z : spike x (x+a)=0 := if_neg (by linarith)
  have g : spike (x+a) (x+a)=1 := if_pos rfl
  have m : spike (x+b) (x+a)=0 := if_neg (by intro w;exact ab (by linarith))
  have n : spike (x+e) (x+a)=0 := if_neg (by intro w;exact ae (by linarith))
  simp only [duplex,jump,z,g,m,n,sub_self,mul_zero,zero_mul,add_zero] at l
  exact mul_left_cancel₀ (by simp [ep.ne']) l

theorem unmix_equal (ep : 0<e) (ha : 0<a) (hb : 0<b)
    (h : ∀ u j,duplex e a b x x p q u j=duplex e a b x x r s u j) :
    Tandem a b x x p q a b x x r s := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have g (j : ι) := h x j
  simp only [duplex,start ep ha,start ep hb] at g
  by_cases z : a=b
  · subst b
    right
    refine ⟨rfl,rfl,fun j => ?_⟩
    have l := g j
    rw [← mul_add,← mul_add] at l
    exact mul_left_cancel₀ (add_pos ep ha).ne' l
  left
  by_cases v : a=e
  · have h' (u : ℝ) (j : ι) : duplex e b a x x q p u j=duplex e b a x x s r u j := by
      rw [duplex_comm,duplex_comm _ b a x x s r,h]
    have eq := unmix_first ep hb (Ne.symm z) (by rw [← v];exact Ne.symm z) h'
    subst s
    exact ⟨funext fun j => mul_left_cancel₀ (add_pos ep ha).ne' (add_right_cancel (g j)),rfl⟩
  have eq := unmix_first ep ha z v h
  subst r
  exact ⟨rfl,funext fun j => mul_left_cancel₀ (add_pos ep hb).ne' (add_left_cancel (g j))⟩

def Coupled (a b x y : ℝ) (p q : ι → ℝ) (c d z w : ℝ) (r s : ι → ℝ) :=
  Tandem a b x y p q c d z w r s ∨ Tandem a b x y p q d c w z s r

theorem coupled_left (h : Coupled b a y x q p c d z w r s) :
    Coupled a b x y p q c d z w r s := h.symm.imp tandem_swap tandem_swap

theorem coupled_sorted (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x≤y) (m : z≤w)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  have eq := pair_order ep ha hb hc hd fp fq fr fs k m h
  subst z
  rcases k.eq_or_lt with l|l
  · subst y
    rcases m.eq_or_lt with v|v
    · subst w
      rcases coincide_stem ep ha fp fq fr fs t h with z|z
      · subst c
        have := add_left_cancel t
        subst d
        exact .inl (unmix_equal ep ha hb h)
      · subst d
        have : b=c := by linarith
        subst c
        exact .inr (unmix_equal ep ha hb (fun u j => by rw [duplex_comm _ a b x x s r,h]))
    · exact .inl (tandem_reverse (first_unique ep hc hd ha hb fr fs fp fq t.symm v
        le_rfl (fun u j => (h u j).symm)))
  · exact .inl (first_unique ep ha hb hc hd fp fq fr fs t l m h)

theorem coupled_half (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x≤y)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  rcases le_total z w with l|l
  · exact coupled_sorted ep ha hb hc hd fp fq fr fs t k l h
  · have g := coupled_sorted ep ha hb hd hc fp fq fs fr (by linarith) k l
      (fun u j => by rw [duplex_comm _ d c w z s r,h])
    exact Or.symm g

theorem coupled (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    Coupled a b x y p q c d z w r s := by
  rcases le_total x y with k|k
  · exact coupled_half ep ha hb hc hd fp fq fr fs t k h
  · exact coupled_left (coupled_half ep hb ha hc hd fq fp fr fs (by linarith) k
      (fun u j => by rw [duplex_comm _ b a y x q p,h]))

end
end EdgeLoss

#print axioms EdgeLoss.tandem_reverse
#print axioms EdgeLoss.coincide_stem
#print axioms EdgeLoss.unmix_first
#print axioms EdgeLoss.unmix_equal
#print axioms EdgeLoss.coupled_left
#print axioms EdgeLoss.coupled_sorted
#print axioms EdgeLoss.coupled_half
#print axioms EdgeLoss.coupled

