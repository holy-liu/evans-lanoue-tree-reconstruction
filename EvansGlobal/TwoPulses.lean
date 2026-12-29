import EdgeLoss

/-! Unmixing at most two sequential-cut corrections. The total stem
mass is known from the ordinary cut at the same size. -/

open EdgeLoss
namespace EdgeLoss
noncomputable section
variable {ι : Type} {i : ι} {p q r s : ι → ℝ}
variable {e a b c d x y z w : ℝ}

def duplex (e a b x y : ℝ) (p q : ι → ℝ) (u : ℝ) (j : ι) :=
  jump e a x u*p j+jump e b y u*q j

def Tandem (a b x y : ℝ) (p q : ι → ℝ) (c d z w : ℝ) (r s : ι → ℝ) :=
  a=c ∧ b=d ∧ x=z ∧ y=w ∧
    ((p=r ∧ q=s) ∨ (a=b ∧ x=y ∧ ∀ j,p j+q j=r j+s j))

theorem tandem_swap (k : Tandem a b x y p q c d z w r s) :
    Tandem b a y x q p d c w z s r := by
  obtain ⟨h,l,t,u,k⟩ := k
  refine ⟨l,h,u,t,?_⟩
  rcases k with ⟨v,g⟩|⟨v,g,k⟩
  · exact .inl ⟨g,v⟩
  · exact .inr ⟨v.symm,g.symm,fun j => by rw [add_comm,k,add_comm]⟩

theorem duplex_comm (e a b x y : ℝ) (p q : ι → ℝ) :
    duplex e a b x y p q=duplex e b a y x q p := by
  funext u j;rw [duplex,duplex,add_comm]

theorem start_pair (ep : 0<e) (ha : 0<a) (hb : 0<b)
    (k : x≤y) (fp : p i=1) (fq : q i=1) :
    duplex e a b x y p q x i=e+a+if x=y then e+b else 0 := by
  unfold duplex
  rw [fp,fq,mul_one,mul_one,start ep ha]
  rcases k.eq_or_lt with h|h
  · rw [h,start ep hb,if_pos rfl]
  · rw [vanish ep hb.le h,if_neg h.ne]

theorem start_one_less (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (fp : p i=1) (fr : r i=1) (fs : s i=1)
    (t : a=b+c) (h : ∀ u j,jump e a x u*p j=duplex e b c y z r s u j) (k : y≤z) : False := by
  have v := h y i
  rw [fp,mul_one,start_pair ep hb hc k fr fs] at v
  rcases lt_trichotomy x y with l|l|l
  · have g := h x i
    rw [duplex,fp,mul_one,start ep ha,vanish ep hb.le l,vanish ep hc.le (l.trans_le k)] at g
    linarith
  · rw [l,start ep ha] at v
    split at v <;> linarith
  · rw [vanish ep ha.le l] at v
    split at v <;> linarith

theorem single_double (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (fp : p i=1) (fr : r i=1) (fs : s i=1)
    (t : a=b+c) (h : ∀ u j,jump e a x u*p j=duplex e b c y z r s u j) : False := by
  rcases le_total y z with g|g
  · exact start_one_less ep ha hb hc fp fr fs t h g
  · rw [duplex_comm] at h
    exact start_one_less ep ha hc hb fp fs fr (by linarith) h g

theorem pair_order (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (k : x≤y) (m : z≤w) (h : ∀ u j,duplex e a b x y p q u j=duplex e c d z w r s u j) :
    x=z := by
  rcases lt_trichotomy x z with l|l|l
  · have v := h x i
    rw [start_pair ep ha hb k fp fq,duplex,vanish ep hc.le l,vanish ep hd.le (l.trans_le m)] at v
    split at v <;> linarith
  · exact l
  · have v := h z i
    rw [start_pair ep hc hd m fr fs,duplex,vanish ep ha.le l,vanish ep hb.le (l.trans_le k)] at v
    split at v <;> linarith

theorem first_unique (ep : 0<e) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (fp : p i=1) (fq : q i=1) (fr : r i=1) (fs : s i=1)
    (t : a+b=c+d) (k : x<y) (m : x≤w)
    (h : ∀ u j,duplex e a b x y p q u j=duplex e c d x w r s u j) :
    Tandem a b x y p q c d x w r s := by
  have v := h x i
  rw [start_pair ep ha hb k.le fp fq,start_pair ep hc hd m fr fs,if_neg k.ne] at v
  have lt : x<w := by
    rcases m.eq_or_lt with g|g
    · rw [if_pos g] at v;linarith
    · exact g
  rw [if_neg lt.ne] at v
  have ac : a=c := by linarith
  subst c
  have pr : p=r := by
    funext j
    have l := h x j
    simp only [duplex,start ep ha,vanish ep hb.le k,vanish ep hd.le lt,zero_mul,add_zero] at l
    exact mul_left_cancel₀ (add_pos ep ha).ne' l
  subst r
  obtain ⟨y',b',q'⟩ := one_arm (e:=e) (u:=y) (u':=w) i q s ep hb hd fq fs
    (fun u j => add_left_cancel (h u j))
  exact ⟨rfl,b',rfl,y',.inl ⟨rfl,q'⟩⟩

end
end EdgeLoss

#print axioms EdgeLoss.tandem_swap
#print axioms EdgeLoss.duplex_comm
#print axioms EdgeLoss.start_pair
#print axioms EdgeLoss.start_one_less
#print axioms EdgeLoss.single_double
#print axioms EdgeLoss.pair_order
#print axioms EdgeLoss.first_unique

