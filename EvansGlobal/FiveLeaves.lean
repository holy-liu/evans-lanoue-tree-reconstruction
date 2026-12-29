import Init.Data.List.Sort.Lemmas

/-! A finite certificate in edge-split coordinates. A split contributes
precisely when the selected leaves meet both sides of the split.
Every subset of the five leaves is used in each marginal table.
The joint test uses all 60 ordered triples of distinct leaves. -/
namespace FiveLeaves

def leaves : List Nat := [0,1,2,3,4]
abbrev Cut := Nat × List Nat
abbrev Tree := List Cut
def make (a b c d e : Nat) : Tree :=
  [(a,[0]), (b,[1]), (c,[2]), (d,[3]), (e,[4]), (2,[0,1]), (1,[2,3])]
def left  := make 1 2 2 3 1
def right := make 1 3 1 2 2

def span (t : Tree) (s : List Nat) : Nat :=
  (t.map fun e =>
    if s.any (fun x => e.2.contains x) && s.any (fun x => !(e.2.contains x))
    then e.1 else 0).sum

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i :: l => let p := subsets l; p ++ p.map (i :: ·)

def row (t : Tree) (k : Nat) : List Nat :=
  ((subsets leaves).filter (fun s => s.length == k)).map (span t)

def ins (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: ins v xs

def sorted : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sorted xs)

theorem ins_perm (v : Nat) (xs : List Nat) :
    List.Perm (v :: xs) (ins v xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons x ih)

theorem sorted_perm (xs : List Nat) : List.Perm xs (sorted xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (List.Perm.cons x ih).trans (ins_perm _ _)

def test (k : Nat) : Bool :=
  sorted (row left k) == sorted (row right k)

def triples : List (List Nat) :=
  leaves.flatMap fun x =>
    (leaves.erase x).flatMap fun y =>
      ((leaves.erase x).erase y).map (fun z => [x,y,z])

def count (t : Tree) : Nat :=
  (triples.filter (fun s => span t (s.take 2) == 3 && span t s == 8)).length

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem tables : test 0 ∧ test 1 ∧ test 2 ∧ test 3 ∧ test 4 ∧ test 5 := by
  decide +kernel

theorem equal_marginals (k : Nat) (hk : k ≤ 5) :
    List.Perm (row left k) (row right k) := by
  obtain ⟨a,b,c,d,e,f⟩ := tables
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  have u : test k = true := by
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
  unfold test at u
  have w := eq_of_beq u
  have l := sorted_perm (row left k)
  rw [w] at l
  exact l.trans (sorted_perm _).symm

theorem unequal_joint :
    triples.length = 60 ∧ count left = 2 ∧ count right = 0 := by
  decide +kernel

end FiveLeaves
#print axioms FiveLeaves.tables
#print axioms FiveLeaves.equal_marginals
#print axioms FiveLeaves.unequal_joint
