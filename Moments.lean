import Squares

namespace Moments
open Squares Windows

/-- At each endpoint the history is stored newest-first. Emit exactly
one mark count if a complete width-h window ends at this cell. -/
def table (h : Nat) (prev : List Bool) : List Bool → List Nat
  | [] => []
  | b :: xs =>
    let next := b :: prev
    let tail := table h next xs
    if h ≤ next.length then ((next.take h).count true) :: tail else tail

def blanks : List Bool → Nat
  | [] => 0
  | false :: xs => blanks xs + 1
  | true :: _ => 0

private theorem blanks_le (xs : List Bool) : blanks xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih => cases b <;> simp [blanks, ih]

private theorem no_marks (h : Nat) (xs : List Bool) (hl : h ≤ xs.length) :
    (xs.take h).count true = 0 ↔ h ≤ blanks xs := by
  induction h generalizing xs with
  | zero => simp
  | succ h ih =>
    cases xs with
    | nil => simp at hl
    | cons b xs =>
      have e := ih xs (by simpa using hl)
      cases b <;> simp [blanks, e]

theorem table_length (h : Nat) (xs prev : List Bool) :
    (table h prev xs).length + (prev.length+1-h) =
      prev.length+xs.length+1-h := by
  induction xs generalizing prev with
  | nil => simp [table]
  | cons b xs ih =>
    have e := ih (b::prev)
    simp only [table, List.length_cons] at *
    split
    · rw [List.length_cons]; omega
    · omega

theorem table_zero {h : Nat} (hh : 1 ≤ h) (xs prev : List Bool) :
    (table h prev xs).count 0 = endings h (blanks prev) xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons b xs ih =>
    simp only [table]
    split
    · rename_i he
      simp only [List.count_cons, ih, beq_iff_eq, no_marks _ _ he]
      cases b <;> simp only [blanks, endings] <;> split <;> omega
    · rename_i he
      rw [ih]
      have hb := blanks_le prev
      simp only [List.length_cons] at he
      cases b <;> simp [blanks, endings, show ¬h ≤ blanks prev+1 by omega]

theorem adjacent (a c : Nat) :
    (2*a+1)*c ≤ c*c+a*(a+1) := by
  rw [show 2*a=a+a by omega]
  by_cases h : c ≤ a
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ c by omega)
    rw [hb]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

def second (xs : List Nat) := (xs.map fun c => c*c).sum

theorem moment (a : Nat) (xs : List Nat) :
    (2*a+1)*xs.sum + a*(a+1)*xs.count 0 ≤
    second xs + a*(a+1)*xs.length := by
  induction xs with
  | nil => simp [second]
  | cons c xs ih =>
    have e := adjacent a c
    simp only [second, List.map_cons, List.sum_cons, List.count_cons, List.length_cons,
      Nat.mul_add (2*a+1), Nat.mul_add (a*(a+1)), Nat.mul_one, beq_iff_eq] at *
    split
    · subst c
      simp only [Nat.mul_zero, Nat.mul_one] at *
      omega
    · simp only [Nat.mul_zero]
      omega

noncomputable def values (n h : Nat) := table h [] (cells n)

theorem values_zero (n : Nat) {h : Nat} (hh : 1 ≤ h) :
    (values n h).count 0 = windows n h := table_zero hh _ []

theorem values_length (n : Nat) {h : Nat} (hh : 1 ≤ h) :
    (values n h).length = 2*n+1-h := by
  have len (k j : Nat) : (read n j k).length = k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih (j+1))
  have e := table_length h (cells n) []
  simp only [cells, len, List.length_nil] at e
  unfold values cells
  omega

theorem square_moment {n h : Nat} (hn : 2 ≤ n) (hh : 1 ≤ h) (a : Nat) :
    (2*a+1)*(values n h).sum + a*(a+1)*bound n (primeCount n) h ≤
    second (values n h) + a*(a+1)*(2*n+1-h) := by
  have e := moment a (values n h)
  rw [values_zero n hh, values_length n hh] at e
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (square_lower hn hh)) _) e

/-- Pool the two widths. Any L certified by one of the three bounds
from Squares.square_two_widths can be inserted into the moment estimate.
Integer rounding absorbs the +2 on the right of the two mod-3 bounds. -/
theorem pooled_moment (n a L : Nat) (hn : 2 ≤ n) :
    let m := primeCount n
    let q := n / (m+1)
    let r := n % (m+1)
    let xs := values n (2*q) ++ values n (2*q+2)
    q%3 = 1 →
    (L ≤ 2*r+1 ∨ 3*L ≤ 2*r+2*m ∨ 2*m+3*L ≤ 10*r) →
    (2*a+1)*xs.sum + a*(a+1)*L ≤ second xs + a*(a+1)*xs.length := by
  intro m q r xs hq hL
  have e : L ≤ xs.count 0 := by
    unfold xs
    rw [List.count_append, values_zero n (by omega), values_zero n (by omega)]
    have b := square_two_widths n hn hq
    change 2*r+1 ≤ windows n (2*q) + windows n (2*q+2) ∧
      2*r+2*m ≤ 3*(windows n (2*q) + windows n (2*q+2))+2 ∧
      10*r ≤ 2*m+3*(windows n (2*q) + windows n (2*q+2))+2 at b
    omega
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) (moment a xs)

#print axioms pooled_moment
#print axioms adjacent
#print axioms moment
#print axioms table_zero
#print axioms table_length
#print axioms values_zero
#print axioms values_length
#print axioms square_moment

end Moments
