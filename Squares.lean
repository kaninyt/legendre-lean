import Windows
import Replication

/-!
The actual prime indicator on the 2n integers of (n², (n+1)²).
For odd n the interval is read from right to left. A window is counted
once at its last cell if the current blank run is at least h cells long.
The indicator uses the mathematical definition of primality, not an oracle
for any theorem concerning the distribution of primes.
-/
namespace Squares
open Replication Windows

def value (n j : Nat) : Nat :=
  if n%2 = 0 then n*n+1+j else n*n+2*n-j

def phase (n : Nat) : Nat :=
  if n%2 = 0 then n*n+1 else 2*(n*n+2*n)

theorem interval_iff (n p : Nat) :
    n*n < p ∧ p < (n+1)*(n+1) ↔ ∃ j < 2*n, value n j = p := by
  have sq : (n+1)*(n+1) = n*n + 2*n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [sq]
  by_cases e : n%2 = 0
  · simp only [value, if_pos e]
    exact ⟨fun h => ⟨p-(n*n+1), by omega, by omega⟩, by rintro ⟨j,h,rfl⟩; omega⟩
  · simp only [value, if_neg e]
    exact ⟨fun h => ⟨n*n+2*n-p, by omega, by omega⟩, by rintro ⟨j,h,rfl⟩; omega⟩

theorem index_unique {n i j : Nat} (hi : i < 2*n) (hj : j < 2*n)
    (e : value n i = value n j) : i = j := by
  unfold value at e
  split at e <;> omega

noncomputable def flag (p : Nat) : Bool := by
  classical
  exact decide (Prime p)

theorem flag_iff (p : Nat) : flag p = true ↔ Prime p := by
  simp [flag]

noncomputable def read (n j : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => flag (value n j) :: read n (j+1) k

noncomputable def cells (n : Nat) := read n 0 (2*n)
noncomputable def primeCount (n : Nat) := (cells n).count true

def endings (h s : Nat) : List Bool → Nat
  | [] => 0
  | true :: xs => endings h 0 xs
  | false :: xs => (if h ≤ s+1 then 1 else 0) + endings h (s+1) xs

noncomputable def windows (n h : Nat) := endings h 0 (cells n)

def expand : List Bool → List Bool
  | [] => []
  | b :: xs => b :: false :: expand xs

private theorem even_cell {n i : Nat} (hn : 2 ≤ n) (hi : i < n) :
    flag (value n (2*i+1)) = false := by
  have hs : 4 ≤ n*n := Nat.mul_le_mul hn hn
  have hpar : (n*n)%2 = n%2 := by
    rw [Nat.mul_mod]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with h|h <;> rw [h] <;> decide
  have he : value n (2*i+1) % 2 = 0 := by unfold value; split <;> omega
  have hp : 3 < value n (2*i+1) := by unfold value; split <;> omega
  apply Bool.eq_false_iff.mpr
  intro h
  have := ((flag_iff _).mp h).2 2 (Nat.dvd_of_mod_eq_zero he)
  omega

private theorem odd_cell {n i : Nat} (hn : 2 ≤ n) (hi : i < n)
    (h : flag (value n (2*i)) = true) : (phase n + 2*i)%3 ≠ 0 := by
  have hs : 4 ≤ n*n := Nat.mul_le_mul hn hn
  have hp : 3 < value n (2*i) := by unfold value; split <;> omega
  intro hz
  have he : value n (2*i) % 3 = 0 := by
    unfold phase at hz
    unfold value
    split <;> split at hz <;> omega
  have := ((flag_iff _).mp h).2 3 (Nat.dvd_of_mod_eq_zero he)
  omega

private theorem pairs {n : Nat} (hn : 2 ≤ n) (k i : Nat) (hi : i+k ≤ n) :
    ∃ xs : List Bool, xs.length = k ∧ Good (phase n + 2*i) xs ∧
      read n (2*i) (2*k) = expand xs := by
  induction k generalizing i with
  | zero => exact ⟨[], rfl, trivial, rfl⟩
  | succ k ih =>
    obtain ⟨xs,hl,hg,hr⟩ := ih (i+1) (by omega)
    rw [show 2*(i+1) = 2*i+2 by omega] at hg hr
    rw [← Nat.add_assoc] at hg
    refine ⟨flag (value n (2*i)) :: xs, by simp [hl], ?_, ?_⟩
    · cases e : flag (value n (2*i)) with
      | false => exact hg
      | true => exact ⟨odd_cell hn (by omega) e, hg⟩
    · rw [Nat.mul_succ, read, read, even_cell hn (by omega), hr]
      rfl

private theorem marks_count (xs : List Bool) :
    (expand xs).count true = marks xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [expand, marks, ih]

private theorem count_endings {h : Nat} (hh : 1 ≤ h) (s : Nat) (xs : List Bool) :
    (s+1-h) + endings h s (expand xs) = scan h s xs := by
  induction xs generalizing s with
  | nil => simp [expand, endings, scan]
  | cons b xs ih =>
    cases b
    · have e := ih (s+1+1)
      simp only [expand, endings, scan]
      rw [← e]
      split <;> split <;> omega
    · have e := ih (0+1)
      simp only [expand, endings, scan]
      rw [← e]
      split <;> omega

theorem square_board (n : Nat) (hn : 2 ≤ n) :
    ∃ xs : List Bool, xs.length = n ∧ Good (phase n) xs ∧
    primeCount n = marks xs ∧ ∀ h : Nat, 1 ≤ h → windows n h = scan h 0 xs := by
  obtain ⟨xs,hl,hg,hr⟩ := pairs hn n 0 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at hr hg
  refine ⟨xs,hl,hg,?_,?_⟩
  · rw [primeCount, cells, hr, marks_count]
  · intro h hh
    have e := count_endings hh 0 xs
    rw [windows, cells, hr]
    omega

theorem square_lower {n h : Nat} (hn : 2 ≤ n) (hh : 1 ≤ h) :
    bound n (primeCount n) h ≤ windows n h := by
  obtain ⟨xs,hl,_,hm,hw⟩ := square_board n hn
  rw [hm, hw h hh]
  simpa only [hl] using board_lower xs h

theorem square_gain {n q r : Nat} (hn : 2 ≤ n)
    (div : n = (primeCount n + 1)*q + r) (hq : q%3 = 1) :
    let W := windows n (2*q) + windows n (2*q+2)
    2*r + 2*primeCount n ≤ 3*W + 2 ∧ 10*r ≤ 2*primeCount n + 3*W + 2 := by
  obtain ⟨xs,hl,hg,hm,hw⟩ := square_board n hn
  rw [hm] at div
  simp only [hm, hw (2*q) (by omega), hw (2*q+2) (by omega)]
  exact board_gain xs _ q r hg (hl.trans div) hq


/-- Use the canonical quotient and remainder and include the parity
benchmark, so the statement needs no auxiliary gap or residue data. -/
theorem square_two_widths (n : Nat) (hn : 2 ≤ n) :
    let m := primeCount n
    let q := n / (m+1)
    let r := n % (m+1)
    let W := windows n (2*q) + windows n (2*q+2)
    q%3 = 1 → 2*r+1 ≤ W ∧ 2*r+2*m ≤ 3*W+2 ∧ 10*r ≤ 2*m+3*W+2 := by
  intro m q r W hq
  have div : n = (m+1)*q+r := (Nat.div_add_mod n (m+1)).symm
  refine ⟨?_, square_gain hn div hq⟩
  obtain ⟨xs,hl,_,hm,hw⟩ := square_board n hn
  have v : Valid n m (encode xs).1 (encode xs).2 := by
    simpa only [hl, m, hm] using encoded xs
  unfold W
  rw [hw _ (by omega), hw _ (by omega), count_eq, count_eq, cost_formula v div]
  omega

#print axioms square_two_widths
#print axioms interval_iff
#print axioms index_unique
#print axioms square_board
#print axioms square_lower
#print axioms square_gain
end Squares
