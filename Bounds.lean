import Moments

/-!
An integer refinement of the usual second-moment and scaled Young bounds.
Write T = number of windows minus a certified lower bound on empty windows.
After clearing denominators the remainder term is retained exactly.
-/
namespace Bounds
open Moments Squares Windows

private theorem expand_square (T a b : Nat) :
    T*((2*a+1)*(T*a+b)) + b*b =
    (T*a+b)*(T*a+b) + T*(a*(a+1)*T) + T*b := by
  rw [show 2*a = a+a by omega]
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  ac_rfl

private theorem zero_sum (xs : List Nat) (hl : xs.length ≤ xs.count 0) :
    xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : xs.count 0 ≤ xs.length := List.count_le_length
    simp only [List.length_cons, List.count_cons, beq_iff_eq] at hl
    split at hl
    · rw [List.sum_cons, ih (by omega)]
      omega
    · omega

/-- For a list of nonnegative counts, put S = sum and Q = sum of squares.
If at most T slots are occupied and b = S mod T, then S² + b(T-b) ≤ TQ. -/
theorem corrected (xs : List Nat) (L : Nat) (hL : L ≤ xs.count 0) :
    let T := xs.length - L
    let b := xs.sum % T
    xs.sum * xs.sum + b*(T-b) ≤ T * second xs := by
  intro T b
  let a := xs.sum / T
  have ht : T + L = xs.length := Nat.sub_add_cancel (Nat.le_trans hL List.count_le_length)
  have div : T*a+b = xs.sum := Nat.div_add_mod _ _
  have h := moment a xs
  rw [← ht, Nat.mul_add (a*(a+1)) T L] at h
  have le := Nat.mul_le_mul_left (a*(a+1)) hL
  have bound : (2*a+1)*xs.sum ≤ second xs + a*(a+1)*T := by omega
  have hmul := Nat.mul_le_mul_left T bound
  rw [Nat.mul_add T] at hmul
  have e := expand_square T a b
  rw [div] at e
  by_cases z : T = 0
  · have he : xs.sum = 0 := by
      have hl : xs.length ≤ xs.count 0 := by omega
      exact zero_sum xs hl
    rw [he,z]
    simp
  · have hb : b ≤ T := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have id : b*(T-b)+b*b = T*b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb, Nat.mul_comm]
    omega

private theorem young (u v : Nat) : 2*u*v ≤ u*u + v*v := by
  rw [show 2*u = u+u by omega]
  rcases Nat.le_total u v with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega

/-- The scale is p/d for positive p and d. This form avoids division. -/
theorem scaled (xs : List Nat) (L p d : Nat) (hL : L ≤ xs.count 0) :
    let T := xs.length - L
    let b := xs.sum % T
    2*p*d*xs.sum*T + d*d*(b*(T-b)) ≤
      (p*p*T + d*d*second xs)*T := by
  intro T b
  have h : xs.sum * xs.sum + b*(T-b) ≤ T*second xs := corrected xs L hL
  have e := Nat.mul_le_mul_left (d*d) h
  rw [Nat.mul_add] at e
  have y := young (p*T) (d*xs.sum)
  rw [show 2*(p*T)*(d*xs.sum) = 2*p*d*xs.sum*T by ac_rfl,
      show p*T*(p*T) = p*p*T*T by ac_rfl,
      show d*xs.sum*(d*xs.sum) = d*d*(xs.sum*xs.sum) by ac_rfl] at y
  rw [Nat.add_mul, show d*d*second xs*T = d*d*(T*second xs) by ac_rfl]
  omega

theorem square_corrected {n h : Nat} (hn : 2 ≤ n) (hh : 1 ≤ h) :
    let xs := values n h
    let T := 2*n+1-h - bound n (primeCount n) h
    let b := xs.sum % T
    xs.sum * xs.sum + b*(T-b) ≤ T * second xs := by
  have e := corrected (values n h) (bound n (primeCount n) h)
    (by rw [values_zero n hh]; exact square_lower hn hh)
  rw [values_length n hh] at e
  exact e

/-- Apply the mod-3 estimate, rounding its lower bound up to an integer. -/
theorem pooled_corrected (n L : Nat) (hn : 2 ≤ n) :
    let m := primeCount n
    let q := n / (m+1)
    let r := n % (m+1)
    let xs := values n (2*q) ++ values n (2*q+2)
    let T := xs.length - L
    let b := xs.sum % T
    q%3 = 1 →
    (L ≤ 2*r+1 ∨ 3*L ≤ 2*r+2*m ∨ 2*m+3*L ≤ 10*r) →
    xs.sum * xs.sum + b*(T-b) ≤ T * second xs := by
  intro m q r xs T b hq hL
  apply corrected xs L
  unfold xs
  rw [List.count_append, values_zero n (by omega), values_zero n (by omega)]
  have e := square_two_widths n hn hq
  change 2*r+1 ≤ windows n (2*q) + windows n (2*q+2) ∧
    2*r+2*m ≤ 3*(windows n (2*q) + windows n (2*q+2))+2 ∧
    10*r ≤ 2*m+3*(windows n (2*q) + windows n (2*q+2))+2 at e
  omega

private theorem flag_small {p : Nat} (lo : 4 < p) (hi : p < 25) :
    flag p = decide (p%2 ≠ 0 ∧ p%3 ≠ 0) := by
  have e : Replication.Prime p ↔ p%2 ≠ 0 ∧ p%3 ≠ 0 := by
    constructor
    · intro hp
      constructor
      · intro h
        have := hp.2 2 (Nat.dvd_of_mod_eq_zero h)
        omega
      · intro h
        have := hp.2 3 (Nat.dvd_of_mod_eq_zero h)
        omega
    · intro h
      apply Classical.byContradiction
      intro hp
      obtain ⟨d,hd,hu,dv⟩ := Replication.small_factor (n:=4) (by omega) hi hp
      have hm := Nat.mod_eq_zero_of_dvd dv
      rcases show d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl|rfl|rfl <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff, decide_eq_true_eq, e]

theorem cells_four :
    cells 4 = [true,false,true,false,false,false,true,false] := by
  change Squares.read 4 0 8 = _
  simp only [Squares.read]
  have small (j : Nat) (h : j < 8) :
      flag (value 4 j) = decide ((17+j)%2 ≠ 0 ∧ (17+j)%3 ≠ 0) := by
    change flag (17+j) = _
    exact flag_small (by omega) (by omega)
  simp (disch := decide) only [small]
  decide

/-- At n = 4 the two widths 2 and 4 give exact equality in both bounds. -/
theorem example_four :
    let xs := values 4 2 ++ values 4 4
    let T := xs.length - 2
    let b := xs.sum % T
    primeCount 4 = 3 ∧ xs.count 0 = 2 ∧ xs.length = 12 ∧
    xs.sum = 11 ∧ second xs = 13 ∧ b*(T-b) = 9 ∧
    xs.sum*xs.sum + b*(T-b) = T*second xs := by
  simp only [values, primeCount, cells_four]
  decide

#print axioms example_four
#print axioms pooled_corrected
#print axioms corrected
#print axioms scaled
#print axioms square_corrected
end Bounds
