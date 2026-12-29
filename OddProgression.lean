import OddRemainder
import SieveTail

/-!
Discrepancies for a finite arithmetic progression with coprime step.
All absolute errors are expressed with integer numerators. For an exact
sum of rational errors one may take a common multiple of the moduli.
-/

namespace OddProgression
open OddRemainder

/-- Number of indices 0 ≤ i < m for which d divides a + i h. -/
def count (a h d : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => count a h d m + if d ∣ a + m*h then 1 else 0

private theorem bezout (h d : Nat) :
    ∃ u v : Nat, h*u = d*v + h.gcd d ∨ d*v = h*u + h.gcd d := by
  induction h using Nat.strongRecOn generalizing d with
  | ind h ih =>
    by_cases hz : h = 0
    · exact ⟨0,1,Or.inr (by simp [hz])⟩
    have pos : 0 < h := by omega
    obtain ⟨u,v,e⟩ := ih (d%h) (Nat.mod_lt _ pos) h
    have eq := congrArg (fun t => t*u) (Nat.div_add_mod d h)
    simp only [Nat.add_mul, Nat.mul_assoc] at eq
    refine ⟨v+d/h*u,u,?_⟩
    rw [Nat.mul_add, Nat.gcd_rec h d]
    rcases e with e | e
    · right; omega
    · left; omega

private theorem inverse {h d : Nat} (hd : 0 < d) (cop : h.Coprime d) :
    ∃ u v w : Nat, h*u + d*v = d*w+1 := by
  obtain ⟨u,v,e⟩ := bezout h d
  rw [cop.gcd_eq_one] at e
  rcases e with e | e
  · exact ⟨u,0,v,by simpa using e⟩
  · refine ⟨u*(d-1),v,h*u,?_⟩
    rw [← Nat.mul_assoc, Nat.mul_sub, Nat.mul_one, Nat.mul_comm d (h*u)]
    have m := Nat.mul_le_mul_left (h*u) hd
    rw [Nat.mul_one] at m
    omega

/-- A progression with coprime step has the same divisibility pattern
as a translated interval of consecutive integers, for each fixed d. -/
theorem translate {h d : Nat} (a : Nat) (hd : 0 < d) (cop : h.Coprime d) :
    ∃ B : Nat, ∀ m : Nat, count a h d m = SieveTail.multiples B m d := by
  obtain ⟨u,v,w,e⟩ := inverse hd cop
  let B := a*u+d-1
  have step (i : Nat) : d ∣ a+i*h ↔ d ∣ B+i+1 := by
    have q : a*u*h+d*(a*v) = a+d*(a*w) := by
      have g := congrArg (fun t => a*t) e
      simpa only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm, Nat.add_comm] using g
    have eq : (B+i+1)*h + d*(a*v) = (a+i*h) + d*(h+a*w) := by
      rw [show B+i+1 = a*u+d+i by unfold B; omega, Nat.add_mul, Nat.add_mul, Nat.mul_add]
      omega
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right d (h+a*w)), ← eq,
      Nat.dvd_add_left (Nat.dvd_mul_right d (a*v))]
    constructor
    · exact cop.symm.dvd_of_dvd_mul_right
    · rintro ⟨j,hj⟩
      exact ⟨j*h,by rw [hj, Nat.mul_assoc]⟩
  refine ⟨B,?_⟩
  intro m
  rw [SieveTail.multiples_eq _ _ _ hd]
  induction m with
  | zero => rfl
  | succ m ih => simp only [count, SieveTail.tally, ih, step m]

def deviation (a h d m : Nat) :=
  (d * count a h d m - m) + (m - d * count a h d m)

/-- The numerator of the error between the actual count and m/d
is strictly below d, even for empty progressions or d = 1. -/
theorem discrepancy {h d : Nat} (a m : Nat) (hd : 0 < d) (cop : h.Coprime d) :
    deviation a h d m < d := by
  obtain ⟨B,e⟩ := translate a hd cop
  rw [deviation, e m, SieveTail.multiples, Nat.mul_sub]
  have h1 := Nat.div_add_mod B d
  have h2 := Nat.div_add_mod (B+m) d
  have h3 := Nat.mod_lt B hd
  have h4 := Nat.mod_lt (B+m) hd
  omega

/-- In the sieve application take A to be a positive common multiple
of ds. Then each summand is exactly A times the absolute error.
The inequality also holds with floor division for arbitrary A. -/
def total (a h m A : Nat) (ds : List Nat) :=
  (ds.map fun d => A/d * deviation a h d m).sum


/-- Every list of odd moduli admits a positive common denominator. -/
theorem common_multiple (ds : List Nat) (odd : ∀ d ∈ ds, ¬ 2 ∣ d) :
    ∃ A : Nat, 0 < A ∧ ∀ d ∈ ds, d ∣ A := by
  induction ds with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons d ds ih =>
    obtain ⟨A,ha,hA⟩ := ih (fun u hu => odd u (by simp [hu]))
    have hd : 0 < d := by
      by_cases hz : d = 0
      · exact False.elim (odd d (by simp) (by simp [hz]))
      · omega
    refine ⟨d*A, Nat.mul_pos hd ha, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · subst u; exact Nat.dvd_mul_right d A
    · exact Nat.dvd_trans (hA u mem) (Nat.dvd_mul_left _ _)

/-- For a common denominator A, the integer summand equals
|A count − A m / d| exactly, with no rounding error. -/
theorem exact_summand {A d : Nat} (a h m : Nat) (div : d ∣ A) :
    A/d * deviation a h d m =
    (A * count a h d m - A/d * m) + (A/d * m - A * count a h d m) := by
  rw [deviation, Nat.mul_add, Nat.mul_sub, Nat.mul_sub, ← Nat.mul_assoc,
    Nat.mul_comm (A/d) d, Nat.mul_div_cancel' div]

private theorem odd_coprime {d : Nat} (odd : ¬ 2 ∣ d) : Nat.Coprime 2 d := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  have h : d%2 ≠ 0 := fun g => odd (Nat.dvd_of_mod_eq_zero g)
  rw [show d%2 = 1 by omega]
  decide

theorem total_bound {L h : Nat} (a m A : Nat) {ds : List Nat}
    (hL : 7257 ≤ L) (hn : ds.Nodup)
    (ok : ∀ d ∈ ds, d ≤ L ∧ ¬ 2 ∣ d ∧ SquareFree d)
    (cop : ∀ d ∈ ds, h.Coprime d) :
    1000 * total a h m A ds ≤ 415 * L * A := by
  have cap := count_le hL hn ok
  have b : total a h m A ds ≤ ds.length*A := by
    clear hn cap
    induction ds with
    | nil => simp [total]
    | cons d ds ih =>
      have hd : 0 < d := by
        have odd := (ok d (by simp)).2.1
        by_cases hz : d = 0
        · exact False.elim (odd (by simp [hz]))
        · omega
      have le := Nat.le_of_lt (discrepancy a m hd (cop d (by simp)))
      have top := Nat.le_trans (Nat.mul_le_mul_left (A/d) le) (Nat.div_mul_le_self A d)
      have tail := ih (fun t ht => ok t (by simp [ht])) (fun t ht => cop t (by simp [ht]))
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add top tail
  have bound := Nat.mul_le_mul_right A cap
  rw [Nat.mul_assoc 1000] at bound
  exact Nat.le_trans (Nat.mul_le_mul_left 1000 b) bound

/-- Sieve the odd members of the interval, in steps of two. -/
theorem odd_bound {L : Nat} (a m A : Nat) {ds : List Nat}
    (hL : 7257 ≤ L) (hn : ds.Nodup)
    (ok : ∀ d ∈ ds, d ≤ L ∧ ¬ 2 ∣ d ∧ SquareFree d) :
    1000 * total a 2 m A ds ≤ 415 * L * A :=
  total_bound a m A hL hn ok (fun d hd => odd_coprime (ok d hd).2.1)

/-- Sieve the odd multiples of an odd prime p, in steps of 2p.
The sieve moduli have only prime divisors below p. -/
theorem odd_multiples_bound {L p : Nat} (a m A : Nat) {ds : List Nat}
    (hp : Replication.Prime p) (hL : 7257 ≤ L) (hn : ds.Nodup)
    (ok : ∀ d ∈ ds, d ≤ L ∧ ¬ 2 ∣ d ∧ SquareFree d)
    (excl : ∀ d ∈ ds, ¬ p ∣ d) :
    1000 * total a (2*p) m A ds ≤ 415 * L * A := by
  apply total_bound a m A hL hn ok
  intro d hd
  apply (odd_coprime (ok d hd).2.1).mul_left
  rcases hp.2 _ (Nat.gcd_dvd_left p d) with one | same
  · exact Nat.coprime_iff_gcd_eq_one.mpr one
  · have div := Nat.gcd_dvd_right p d
    rw [same] at div
    exact False.elim (excl d hd div)

#print axioms translate
#print axioms discrepancy
#print axioms common_multiple
#print axioms exact_summand
#print axioms total_bound
#print axioms odd_bound
#print axioms odd_multiples_bound
end OddProgression
