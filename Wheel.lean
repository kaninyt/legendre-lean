import Replication

/-!
Uniform elementary sieve through 23. Prefixes count the half-open
interval [0,n). The errors are tracked for pairs of endpoints and hence
apply to arbitrary translates without doubling the final error.
-/
namespace Wheel
open Replication

private def survives (ps : List Nat) (n : Nat) : Prop :=
  ∀ d ∈ ps, ¬ d ∣ n

private instance (ps : List Nat) (n : Nat) : Decidable (survives ps n) := by
  unfold survives
  infer_instance

private def pref (ps : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref ps n + if survives ps n then 1 else 0

/-- Number of multiples of p in [0,n), including 0 for n > 0. -/
private def hits (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hits p n + if p ∣ n then 1 else 0

private theorem hit_eq {p n : Nat} (hu : n ≤ p*hits p n)
    (hv : p*hits p n < n+p) (hd : p ∣ n) : p*hits p n = n := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : hits p n ≤ k
  · have := Nat.mul_le_mul_left p h
    omega
  have := Nat.mul_le_mul_left p (show k+1 ≤ hits p n by omega)
  rw [Nat.mul_succ] at this
  omega

private theorem hit_bounds {p : Nat} (hp : 0 < p) (n : Nat) :
    n ≤ p*hits p n ∧ p*hits p n < n+p := by
  induction n with
  | zero => simp [hits, hp]
  | succ n ih =>
    rw [hits]
    by_cases h : p ∣ n
    · have e := hit_eq ih.1 ih.2 h
      rw [if_pos h, Nat.mul_succ]
      omega
    · have ne : n ≠ p*hits p n := fun e => h ⟨_, e⟩
      simp only [if_neg h, Nat.add_zero]
      omega

private theorem scale {ps : List Nat} {p : Nat} (cop : ∀ d ∈ ps, Nat.Coprime d p)
    (n : Nat) : survives ps (p*n) ↔ survives ps n := by
  constructor
  · intro h d hd hdiv
    exact h d hd (Nat.dvd_mul_left_of_dvd hdiv p)
  · intro h d hd hdiv
    exact h d hd ((cop d hd).dvd_of_dvd_mul_left hdiv)

private theorem sieve {ps : List Nat} {p : Nat} (hp : 0 < p)
    (cop : ∀ d ∈ ps, Nat.Coprime d p) (n : Nat) :
    pref (p::ps) n + pref ps (hits p n) = pref ps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have test : survives (p::ps) n ↔ ¬p ∣ n ∧ survives ps n := by simp [survives]
    rw [pref, pref, hits]
    by_cases hd : p ∣ n
    · have e := hit_eq (hit_bounds hp n).1 (hit_bounds hp n).2 hd
      have h : survives ps (hits p n) ↔ survives ps n := by
        rw [← scale cop (hits p n), e]
      rw [if_pos hd, pref, if_neg (fun v => (test.mp v).1 hd)]
      simp only [h]
      omega
    · rw [if_neg hd, Nat.add_zero]
      have h : survives (p::ps) n ↔ survives ps n := by simp [test, hd]
      simp only [h]
      omega

private def accurate (ps : List Nat) (D A E : Nat) : Prop :=
  ∀ l u, D*pref ps u + A*l ≤ D*pref ps l + A*u + E

private theorem advance {ps : List Nat} {D A E : Nat} (p : Nat)
    (cop : ∀ d ∈ ps, Nat.Coprime d (p+1)) (old : accurate ps D A E) :
    accurate ((p+1)::ps) (D*(p+1)) (A*p) ((p+1)*E+(p+1)*E+A*p) := by
  intro l u
  have hp : 0 < p+1 := Nat.succ_pos _
  have h := Nat.mul_le_mul_left (p+1) (old l u)
  have h' := Nat.mul_le_mul_left (p+1) (old (hits (p+1) u) (hits (p+1) l))
  have left := Nat.mul_le_mul_left A (hit_bounds hp u).1
  have right := Nat.mul_le_mul_left A
    (show (p+1)*hits (p+1) l ≤ l+p from by
      have := (hit_bounds hp l).2
      omega)
  rw [← sieve hp cop u, ← sieve hp cop l] at h
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h h' left right ⊢
  omega


private def test (n : Nat) :=
  (n%2 != 0) && (n%3 != 0) && (n%5 != 0) && (n%7 != 0) &&
    (n%11 != 0) && (n%13 != 0)

private def verify (n s : Nat) : Nat → Bool
  | 0 => s == 5760
  | k+1 => (30030*s ≤ 5760*n + 100770) &&
    (5760*n ≤ 30030*s + 106530) &&
    verify (n+1) (s + if test n then 1 else 0) k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 0 0 30030 = true := by decide +kernel

private def base : List Nat := [13,11,7,5,3,2]

private theorem test_iff (n : Nat) : test n = true ↔ survives base n := by
  simp [test, survives, base, Nat.dvd_iff_mod_eq_zero]
  omega

private def close (i : Nat) : Prop :=
  30030*pref base i ≤ 5760*i + 100770 ∧ 5760*i ≤ 30030*pref base i + 106530

private theorem sound (n k : Nat) (ok : verify n (pref base n) k = true) :
    pref base (n+k) = 5760 ∧ ∀ i, n ≤ i → i < n+k → close i := by
  induction k generalizing n with
  | zero =>
    simp only [verify, beq_iff_eq] at ok
    exact ⟨ok, fun i h1 h2 => by omega⟩
  | succ k ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, test_iff] at ok
    have e : verify (n+1) (pref base (n+1)) k = true := by
      rw [pref]
      exact ok.2
    have h := ih (n+1) e
    rw [show n+(k+1) = n+1+k by omega]
    refine ⟨h.1, ?_⟩
    intro i hi hu
    by_cases eq : n = i
    · subst i; exact ok.1
    exact h.2 i (by omega) hu

private theorem base_estimate : accurate base 30030 5760 207300 := by
  have checked' := sound 0 30030 checked
  have periodic (n : Nat) : pref base (n+30030) = pref base n + 5760 := by
    induction n with
    | zero => exact checked'.1
    | succ n ih =>
      have eq : survives base (n+30030) ↔ survives base n := by
        unfold survives
        have all : ∀ d ∈ base, d ∣ 30030 := by decide
        constructor
        · intro h d hd hdv
          exact h d hd (Nat.dvd_add hdv (all d hd))
        · intro h d hd hdv
          exact h d hd ((Nat.dvd_add_iff_left (all d hd)).mpr hdv)
      rw [show n+1+30030 = n+30030+1 by omega, pref, ih, pref]
      simp only [eq]
      omega
  have every (n : Nat) : close n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 30030
      · exact checked'.2 n (by omega) h
      · obtain ⟨m,hm⟩ : ∃ m, n = m+30030 := ⟨n-30030, by omega⟩
        have h' := ih m (by omega)
        unfold close at *
        rw [hm, periodic]
        omega
  intro l u
  have a := every l
  have b := every u
  unfold close at a b
  omega

private def primes : List Nat := [23,19,17,13,11,7,5,3,2]

/-- The residue classes avoiding all prime divisors up to 23. -/
def good (n : Nat) : Prop := survives primes n

instance (n : Nat) : Decidable (good n) := by
  unfold good
  infer_instance

def cnt (l : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cnt l k + if good (l+k) then 1 else 0

theorem cnt_zero (l : Nat) : cnt l 0 = 0 := rfl

theorem cnt_step (l k : Nat) :
    cnt l (k+1) = cnt l k + (if good (l+k) then 1 else 0) := rfl

theorem prime_good {p : Nat} (hp : Prime p) (hl : 23 < p) : good p := by
  intro d hd hdv
  have := hp.2 d hdv
  have e : ∀ u ∈ primes, 2 ≤ u ∧ u ≤ 23 := by decide
  have := e d hd
  omega

private theorem translate (l k : Nat) :
    pref primes l + cnt l k = pref primes (l+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cnt_step, ← Nat.add_assoc, ih, ← Nat.add_assoc l k 1, pref]
    rfl

private theorem certificate : accurate primes 223092870 36495360 12594153120 := by
  have h17 : accurate [17,13,11,7,5,3,2] 510510 92160 7140360 :=
    advance 16 (by decide) base_estimate
  have h19 : accurate [19,17,13,11,7,5,3,2] 9699690 1658880 272992560 :=
    advance 18 (by decide) h17
  have h23 : accurate [23,19,17,13,11,7,5,3,2] 223092870 36495360 12594153120 :=
    advance 22 (by decide) h19
  exact h23

/-- The exact product density for the sieve and an explicit endpoint error. -/
theorem density_exact (l k : Nat) :
    223092870 * cnt l k ≤ 36495360 * k + 12594153120 := by
  have e := certificate l (l+k)
  rw [← translate l k, Nat.mul_add, Nat.mul_add] at e
  omega

theorem density (l k : Nat) :
    1000 * cnt l k ≤ 172 * k + 128000 := by
  have e := density_exact l k
  omega

theorem density_fine (l k : Nat) :
    10000 * cnt l k ≤ 1636 * k + 570000 := by
  have e := density_exact l k
  omega

#print axioms density_fine
#print axioms cnt_zero
#print axioms cnt_step
#print axioms prime_good
#print axioms density_exact
#print axioms density

end Wheel
