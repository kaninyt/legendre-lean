import Std

/-!
Exact integer bounds for the square-divisor error in a short interval.
No logarithms, floating point operations or tables of primes are used.
-/

namespace SieveScale

set_option exponentiation.threshold 1500

theorem fourth_floor (x : Nat) : ∃ t : Nat, t^4 ≤ x ∧ x < (t+1)^4 := by
  induction x with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ x ih =>
    obtain ⟨t, h, e⟩ := ih
    by_cases lt : x+1 < (t+1)^4
    · exact ⟨t, by omega, lt⟩
    · have a := Nat.pow_lt_pow_left (show t+1 < t+1+1 by omega) (show 4 ≠ 0 by decide)
      exact ⟨t+1, by omega, by omega⟩

/-- b^317 ≤ X^100 encodes b ≤ X^(1/3.17). -/
theorem upper_cutoff {X H b : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 2*X ≤ H^2) (hb : b^317 ≤ X^100) :
    (80*b)^4 ≤ H^3 := by
  have hc : (80^4)^317 ≤ 2^400 * 4000000000000000^151 := by decide
  have h1 := Nat.le_trans hc (Nat.mul_le_mul_left (2^400) (Nat.pow_le_pow_left hH 151))
  have h2 : (b^4)^317 ≤ X^400 := by
    have e := Nat.pow_le_pow_left hb 4
    rwa [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 317 4, Nat.pow_mul b] at e
  have h3 := Nat.pow_le_pow_left hX 400
  rw [Nat.mul_pow, ← Nat.pow_mul] at h3
  apply (Nat.pow_le_pow_iff_left (by decide : 317 ≠ 0)).mp
  rw [Nat.mul_pow, Nat.mul_pow (80^4), ← Nat.pow_mul H]
  refine Nat.le_trans (Nat.mul_le_mul h1 h2) ?_
  rw [Nat.mul_right_comm (2^400)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h3) (by rw [← Nat.pow_add]; exact Nat.le_refl _)

theorem scale_cutoff {H a T : Nat} (hH : 4000000000000000 ≤ H)
    (ha : H ≤ 2*a^4) (ht : H^3 < (T+1)^4) :
    1000000000 ≤ T ∧ 1000*H ≤ 1190*a*T := by
  have ht' : 1000000000 ≤ T := by
    have f : 1000000000^4 ≤ 4000000000000000^3 := by decide
    have e := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
      (Nat.lt_of_le_of_lt (Nat.le_trans f (Nat.pow_le_pow_left hH 3)) ht)
    omega
  have hc : 10000^4*2 ≤ 11893^4 := by decide
  have e : (10000*H)^4 ≤ (11893*a*(T+1))^4 := by
    rw [Nat.mul_pow, Nat.mul_pow (11893*a), Nat.mul_pow 11893]
    have e1 := Nat.mul_le_mul_left (10000^4) ha
    rw [← Nat.mul_assoc] at e1
    have e2 := Nat.le_trans e1 (Nat.mul_le_mul_right _ hc)
    rw [show H^4 = H*H^3 by rw [Nat.pow_succ, Nat.mul_comm]]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul e2 (Nat.le_of_lt ht)
  have v := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp e
  have g := Nat.mul_le_mul_right a (show 11893*(T+1) ≤ 11900*T by omega)
  rw [Nat.mul_right_comm 11893, Nat.mul_right_comm 11900] at g
  rw [Nat.mul_assoc 11893, Nat.mul_assoc 11900] at g
  rw [Nat.mul_assoc 11893] at v
  rw [Nat.mul_assoc 1190]
  exact ⟨ht', by omega⟩

theorem division_bounds {H a T : Nat} (ha : 7498 ≤ a) (ht : 1000000000 ≤ T)
    (h : 1000*H ≤ 1190*a*T) :
    1000*(H/(a-1)) ≤ 1191*T ∧ 1000000*(H/(a*a)+1) ≤ 159*T := by
  have h1 : 1000*(H/(a-1)) ≤ 1191*T := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a-1 by omega)
    rw [Nat.mul_assoc 1000, Nat.mul_sub (1191*T), Nat.mul_one, Nat.mul_assoc 1191]
    have e := Nat.mul_le_mul_left 1000 (Nat.div_mul_le_self H (a-1))
    rw [Nat.mul_right_comm 1190, Nat.mul_assoc 1190] at h
    have m := Nat.mul_le_mul_left T ha
    rw [Nat.mul_comm T 7498] at m
    omega
  have h2 : 1000000*(H/(a*a)+1) ≤ 159*T := by
    have e : 1000*(H/(a*a))*a ≤ 1190*T := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
      rw [Nat.mul_assoc _ a a, Nat.mul_assoc 1000, Nat.mul_right_comm 1190]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self H (a*a))) h
    have m := Nat.mul_le_mul_left (1000*(H/(a*a))) ha
    rw [Nat.mul_comm _ 7498] at m
    omega
  exact ⟨h1,h2⟩

private theorem rounding {H a k T : Nat} (ha : 7498 ≤ a) (ht : 1000000000 ≤ T)
    (h : 1000*H ≤ 1190*a*T) (hk : 80*k ≤ T) :
    1636*(H/(a-1)+k) + 570000*(H/(a*a)+1) ≤ 2060*T := by
  obtain ⟨h1,h2⟩ := division_bounds ha ht h
  omega

/-- If S satisfies the elementary wheel estimate, then
S ≤ 0.206 H^(3/4), stated without real exponents. -/
theorem convert {S H a k : Nat} (hH : 4000000000000000 ≤ H)
    (ha : 7498 ≤ a) (lower : H ≤ 2*a^4) (upper : (80*k)^4 ≤ H^3)
    (raw : 10000*S ≤ 1636*(H/(a-1)+k) + 570000*(H/(a*a)+1)) :
    (1000*S)^4 ≤ 206^4 * H^3 := by
  obtain ⟨T, h1, h2⟩ := fourth_floor (H^3)
  have hk := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.lt_of_le_of_lt upper h2)
  obtain ⟨ht,hl⟩ := scale_cutoff hH lower h2
  have m := Nat.le_trans raw (rounding ha ht hl (by omega))
  have g := Nat.pow_le_pow_left (show 1000*S ≤ 206*T by omega) 4
  rw [Nat.mul_pow 206] at g
  exact Nat.le_trans g (Nat.mul_le_mul_left _ h1)

#print axioms fourth_floor
#print axioms upper_cutoff
#print axioms scale_cutoff
#print axioms division_bounds
#print axioms convert
end SieveScale
