import SieveTail

/-!
Square-divisor control for the larger prime cutoff y = X^(1/3).
The lower endpoint remains z = X^(1/8). The short-interval geometry
and the weighted wheel estimate are unchanged.
-/
namespace CubicTail
open SieveTail (mass left ceilRoot root_spec weighted)

/-- For k³ ≤ X the divisor 25 suffices, using H ≥ 4·10^15. -/
theorem upper_cutoff {X H k : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 2*X ≤ H^2) (hk : k^3 ≤ X) :
    (25*k)^4 ≤ H^3 := by
  have hc : (25^4)^3 ≤ 2^4 * 4000000000000000 := by decide
  have h1 := Nat.le_trans hc (Nat.mul_le_mul_left (2^4) hH)
  have h2 : (k^4)^3 ≤ X^4 := by
    rw [← Nat.pow_mul, Nat.mul_comm 4 3, Nat.pow_mul]
    exact Nat.pow_le_pow_left hk 4
  have h3 := Nat.pow_le_pow_left hX 4
  rw [Nat.mul_pow, ← Nat.pow_mul] at h3
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [Nat.mul_pow, Nat.mul_pow (25^4), ← Nat.pow_mul H]
  refine Nat.le_trans (Nat.mul_le_mul h1 h2) ?_
  rw [Nat.mul_right_comm (2^4)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h3) (by rw [← Nat.pow_succ]; exact Nat.le_refl _)

/-- Integer-only form of the sharpened square-factor condition. A = (N, N+H],
X = N+H, and [a,a+k) covers the prime range of interest. -/
theorem uniform {N H a k : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 10^31 ≤ N+H) (lower : H^2 ≤ 4*(N+H)) (upper : 2*(N+H) ≤ H^2)
    (ha : N+H ≤ a^8) (hk : k^3 ≤ N+H) :
    (1000 * mass N H a k)^4 ≤ 211^4 * H^3 := by
  have ha' : 7498 ≤ a := by
    by_cases g : 7498 ≤ a
    · exact g
    have e := Nat.pow_le_pow_left (show a ≤ 7497 by omega) 8
    have f : 7497^8 < 10^31 := by decide
    omega
  have lo : H ≤ 2*a^4 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.le_trans lower (Nat.mul_le_mul_left _ ha)
  have hi := upper_cutoff hH upper hk
  have raw := weighted N H a k 10000 1636 570000 (by omega) (Wheel.density_fine a)
  obtain ⟨T, h1, h2⟩ := SieveScale.fourth_floor (H^3)
  have n := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.lt_of_le_of_lt hi h2)
  obtain ⟨ht,hl⟩ := SieveScale.scale_cutoff hH lo h2
  obtain ⟨a1,a2⟩ := SieveScale.division_bounds ha' ht hl
  have g := Nat.pow_le_pow_left (show 1000 * mass N H a k ≤ 211*T by omega) 4
  rw [Nat.mul_pow 211] at g
  exact Nat.le_trans g (Nat.mul_le_mul_left _ h1)

noncomputable def right (X : Nat) := ceilRoot X 3

/-- The integer endpoints capture the exact inclusions z ≤ p < y. -/
theorem cutoffs (X p : Nat) :
    left X ≤ p ∧ p < right X ↔ X ≤ p^8 ∧ p^3 < X := by
  have h := root_spec X 8 (by decide)
  have g := root_spec X 3 (by decide)
  unfold left right
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨Nat.le_trans h.1 (Nat.pow_le_pow_left ha _), g.2 p hb⟩
  · rintro ⟨ha,hb⟩
    constructor
    · by_cases e : p < ceilRoot X 8
      · exact False.elim (Nat.not_le_of_lt (h.2 p e) ha)
      · omega
    · by_cases e : p < ceilRoot X 3
      · exact e
      · exact False.elim (Nat.not_le_of_lt hb (Nat.le_trans g.1
          (Nat.pow_le_pow_left (by omega) _)))

noncomputable def errorSum (N H : Nat) :=
  mass N H (left (N+H)) (right (N+H) - left (N+H))

theorem interval_estimate {N H : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 10^31 ≤ N+H) (lower : H^2 ≤ 4*(N+H)) (upper : 2*(N+H) ≤ H^2) :
    (1000 * errorSum N H)^4 ≤ 211^4 * H^3 := by
  let X := N+H
  have pos : 0 < X := by unfold X; omega
  have ha : X ≤ (left X)^8 := (root_spec X 8 (by decide)).1
  have ga : 0 < left X := by
    by_cases z : left X = 0
    · rw [z] at ha
      exact False.elim (Nat.not_lt_of_ge ha pos)
    · omega
  have hb := root_spec X 3 (by decide)
  have gb : 0 < right X := by
    by_cases z : right X = 0
    · have v : X ≤ (right X)^3 := hb.1
      rw [z] at v
      exact False.elim (Nat.not_lt_of_ge v pos)
    · omega
  have hk := hb.2 (right X - left X) (show right X - left X < right X by omega)
  exact uniform hH hX lower upper ha (Nat.le_of_lt hk)

/-- Widths satisfying the elementary rounding constraints for
integers in (R,R+2√R), with N = floor R. The square endpoints are below. -/
theorem rounded_estimate {N H : Nat} (hN : 10^31 ≤ N)
    (lo : 4*N ≤ (H+1)^2) (hi : H^2 ≤ 4*N+2*H+3) :
    (1000 * errorSum N H)^4 ≤ 211^4 * H^3 := by
  have hH : 4000000000000000 ≤ H := by
    have e : 4000000000000000^2 < 4*10^31 := by decide
    have f := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (Nat.lt_of_lt_of_le e (Nat.le_trans (Nat.mul_le_mul_left 4 hN) lo))
    omega
  have grow := Nat.mul_le_mul_right H (show 7 ≤ H by omega)
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at lo
  rw [← Nat.pow_two] at grow
  rw [← Nat.pow_two] at lo
  exact interval_estimate hH (by omega) (by omega) (by omega)

/-- A(n²) consists of n²+1 through n²+2n−1 (the interval in Campbell, equation (2.1)).
The single rightmost integer of the full Legendre interval is excluded. -/
theorem square_estimate {n : Nat} (hn : 10^31 ≤ n^2) :
    (1000 * errorSum (n*n) (2*n-1))^4 ≤ 211^4 * (2*n-1)^3 := by
  rw [Nat.pow_two] at hn
  have pos : n ≠ 0 := by intro e; rw [e] at hn; exact absurd hn (by decide)
  have eq : (2*n-1+1)^2 = 4*(n*n) := by
    rw [show 2*n-1+1 = 2*n by omega, Nat.mul_pow, Nat.pow_two n]
  apply rounded_estimate hn (Nat.le_of_eq eq.symm)
  have : (2*n-1)^2 ≤ (2*n-1+1)^2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- The same coefficient works if the final integer is included, and the
two sieve cutoffs are recomputed with that endpoint as X. -/
theorem full_square_estimate {n : Nat} (hn : 10^31 ≤ n^2) :
    (1000 * errorSum (n*n) (2*n))^4 ≤ 211^4 * (2*n)^3 := by
  rw [Nat.pow_two] at hn
  have eq : (2*n)^2 = 4*(n*n) := by rw [Nat.mul_pow, Nat.pow_two n]
  apply rounded_estimate hn
  · rw [← eq]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  · omega

#print axioms upper_cutoff
#print axioms uniform
#print axioms cutoffs
#print axioms interval_estimate
#print axioms rounded_estimate
#print axioms square_estimate
#print axioms full_square_estimate
end CubicTail
