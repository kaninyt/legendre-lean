import Wheel
import SieveScale

/-!
An elementary square-divisor estimate for translated intervals.
The prime sum uses the ordinary divisibility definition of primality.
No statement about prime gaps is assumed here.
-/
namespace SieveTail

/-- The number of multiples of d among N+1,...,N+H. -/
def multiples (N H d : Nat) : Nat := (N+H)/d - N/d

def tally (N d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally N d k + if d ∣ N+k+1 then 1 else 0

theorem multiples_eq (N H d : Nat) (hd : 0 < d) :
    multiples N H d = tally N d H := by
  have eq (x : Nat) :
      (x+1)/d = x/d + (if d ∣ x+1 then 1 else 0) := by
    have a := Nat.div_add_mod x d
    have b := Nat.div_add_mod (x+1) d
    have c := Nat.mod_lt x hd
    have e := Nat.mod_lt (x+1) hd
    have lower : x/d ≤ (x+1)/d := Nat.div_le_div_right (by omega)
    by_cases v : d ∣ x+1
    · rw [if_pos v]
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [Nat.mul_succ]
      rw [Nat.mod_eq_zero_of_dvd v] at b
      have lt : x/d < (x+1)/d := by
        by_cases q : x/d < (x+1)/d
        · exact q
        have := Nat.mul_le_mul_left d (show (x+1)/d ≤ x/d by omega)
        omega
      have := Nat.mul_le_mul_left d (show x/d+1 ≤ (x+1)/d by omega)
      rw [Nat.mul_succ] at this
      omega
    · rw [if_neg v, Nat.add_zero]
      have nz : (x+1)%d ≠ 0 := fun hh => v (Nat.dvd_of_mod_eq_zero hh)
      by_cases q : (x+1)/d ≤ x/d
      · omega
      have := Nat.mul_le_mul_left d (show x/d+1 ≤ (x+1)/d by omega)
      rw [Nat.mul_succ] at this
      omega
  induction H with
  | zero => simp [multiples, tally]
  | succ H ih =>
    have h : N/d ≤ (N+H)/d := Nat.div_le_div_right (by omega)
    rw [tally, ← ih]
    unfold multiples
    rw [← Nat.add_assoc, eq]
    omega

private theorem count_le (N H d : Nat) (hd : 0 < d) :
    multiples N H d ≤ H/d+1 := by
  rw [multiples, Nat.add_div hd]
  have g := Nat.zero_le (H/d)
  split <;> omega

/-- Sum of prime-square incidences in an interval of length H,
for primes a ≤ p < a+k. A number hit by two primes contributes twice. -/
noncomputable def term (N H p : Nat) : Nat := by
  classical
  exact if Replication.Prime p then multiples N H (p*p) else 0

noncomputable def mass (N H a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass N H a k + term N H (a+k)

def weight (H a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => weight H a k + H/((a+k)*(a+k))

private theorem telescope (H p : Nat) (hp : 2 ≤ p) :
    H/(p*p) + H/p ≤ H/(p-1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : H/(p*p)*(p-1)*p ≤ H := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right p (Nat.sub_le p 1))) (Nat.div_mul_le_self _ _)
  have h2 : H/p*(p-1)*p ≤ H*(p-1) := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self H p)
  rw [Nat.mul_sub H p, Nat.mul_one H] at h2
  have := Nat.mul_le_mul_left H (show 1 ≤ p by omega)
  rw [Nat.mul_one] at this
  omega

theorem weight_le (H a k : Nat) (ha : 2 ≤ a) :
    weight H a k ≤ H/(a-1) := by
  have aux : weight H a k + H/(a+k-1) ≤ H/(a-1) := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [weight, show a+(k+1)-1 = a+k by omega]
      have := telescope H (a+k) (by omega)
      omega
  exact Nat.le_trans (Nat.le_add_right _ _) aux

private theorem term_le (N H p : Nat) (hp : 23 < p) :
    term N H p ≤ (if Wheel.good p then 1 else 0) * (H/(p*p)+1) := by
  unfold term
  split
  · rename_i e
    rw [if_pos (Wheel.prime_good e (by omega)), Nat.one_mul]
    exact count_le N H _ (Nat.mul_pos (by omega) (by omega))
  · exact Nat.zero_le _

/-- A finite summation-by-parts estimate with a uniform translated
sieve bound D * count ≤ A * length + E. -/
theorem weighted (N H a k D A E : Nat) (ha : 23 < a)
    (density : ∀ j : Nat, D * Wheel.cnt a j ≤ A * j + E) :
    D*mass N H a k ≤ A*(H/(a-1)+k) + E*(H/(a*a)+1) := by
  let v := fun j => H/((a+j)*(a+j))+1
  let slack := fun j => A*j+E-D*Wheel.cnt a j
  have eq (j : Nat) : slack j + D*Wheel.cnt a j = A*j+E :=
    Nat.sub_add_cancel (density j)
  have aux : D*mass N H a k + slack k*v k ≤
      A*(weight H a k+k)+E*v 0 := by
    induction k with
    | zero =>
      simp [mass, weight, slack, Wheel.cnt_zero]
    | succ k ih =>
      have hm : v (k+1) ≤ v k := by
        have le : a+k ≤ a+(k+1) := by omega
        exact Nat.add_le_add_right (Nat.div_le_div_left (Nat.mul_le_mul le le)
          (Nat.mul_pos (by omega) (by omega))) 1
      let c : Nat := if Wheel.good (a+k) then 1 else 0
      have hs : slack (k+1) + D*c = slack k + A := by
        have prev := eq k
        have nxt := eq (k+1)
        rw [Wheel.cnt_step, Nat.mul_add, Nat.mul_succ] at nxt
        unfold c
        omega
      have ht : D*term N H (a+k) ≤ D*c*v k := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left D (term_le N H _ (by omega))
      have hd := Nat.mul_le_mul_left (slack (k+1)) hm
      have balance := congrArg (fun z => z * v k) hs
      simp only [Nat.add_mul] at balance
      rw [mass, Nat.mul_add D, weight, show weight H a k + H/((a+k)*(a+k)) + (k+1)
        = weight H a k + k + v k by unfold v; omega, Nat.mul_add A]
      omega
  have h := Nat.mul_le_mul_left A (Nat.add_le_add_right (weight_le H a k (by omega)) k)
  simp only [v, Nat.add_zero] at aux
  omega

set_option exponentiation.threshold 1500

/-- Integer-only form of the sharpened square-factor condition. A = (N, N+H],
X = N+H, and [a,a+k) covers the prime range of interest. -/
theorem uniform {N H a k : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 10^31 ≤ N+H) (lower : H^2 ≤ 4*(N+H)) (upper : 2*(N+H) ≤ H^2)
    (ha : N+H ≤ a^8) (hk : k^317 ≤ (N+H)^100) :
    (1000 * mass N H a k)^4 ≤ 206^4 * H^3 := by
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
  have hi := SieveScale.upper_cutoff hH upper hk
  exact SieveScale.convert hH ha' lo hi
    (weighted N H a k 10000 1636 570000 (by omega) (Wheel.density_fine a))

private theorem ceiling_exists (x d : Nat) (hd : 0 < d) :
    ∃ a : Nat, x ≤ a^d ∧ ∀ i < a, i^d < x := by
  induction x with
  | zero => exact ⟨0, Nat.zero_le _, fun i h => by omega⟩
  | succ x ih =>
    obtain ⟨a,ha,hl⟩ := ih
    by_cases e : x < a^d
    · exact ⟨a,e,fun i hi => Nat.lt_succ_of_lt (hl i hi)⟩
    · have step := Nat.pow_lt_pow_left (show a < a+1 by omega) (Nat.ne_of_gt hd)
      refine ⟨a+1, by omega, ?_⟩
      intro i hi
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.pow_le_pow_left (by omega : i ≤ a) d)
        (by omega))

/-- The least a with x ≤ a^d, only used for d positive. -/
noncomputable def ceilRoot (x d : Nat) : Nat :=
  if h : 0 < d then Classical.choose (ceiling_exists x d h) else 0

theorem root_spec (x d : Nat) (hd : 0 < d) :
    x ≤ (ceilRoot x d)^d ∧ ∀ i < ceilRoot x d, i^d < x := by
  rw [ceilRoot, dif_pos hd]
  exact Classical.choose_spec (ceiling_exists x d hd)

noncomputable def left (X : Nat) := ceilRoot X 8
noncomputable def right (X : Nat) := ceilRoot (X^100) 317

/-- The integer endpoints capture the exact inclusions z ≤ p < y. -/
theorem cutoffs (X p : Nat) :
    left X ≤ p ∧ p < right X ↔ X ≤ p^8 ∧ p^317 < X^100 := by
  have h := root_spec X 8 (by decide)
  have g := root_spec (X^100) 317 (by decide)
  unfold left right
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨Nat.le_trans h.1 (Nat.pow_le_pow_left ha _), g.2 p hb⟩
  · rintro ⟨ha,hb⟩
    constructor
    · by_cases e : p < ceilRoot X 8
      · exact False.elim (Nat.not_le_of_lt (h.2 p e) ha)
      · omega
    · by_cases e : p < ceilRoot (X^100) 317
      · exact e
      · exact False.elim (Nat.not_le_of_lt hb (Nat.le_trans g.1
          (Nat.pow_le_pow_left (by omega) _)))

noncomputable def errorSum (N H : Nat) :=
  mass N H (left (N+H)) (right (N+H) - left (N+H))

theorem interval_estimate {N H : Nat} (hH : 4000000000000000 ≤ H)
    (hX : 10^31 ≤ N+H) (lower : H^2 ≤ 4*(N+H)) (upper : 2*(N+H) ≤ H^2) :
    (1000 * errorSum N H)^4 ≤ 206^4 * H^3 := by
  let X := N+H
  have pos : 0 < X := by unfold X; omega
  have ha : X ≤ (left X)^8 := (root_spec X 8 (by decide)).1
  have ga : 0 < left X := by
    by_cases z : left X = 0
    · rw [z] at ha
      exact False.elim (Nat.not_lt_of_ge ha pos)
    · omega
  have hb := root_spec (X^100) 317 (by decide)
  have gb : 0 < right X := by
    by_cases z : right X = 0
    · have v : X^100 ≤ (right X)^317 := hb.1
      rw [z] at v
      exact False.elim (Nat.not_lt_of_ge v (Nat.pow_pos pos))
    · omega
  have hk := hb.2 (right X - left X) (show right X - left X < right X by omega)
  exact uniform hH hX lower upper ha (Nat.le_of_lt hk)

/-- Widths satisfying the elementary rounding constraints for
integers in (R,R+2√R), with N = floor R. The square endpoints are below. -/
theorem rounded_estimate {N H : Nat} (hN : 10^31 ≤ N)
    (lo : 4*N ≤ (H+1)^2) (hi : H^2 ≤ 4*N+2*H+3) :
    (1000 * errorSum N H)^4 ≤ 206^4 * H^3 := by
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

/-- A(n²) consists of n²+1 through n²+2n−1 (Campbell, equation (2.1)).
The single rightmost integer of the full Legendre interval is excluded. -/
theorem square_estimate {n : Nat} (hn : 10^31 ≤ n^2) :
    (1000 * errorSum (n*n) (2*n-1))^4 ≤ 206^4 * (2*n-1)^3 := by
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
    (1000 * errorSum (n*n) (2*n))^4 ≤ 206^4 * (2*n)^3 := by
  rw [Nat.pow_two] at hn
  have eq : (2*n)^2 = 4*(n*n) := by rw [Nat.mul_pow, Nat.pow_two n]
  apply rounded_estimate hn
  · rw [← eq]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  · omega

#print axioms rounded_estimate
#print axioms full_square_estimate
#print axioms multiples_eq
#print axioms weight_le
#print axioms weighted
#print axioms uniform
#print axioms root_spec
#print axioms cutoffs
#print axioms interval_estimate
#print axioms square_estimate
end SieveTail
