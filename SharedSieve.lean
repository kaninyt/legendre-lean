import CountTransfer
import PrimeColumns

/-!
Lower and upper sieve terms share one multiplier. Use it only after
subtraction. The hypotheses below expose the analytic inputs, including
the per-prime estimates in PrimeColumns.Envelope. The coefficients are
certified here by integer inequalities, with no real logarithm axioms.
-/
namespace SharedSieve
open Richert PrimeColumns Replication

/-- A collection of sifted products, with the integer power certificates
of Richert.rounded_loss. Different rows must have different values. -/
structure Sample (n D : Nat) where
  bs : List (List Group)
  nd : (bs.map value).Nodup
  within : ∀ gs ∈ bs, n*n < value gs ∧ value gs ≤ n*n+(2*n-1)
  ok : ∀ gs ∈ bs, Incidence.Eligible (n*n+(2*n-1)) gs
  cert : ∀ gs ∈ bs, ∀ g ∈ gs,
    (n*n+(2*n-1))^D ≤ g.p^(3*D)*(n*n+(2*n-1))^g.f.loss

/-- At least the stated scaled number of different products in Campbell's
shorter interval. The list of primes for each product includes multiplicity. -/
def Result (n D t k : Nat) : Prop :=
  ∃ vs : List Nat, vs.Nodup ∧ k*t < 1000*(D*vs.length) ∧
    ∀ v ∈ vs, n*n < v ∧ v < (n+1)*(n+1) ∧ v ≤ n*n+(2*n-1) ∧
      ∃ ps : List Nat, 1 ≤ ps.length ∧ ps.length ≤ 3 ∧
        CountTransfer.product ps = v ∧ ∀ p ∈ ps, Prime p

/-- A common transfer for both scales. H is the integer bound in units of
t/10000 for the scaled number of square hits. -/
theorem finish {n D t k H : Nat} (hn : 10^31 ≤ n^2) (s : Sample n D)
    (env : Envelope s.bs)
    (scale : (2110*D)^4 * (2*n-1)^3 ≤ (H*t)^4)
    (net : 3*budget env + 2*(H*t) + 30*(k*t) < 30000*(D*s.bs.length)) :
    Result n D t k := by
  have h := Incidence.square_bound hn s.bs s.nd s.within s.ok
  have e := Nat.mul_le_mul_left ((10*D)^4) h
  rw [← Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc ((10*D)^4), ← Nat.mul_pow,
    Nat.mul_right_comm 10 D 1000, Nat.mul_right_comm 10 D 211, Nat.mul_assoc (10*1000) D] at e
  have sq := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.le_trans e scale)
  change 10000*(D*repeats (s.bs.map pack)) ≤ H*t at sq
  rw [Nat.pow_two] at hn
  have hp : 0 < n := by
    by_cases h : n = 0
    · rw [h] at hn
      exact absurd hn (by decide)
    · omega
  have inside : ∀ gs ∈ s.bs, n*n < value gs ∧ value gs < (n+1)*(n+1) ∧
      value gs ≤ n*n+(2*n-1) := by
    intro gs a
    obtain ⟨lo,hi⟩ := s.within gs a
    refine ⟨lo,?_,hi⟩
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have valid : ∀ r ∈ s.bs.map pack, Valid D r := by
    intro r hr
    obtain ⟨gs,m,rfl⟩ := List.mem_map.mp hr
    obtain ⟨lo,hi,size⟩ := inside gs m
    exact valid_of_powers gs (by omega) lo hi size (s.cert gs m)
  have count := accounting D _ valid
  rw [List.length_map, Nat.mul_assoc 3, Nat.mul_assoc 3, Nat.mul_assoc 2] at count
  have cost := charge env
  apply CountTransfer.extract s.bs hp s.nd inside (fun gs m g a => ((s.ok gs m).2 g a).1)
  omega

/-- v is the common sieve multiplier multiplied by D*T and rounded down.
The two bounds involve the same v. -/
theorem from_31 {n D t v : Nat} (hn : 10^31 ≤ n^2) (ht : 0 < t)
    (s : Sample n D) (env : Envelope s.bs)
    (multiplier : 9937*t ≤ 10000*v)
    (lower : 80543*v ≤ 10000*(D*s.bs.length) + 2003*t)
    (upper : budget env ≤ 56937*v + 5396*t)
    (scale : (2110*D)^4 * (2*n-1)^3 ≤ (34*t)^4) :
    Result n D t 1603 := by
  apply finish hn s env scale
  omega

/-- A second set of inputs with the stronger product estimate at z ≥ 10^5. -/
theorem from_40 {n D t v : Nat} (hn : 10^40 ≤ n^2) (ht : 0 < t)
    (s : Sample n D) (env : Envelope s.bs)
    (multiplier : 9962*t ≤ 10000*v)
    (lower : 83245*v ≤ 10000*(D*s.bs.length) + 1209*t)
    (upper : budget env ≤ 54307*v + 2932*t)
    (scale : (2110*D)^4 * (2*n-1)^3 ≤ (4*t)^4) :
    Result n D t 2468 := by
  apply finish (by omega) s env scale
  omega

#print axioms finish
#print axioms from_31
#print axioms from_40
end SharedSieve
