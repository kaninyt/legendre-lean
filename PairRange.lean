import PrimeLayers

/-!
A finite conditional lower bound for distinct products of two primes.
The prime counts and finite gap cover are explicit hypotheses. No table
or theorem about the Chebyshev function is asserted as a Lean axiom.
-/
namespace PairRange
open GapCover Replication ManyPairs PrimeLayers

/-- Strict lower estimates for exp L at the three logarithmic scales. -/
def limit : Nat → Nat
  | 26 => 180000000000
  | 28 => 900000000000
  | 33 => 170000000000000
  | _ => 0

/-- In the application ps lists the primes in (a,b] for
a = (n²+2n)/B, b = 2n/G. The j-th layer counts those at most b/j.
The last inequality is L * count + a ≥ 0.9997 * b/j.
See PAIRS.md for the external Chebyshev function bounds. -/
def Supply (B G n : Nat) : Prop :=
  ∃ ps : List Nat, ps.Nodup ∧
    (∀ p ∈ ps, Prime p ∧ n*n+2*n < p*B) ∧
    ∀ j L : Nat, 1 ≤ j → 80000000*j*G ≤ 2*n → 2*n ≤ limit L*G →
      (2*n*B)*999700 ≤ (1000000*G)*(L*B*eligibleCount n G j ps + (n*n+2*n))*j

theorem count {B G n J L k : Nat} (cover : Covers B G) (hg : 3 ≤ G)
    (hb : 0 < B) (supply : Supply B G n) (hl : 0 < L)
    (small : 80000000*J*G ≤ 2*n) (big : 2*n ≤ limit L*G)
    (enough : (1000000*G)*(L*B*k + J*(n*n+2*n)) ≤ (2*n*B)*harm J) :
    Distinct n k := by
  obtain ⟨ps, nd, ok, per⟩ := supply
  apply PrimeSupply.transfer cover hg ps nd ok
  have h := layers (B := B) (n := n) (J := J) (L := L) hg ps
    (fun p hp => (ok p hp).1) (by
      intro j hj up
      have fit := Nat.le_trans
        (Nat.mul_le_mul_right G (Nat.mul_le_mul_left 80000000 up)) small
      apply Nat.le_of_mul_le_mul_right _ hj
      rw [Nat.mul_assoc (2*n*B)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self 999700 j))
        (per j L hj fit big))
  have m := Nat.le_of_mul_le_mul_left (Nat.le_trans enough h)
    (Nat.mul_pos (by decide) (by omega))
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right m) (Nat.mul_pos hl hb)

private theorem chord {l n u : Nat} (hl : l ≤ n) (hu : n ≤ u) :
    n*n + u*l ≤ n*l + u*n := by
  have e := Nat.mul_le_mul_right (n-l) hu
  rw [Nat.mul_sub, Nat.mul_sub] at e
  have := Nat.mul_le_mul_left n hl
  have := Nat.mul_le_mul_left u hl
  omega

set_option maxRecDepth 8192 in
private theorem h900 : harm 900 = 7377514 := by decide +kernel

private theorem h80 : harm 80 = 4963953 := by decide +kernel

private theorem h1 : harm 1 = 999700 := by decide


theorem campbell_range (cover : Covers 68000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 78000000000000000)
    (supply : Supply 68000000000000000000 1724 n) :
    Distinct n 20000000000 := by
  by_cases a : n ≤ 150000000000000
  · have := chord hl a
    apply count (L := 26) (J := 900) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h900]
    omega
  by_cases b : n ≤ 700000000000000
  · have := chord (show 150000000000000 ≤ n by omega) b
    apply count (L := 28) (J := 80) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h80]
    omega
  have := chord (show 700000000000000 ≤ n by omega) hu
  apply count (L := 33) (J := 1) cover (by decide) (by decide) supply
    (by decide) (by omega) (by rw [limit]; omega)
  rw [h1]
  omega

theorem extended_range (cover : Covers 100000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 115000000000000000)
    (supply : Supply 100000000000000000000 1724 n) :
    Distinct n 20000000000 := by
  by_cases a : n ≤ 150000000000000
  · have := chord hl a
    apply count (L := 26) (J := 900) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h900]
    omega
  by_cases b : n ≤ 700000000000000
  · have := chord (show 150000000000000 ≤ n by omega) b
    apply count (L := 28) (J := 80) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h80]
    omega
  have := chord (show 700000000000000 ≤ n by omega) hu
  apply count (L := 33) (J := 1) cover (by decide) (by decide) supply
    (by decide) (by omega) (by rw [limit]; omega)
  rw [h1]
  omega

theorem record_range (cover : Covers 144500000000000000000 1854)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 155000000000000000)
    (supply : Supply 144500000000000000000 1854 n) :
    Distinct n 20000000000 := by
  by_cases a : n ≤ 150000000000000
  · have := chord hl a
    apply count (L := 26) (J := 900) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h900]
    omega
  by_cases b : n ≤ 700000000000000
  · have := chord (show 150000000000000 ≤ n by omega) b
    apply count (L := 28) (J := 80) cover (by decide) (by decide) supply
      (by decide) (by omega) (by rw [limit]; omega)
    rw [h80]
    omega
  have := chord (show 700000000000000 ≤ n by omega) hu
  apply count (L := 33) (J := 1) cover (by decide) (by decide) supply
    (by decide) (by omega) (by rw [limit]; omega)
  rw [h1]
  omega

#print axioms count
#print axioms campbell_range
#print axioms extended_range
#print axioms record_range
end PairRange
