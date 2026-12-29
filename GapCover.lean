import Replication

/-!
Finite gap transfer for open intervals between squares.

The starting point is P. J. Campbell (arXiv:2603.10356), Lemma 2.1.
Instead of fixing one small prime for each numerical range, spend a whole
family of disjoint short intervals on the small primes. A second application
of the same covering hypothesis gives a large prime for each of them.

Every assertion about the numerical gap records below is conditional.
No external prime-gap table is imported or asserted as an axiom.
-/

namespace GapCover
open Replication

/-- Every integer start below B is followed by a prime within G positions.
The start is excluded and the right endpoint is included. -/
def Covers (B G : Nat) : Prop :=
  ∀ u : Nat, u < B → ∃ p : Nat, Prime p ∧ u < p ∧ p ≤ u+G

/-- At least k distinct products of two primes in the open square interval.
Each small prime is below n and each large prime is above n. -/
def Many (n k : Nat) : Prop :=
  ∃ p q : Fin k → Nat,
    (∀ i, Prime (p i) ∧ Prime (q i) ∧ p i < n ∧ n < q i ∧
      n*n < p i * q i ∧ p i * q i < (n+1)*(n+1)) ∧
    (∀ i j : Fin k, i.val < j.val → p i < p j) ∧
    Function.Injective (fun i => p i * q i)

private theorem no_collision {a b c d : Nat}
    (ha : Prime a) (hb : Prime b) (hd : Prime d) (hab : a < b)
    (had : a < d) (he : a*c = b*d) : False := by
  have hg : Nat.gcd a b = 1 := by
    rcases ha.2 _ (Nat.gcd_dvd_left a b) with u|u
    · exact u
    · have dv := Nat.gcd_dvd_right a b
      rw [u] at dv
      have := hb.2 a dv
      have := ha.1
      omega
  have left : a ∣ b*d := by rw [← he]; exact Nat.dvd_mul_right a c
  have both := Nat.dvd_gcd (Nat.dvd_mul_right a d) left
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at both
  have := hd.2 a both
  have := ha.1
  omega

private theorem third {p n G : Nat} (hn : 0 < n) (hg : 3 ≤ G) (h : p*G ≤ 2*n) :
    p < n := by
  have hem := Nat.mul_le_mul_left p hg
  omega

private theorem block_bound {B G n k : Nat} (hB : 0 < B)
    (budget : G*(n*n) + k*G*G*B ≤ 2*n*B) :
    (n*n/B + k*G)*G ≤ 2*n := by
  apply Nat.le_of_mul_le_mul_right _ hB
  rw [Nat.add_mul, Nat.add_mul]
  have low := Nat.mul_le_mul_left G (Nat.div_mul_le_self (n*n) B)
  rw [show n*n/B*G*B = G*(n*n/B*B) by ac_rfl]
  exact Nat.le_trans (Nat.add_le_add_right low _) budget

private theorem witness {B G n k : Nat} (cover : Covers B G) (hn : 0 < n)
    (hnB : n ≤ B) (hg : 3 ≤ G) (cap : (n*n/B + k*G)*G ≤ 2*n)
    (i : Fin k) :
    ∃ pair : Nat × Nat, Prime pair.1 ∧ Prime pair.2 ∧
      n*n/B + i.val*G < pair.1 ∧ pair.1 ≤ n*n/B + (i.val+1)*G ∧
      pair.1 < n ∧ n < pair.2 ∧ n*n < pair.1 * pair.2 ∧
      pair.1 * pair.2 < (n+1)*(n+1) := by
  have total := third hn hg cap
  have fit := Nat.mul_le_mul_right G (show i.val+1 ≤ k from i.isLt)
  rw [Nat.succ_mul] at fit
  obtain ⟨p,hp,pl,pu⟩ := cover (n*n/B+i.val*G) (by omega)
  have pp := hp.1
  have pn : p < n := by omega
  have pd : n*n/B < p := by omega
  have bp := (Nat.div_lt_iff_lt_mul (show 0 < B by omega)).mp pd
  rw [Nat.mul_comm p B] at bp
  obtain ⟨q,hq,ql,qu⟩ := cover (n*n/p) ((Nat.div_lt_iff_lt_mul (by omega)).mpr bp)
  have prod := (Nat.div_lt_iff_lt_mul (show 0 < p by omega)).mp ql
  rw [Nat.mul_comm q p] at prod
  have qn : n < q := by
    have hm := Nat.mul_le_mul_right n (show p ≤ n by omega)
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hm prod)
  have cost : p*G ≤ 2*n :=
    Nat.le_trans (Nat.mul_le_mul_right G (by omega)) cap
  have hi := Nat.mul_le_mul_left p qu
  rw [Nat.mul_add] at hi
  have div := Nat.mul_div_le (n*n) p
  have eq : (n+1)*(n+1) = n*n+2*n+1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  refine ⟨(p,q), hp, hq, pl, ?_, pn, qn, prod, ?_⟩
  · rw [Nat.succ_mul]
    change p ≤ _
    omega
  · change p*q < _
    omega

/-- A denominator-free sufficient condition for k distinct semiprimes. -/
theorem transfer {B G n k : Nat} (cover : Covers B G) (hn : 0 < n)
    (hnB : n ≤ B) (hg : 3 ≤ G) (budget : G*(n*n) + k*G*G*B ≤ 2*n*B) :
    Many n k := by
  have cap := block_bound (show 0 < B by omega) budget
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (witness cover hn hnB hg cap)
  let p := fun i => (f i).1
  let q := fun i => (f i).2
  have strict (i j : Fin k) (h : i.val < j.val) : p i < p j := by
    have hi := (hf i).2.2.2.1
    have hj := (hf j).2.2.1
    have hm := Nat.mul_le_mul_right G (show i.val+1 ≤ j.val from h)
    unfold p
    omega
  have neq (i j : Fin k) (h : i.val < j.val) : p i * q i ≠ p j * q j := by
    obtain ⟨hp,_,_,_,hi,_⟩ := hf i
    obtain ⟨hb,hd,_,_,_,hj,_⟩ := hf j
    exact no_collision hp hb hd (strict i j h) (Nat.lt_trans hi hj)
  refine ⟨p,q,?_,strict,?_⟩
  · intro i
    obtain ⟨hp,hq,_,_,rest⟩ := hf i
    exact ⟨hp,hq,rest⟩
  · intro i j e
    by_cases h : i.val < j.val
    · exact False.elim (neq i j h e)
    by_cases r : j.val < i.val
    · exact False.elim (neq j i r e.symm)
    exact Fin.ext (by omega)

private theorem chord {l n u : Nat} (hl : l ≤ n) (hu : n ≤ u) :
    n*n + u*l ≤ (n*l + u*n) := by
  have e := Nat.mul_le_mul_right (n-l) hu
  rw [Nat.mul_sub, Nat.mul_sub] at e
  have e1 := Nat.mul_le_mul_left n hl
  have e2 := Nat.mul_le_mul_left u hl
  omega

/-- Campbell's numerical input. The gap data are hypotheses. -/
theorem campbell_range (cover : Covers 68000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 78800000000000000) :
    Many n 47000000 := by
  apply transfer cover (by omega) (by omega) (by decide)
  have e := chord hl hu
  omega

/-- A larger input range, also conditional on the stated gap data. -/
theorem extended_range (cover : Covers 100000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 115930000000000000) :
    Many n 47000000 := by
  apply transfer cover (by omega) (by omega) (by decide)
  have e := chord hl hu
  omega

#print axioms transfer
#print axioms campbell_range
#print axioms extended_range

end GapCover
