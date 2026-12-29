import Squares

/-!
Separate lower bounds for the two widths 6t+2 and 6t+4. The residue
terms at successive marks telescope separately at each width; no estimate
for their sum is used. In particular one may choose q independently of
the quotient of n by m+1 when using uniform_bounds or square_uniform.
-/
namespace SplitSix
open Windows Squares

private theorem step {q x b : Nat} (hq : q%3 = 1)
    (hx : x%3 ≠ 0) (hy : (x+2*b)%3 ≠ 0) :
    2*b + 2 + 2*((x+2*b)%3) ≤ 2*q + 3*(2*b-2*q) + 2*(x%3) ∧
    4*b + 2*(x%3) ≤ 4*q + 2 + 3*(2*b-(2*q+2)) + 2*((x+2*b)%3) := by
  by_cases e : b = q
  · subst b; omega
  by_cases f : b = q+1
  · subst b; omega
  omega

private theorem tail {q : Nat} (hq : q%3 = 1) (x : Nat) (bs : List Nat)
    (hn : bs ≠ []) (safe : Avoid3 x bs) :
    2*bs.sum + 2*bs.length ≤ 2*(bs.length*q) +
      3*(bs.map fun b => 2*b-2*q).sum + 2*(x%3) ∧
    4*bs.sum + 2*(x%3) ≤ 4*(bs.length*q) + 2*bs.length +
      3*(bs.map fun b => 2*b-(2*q+2)).sum + 6 := by
  induction bs generalizing x with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hx,hs⟩ := (show _ ∧ _ from safe)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul bs.length]
    by_cases h : bs = []
    · subst bs
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_mul]
      omega
    · have hy : (x+2*b)%3 ≠ 0 := by
        cases bs with
        | nil => contradiction
        | cons u us => exact (show _ ∧ _ from hs).1
      have hd := ih (x+2*b) h hs
      have hh := step (b:=b) hq hx hy
      omega

/-- Both single-width inequalities hold for every q congruent to 1 mod 3. -/
theorem uniform_bounds {n m a q : Nat} {bs : List Nat}
    (ok : Valid n m a bs) (hq : q%3 = 1) (x : Nat) (safe : Avoid3 x bs) :
    2*n + 2*m ≤ 2*((m+1)*q) + 3*empty a bs (2*q) + 2 ∧
    4*n ≤ 4*((m+1)*q) + 2*m + 3*empty a bs (2*q+2) + 5 := by
  obtain ⟨hs,hl,_⟩ := ok
  have lead : 2*a+2 ≤ 2*q+3*(2*a+1-2*q) ∧
      4*a ≤ 4*q+3*(2*a+1-(2*q+2))+1 := by omega
  rw [Nat.succ_mul m q]
  unfold empty
  by_cases h : bs = []
  · subst bs
    simp only [List.length_nil, List.map_nil, List.sum_nil] at *
    subst m
    rw [Nat.zero_mul]
    omega
  · have ht := tail hq x bs h safe
    rw [hl] at ht
    have hx : x%3 ≠ 0 := by
      cases bs with
      | nil => contradiction
      | cons u us => exact (show _ ∧ _ from safe).1
    omega

/-- Neither bound needs the other width's count. -/
theorem separate {n m a q r : Nat} {bs : List Nat}
    (ok : Valid n m a bs) (div : n = (m+1)*q+r) (hq : q%3 = 1)
    (x : Nat) (safe : Avoid3 x bs) :
    2*(m+r) ≤ 3*empty a bs (2*q) + 2 ∧
    4*r ≤ 3*empty a bs (2*q+2) + 5 + 2*m := by
  have h := uniform_bounds ok hq x safe
  omega

/-- The prime indicator on a square interval, at arbitrary eligible widths. -/
theorem square_uniform {n q : Nat} (hn : 2 ≤ n) (hq : q%3 = 1) :
    let m := primeCount n
    2*n + 2*m ≤ 2*((m+1)*q) + 3*windows n (2*q) + 2 ∧
    4*n ≤ 4*((m+1)*q) + 2*m + 3*windows n (2*q+2) + 5 := by
  obtain ⟨xs,hl,hg,hm,hw⟩ := square_board n hn
  have v : Valid n (primeCount n) (encode xs).1 (encode xs).2 := by
    simpa only [hl, hm] using encoded xs
  simp only [hw (2*q) (by omega), hw (2*q+2) (by omega), count_eq]
  exact uniform_bounds v hq _ (allowed _ _ hg)

/-- Canonical quotient and remainder for the actual primes. -/
theorem square_separate (n : Nat) (hn : 2 ≤ n) :
    let m := primeCount n
    let q := n / (m+1)
    let r := n % (m+1)
    q%3 = 1 →
    2*(m+r) ≤ 3*windows n (2*q) + 2 ∧
    4*r ≤ 3*windows n (2*q+2) + 5 + 2*m := by
  intro m q r hq
  have div : n = (m+1)*q+r := (Nat.div_add_mod n (m+1)).symm
  have h := square_uniform hn hq
  dsimp only at h
  unfold m at div ⊢
  omega

#print axioms uniform_bounds
#print axioms separate
#print axioms square_uniform
#print axioms square_separate

end SplitSix
