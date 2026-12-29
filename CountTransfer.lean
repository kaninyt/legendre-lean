import Richert
import Incidence

/-!
A conditional transfer to distinct integers with at most three prime factors.
The main count, the total loss and the square incidence estimates are explicit
hypotheses. The external real-variable sieve estimates are not formalized.
-/
namespace CountTransfer
open Richert Replication

/-- Use t = ceil(D n / log X). The slack in the conclusion leaves
room for the analytic and integer rounding estimates. -/
theorem transfer {D t : Nat} (rows : List Row)
    (ok : ∀ r ∈ rows, Valid D r) (ht : 0 < t)
    (main : 7803*t ≤ 1000*(D*rows.length))
    (cost : 1000*sumLoss rows ≤ 6406*t)
    (squares : 2000*(D*repeats rows) ≤ 7*t) :
    1394*t < 1000*(D*small rows) := by
  have h := accounting D rows ok
  rw [Nat.mul_assoc 3, Nat.mul_assoc 3, Nat.mul_assoc 2] at h
  omega

/-- Expand a block p^m into m copies, so that the length counts multiplicity. -/
def factors : List Group → List Nat
  | [] => []
  | g :: gs => List.replicate g.f.mult g.p ++ factors gs

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

private theorem copies (p : Nat) (xs : List Nat) (m : Nat) :
    product (List.replicate m p ++ xs) = p^m * product xs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, product, ih, Nat.pow_succ, Nat.mul_comm (p^m) p,
      Nat.mul_assoc]

private theorem expansion (gs : List Group) (pr : ∀ g ∈ gs, Prime g.p) :
    (factors gs).length = omegaCount (pack gs) ∧
    product (factors gs) = value gs ∧ ∀ p ∈ factors gs, Prime p := by
  induction gs with
  | nil => simp [factors, product, pack, omegaCount, value]
  | cons g gs ih =>
    obtain ⟨len,eq,ps⟩ := ih (fun u hu => pr u (by simp [hu]))
    refine ⟨?_,?_,?_⟩
    · rw [factors, List.length_append, List.length_replicate, len]
      rfl
    · rw [factors, copies, eq]
      rfl
    · intro p hp
      rw [factors, List.mem_append] at hp
      rcases hp with ha | hb
      · have : p = g.p := (List.mem_replicate.mp ha).2
        rw [this]
        exact pr _ (by simp)
      · exact ps p hb

def few (gs : List Group) := decide (omegaCount (pack gs) ≤ 3)

private theorem few_count (bs : List (List Group)) :
    ((bs.filter few).map value).length = small (bs.map pack) := by
  induction bs with
  | nil => rfl
  | cons gs bs ih =>
    by_cases e : omegaCount (pack gs) ≤ 3
    · rw [List.filter_cons_of_pos (by exact decide_eq_true e), List.map_cons, List.length_cons, ih]
      change small (bs.map pack) + 1 = (if omegaCount (pack gs) ≤ 3 then 1 else 0) + small (bs.map pack)
      rw [if_pos e, Nat.add_comm]
    · rw [List.filter_cons_of_neg (by simp [few,e]), ih]
      change small (bs.map pack) = (if omegaCount (pack gs) ≤ 3 then 1 else 0) + small (bs.map pack)
      rw [if_neg e, Nat.zero_add]

/-- The output consists of actual distinct integers. Each product has a list of
one, two or three primes as witness, with repeated primes allowed. -/
theorem extract {n X D K : Nat} (bs : List (List Group))
    (hn : 0 < n)
    (nd : (bs.map value).Nodup)
    (within : ∀ gs ∈ bs, n*n < value gs ∧ value gs < (n+1)*(n+1) ∧ value gs ≤ X)
    (cert : ∀ gs ∈ bs, ∀ g ∈ gs, Prime g.p)
    (bound : K < 1000*(D*small (bs.map pack))) :
    ∃ vs : List Nat, vs.Nodup ∧ K < 1000*(D*vs.length) ∧
      ∀ v ∈ vs, n*n < v ∧ v < (n+1)*(n+1) ∧ v ≤ X ∧
        ∃ ps : List Nat, 1 ≤ ps.length ∧ ps.length ≤ 3 ∧
          product ps = v ∧ ∀ p ∈ ps, Prime p := by
  refine ⟨(bs.filter few).map value, nd.sublist ((List.filter_sublist).map value),
    by rw [few_count]; exact bound, ?_⟩
  intro v hv
  obtain ⟨gs,m,rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem,fs⟩ := List.mem_filter.mp m
  obtain ⟨lo,hi,size⟩ := within _ mem
  obtain ⟨len,eq,ps⟩ := expansion gs (fun g h => cert gs mem g h)
  refine ⟨lo,hi,size,factors gs,?_,by rw [len]; exact of_decide_eq_true fs,eq,ps⟩
  by_cases e : (factors gs).length = 0
  · rw [List.length_eq_zero_iff.mp e, product] at eq
    have : 1 ≤ n*n := Nat.mul_pos hn hn
    omega
  · omega


theorem distinct_products {n X D t : Nat} (bs : List (List Group))
    (hn : 0 < n) (hx : 1 < X) (ht : 0 < t)
    (nd : (bs.map value).Nodup)
    (within : ∀ gs ∈ bs, n*n < value gs ∧ value gs < (n+1)*(n+1) ∧ value gs ≤ X)
    (cert : ∀ gs ∈ bs, ∀ g ∈ gs, Prime g.p ∧ X^D ≤ g.p^(3*D)*X^g.f.loss)
    (main : 7803*t ≤ 1000*(D*bs.length))
    (cost : 1000*sumLoss (bs.map pack) ≤ 6406*t)
    (squares : 2000*(D*repeats (bs.map pack)) ≤ 7*t) :
    ∃ vs : List Nat, vs.Nodup ∧ 1394*t < 1000*(D*vs.length) ∧
      ∀ v ∈ vs, n*n < v ∧ v < (n+1)*(n+1) ∧ v ≤ X ∧
        ∃ ps : List Nat, 1 ≤ ps.length ∧ ps.length ≤ 3 ∧
          product ps = v ∧ ∀ p ∈ ps, Prime p := by
  have ok : ∀ r ∈ bs.map pack, Valid D r := by
    intro r hr
    obtain ⟨gs,m,rfl⟩ := List.mem_map.mp hr
    obtain ⟨lo,hi,size⟩ := within gs m
    exact valid_of_powers gs hx lo hi size (fun g h => (cert gs m g h).2)
  have bound := transfer _ ok ht (by simpa using main) cost squares
  exact extract bs hn nd within (fun gs a g h => (cert gs a g h).1) bound

/-- The square term is discharged using the actual prime-square sum over
the interval. The remaining scale condition compares D and t only.
For t = ceil(D n / log X) see WEIGHTS.md, sections 4 and 5. -/
theorem square_products {n D t : Nat} (hn : 10^31 ≤ n^2) (ht : 0 < t)
    (bs : List (List Group))
    (nd : (bs.map value).Nodup)
    (within : ∀ gs ∈ bs, n*n < value gs ∧ value gs ≤ n*n+(2*n-1))
    (ok : ∀ gs ∈ bs, Incidence.Eligible (n*n+(2*n-1)) gs)
    (cert : ∀ gs ∈ bs, ∀ g ∈ gs,
      (n*n+(2*n-1))^D ≤ g.p^(3*D)*(n*n+(2*n-1))^g.f.loss)
    (main : 7803*t ≤ 1000*(D*bs.length))
    (cost : 1000*sumLoss (bs.map pack) ≤ 6406*t)
    (scale : (422*D)^4 * (2*n-1)^3 ≤ (7*t)^4) :
    ∃ vs : List Nat, vs.Nodup ∧ 1394*t < 1000*(D*vs.length) ∧
      ∀ v ∈ vs, n*n < v ∧ v < (n+1)*(n+1) ∧ v ≤ n*n+(2*n-1) ∧
        ∃ ps : List Nat, 1 ≤ ps.length ∧ ps.length ≤ 3 ∧
          product ps = v ∧ ∀ p ∈ ps, Prime p := by
  have h := Incidence.square_bound hn bs nd within ok
  have e := Nat.mul_le_mul_left ((2*D)^4) h
  rw [← Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc ((2*D)^4), ← Nat.mul_pow,
    Nat.mul_right_comm 2 D 1000, Nat.mul_right_comm 2 D 211, Nat.mul_assoc (2*1000) D] at e
  have upper := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.le_trans e scale)
  rw [Nat.pow_two] at hn
  have hp : 0 < n := by
    by_cases h : n = 0
    · rw [h] at hn
      exact absurd hn (by decide)
    · omega
  apply distinct_products bs hp (by omega) ht nd _ _ main cost upper
  · intro gs a
    obtain ⟨lo,hi⟩ := within gs a
    refine ⟨lo,?_,hi⟩
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  · intro gs a g m
    exact ⟨((ok gs a).2 g m).1, cert gs a g m⟩

#print axioms square_products
#print axioms extract
#print axioms transfer
#print axioms distinct_products
end CountTransfer
