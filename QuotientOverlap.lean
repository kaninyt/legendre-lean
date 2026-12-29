import Replication

/-!
Quotient intervals of distinct square windows.
If p,q are positive, Overlap n m p q expresses intersection of
(n²/p,(n+1)²/p) and (m²/q,(m+1)²/q) without real division.
No prime-gap estimate is used.
-/
namespace QuotientOverlap
open Replication

def Overlap (n m p q : Nat) : Prop :=
  n^2 * q < (m+1)^2 * p ∧ m^2 * p < (n+1)^2 * q

private theorem expansion (x : Nat) : (x+1)^2 = x^2 + (2*x+1) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem error {x a b M P : Nat} (pos : 1 ≤ M) (ux : x ≤ 2*M)
    (ua : a ≤ 2*P) (ub : b ≤ 2*P) :
    (2*x+1)*(a*b) ≤ 20*P^2*M := by
  have h := Nat.mul_le_mul (show 2*x+1 ≤ 5*M by omega) (Nat.mul_le_mul ua ub)
  apply Nat.le_trans h
  rw [Nat.pow_two, show 20 = 5*2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

private theorem one_side {n m M P p q r s : Nat} (pos : 1 ≤ M)
    (large : 40*P^2 ≤ M) (un : n ≤ 2*M) (lm : M ≤ m) (um : m ≤ 2*M)
    (uq : q ≤ 2*P) (ur : r ≤ 2*P) (us : s ≤ 2*P) (ps : 0 < s)
    (first : m^2*p < (n+1)^2*q) (second : n^2*s < (m+1)^2*r) :
    p*s ≤ r*q := by
  have e := Nat.mul_lt_mul_of_pos_right first ps
  have f := Nat.mul_le_mul_right q (Nat.le_of_lt second)
  rw [Nat.mul_assoc, expansion, Nat.mul_assoc, Nat.add_mul] at e
  rw [Nat.mul_assoc, expansion, Nat.mul_assoc, Nat.add_mul, Nat.mul_comm s q] at f
  have u := error pos un uq us
  have v := error pos um ur uq
  have w := Nat.le_trans (Nat.mul_le_mul_right M large) (Nat.mul_le_mul lm lm)
  rw [← Nat.pow_two, Nat.mul_assoc 40] at w
  rw [Nat.mul_assoc 20] at u v
  by_cases h : p*s ≤ r*q
  · exact h
  · have bad := Nat.mul_le_mul_left (m^2) (show r*q+1 ≤ p*s by omega)
    rw [Nat.mul_add, Nat.mul_one] at bad
    omega

/-- All intersecting pairs give the same ratio. Primality is not needed here. -/
theorem same_ratio {n m M P p q r s : Nat} (pos : 1 ≤ M) (large : 40*P^2 ≤ M)
    (un : n ≤ 2*M) (lm : M ≤ m) (um : m ≤ 2*M)
    (up : p ≤ 2*P) (uq : q ≤ 2*P) (ur : r ≤ 2*P) (us : s ≤ 2*P)
    (pq : 0 < q) (ps : 0 < s)
    (h : Overlap n m p q) (g : Overlap n m r s) : p*s = r*q :=
  Nat.le_antisymm (one_side pos large un lm um uq ur us ps h.2 g.1)
    (one_side pos large un lm um us up uq pq g.2 h.1)

/-- A common factor cannot produce overlapping windows for different indices. -/
theorem off_diagonal {n m p q : Nat} (ne : n ≠ m)
    (h : Overlap n m p q) : p ≠ q := by
  intro he
  subst q
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact Nat.not_le_of_lt h.2 (Nat.mul_le_mul_right p
      (Nat.pow_le_pow_left (show n+1 ≤ m by omega) _))
  · exact Nat.not_le_of_lt h.1 (Nat.mul_le_mul_right p
      (Nat.pow_le_pow_left (show m+1 ≤ n by omega) _))

/-- Among all prime labels at most 2P, two different square windows
have at most one ordered pair of labels giving an intersection. -/
theorem unique_pair {n m M P p q r s : Nat} (large : 40*P^2 ≤ M)
    (ne : n ≠ m) (un : n ≤ 2*M) (lm : M ≤ m) (um : m ≤ 2*M)
    (up : p ≤ 2*P) (uq : q ≤ 2*P) (ur : r ≤ 2*P) (us : s ≤ 2*P)
    (hp : Prime p) (hq : Prime q) (hr : Prime r) (hs : Prime s)
    (h : Overlap n m p q) (g : Overlap n m r s) : p = r ∧ q = s := by
  have a := hp.1
  have b := hq.1
  have c := hs.1
  have eq := same_ratio (show 1 ≤ M by omega) large un lm um up uq ur us
    (by omega) (by omega) h g
  have same : p = r := by
    rcases hp.2 _ (Nat.gcd_dvd_left p r) with one | full
    · have dv : p ∣ r*q := by rw [← eq]; exact Nat.dvd_mul_right _ _
      have w := Nat.dvd_gcd (Nat.dvd_mul_right p q) dv
      rw [Nat.gcd_mul_right, one, Nat.one_mul] at w
      have := hq.2 p w
      have := off_diagonal ne h
      omega
    · have dv := Nat.gcd_dvd_right p r
      rw [full] at dv
      have := hr.2 p dv
      omega
  subst r
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) eq).symm⟩

/-- At one fixed index different labels have disjoint quotient windows. -/
theorem same_index {n M P p q : Nat} (large : 40*P^2 ≤ M)
    (ln : M ≤ n) (un : n ≤ 2*M)
    (up : p ≤ 2*P) (uq : q ≤ 2*P) (hp : Prime p) (hq : Prime q)
    (h : Overlap n n p q) : p = q := by
  have a := hp.1
  have b := hq.1
  have t : n^2 < (n+1)^2 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (show 2 ≠ 0 by decide)
  have ref : Overlap n n 1 1 := by simp [Overlap,t]
  have pos : 1 ≤ P := by omega
  have l := Nat.pow_le_pow_left pos 2
  have eq := same_ratio (show 1 ≤ M by omega) large un ln un up uq
    (by omega) (by omega) (by omega) (by decide) h ref
  simpa using eq

/-- Delete at most one label from a row for each forbidden row. -/
private theorem prune (rows labels : List Nat) (bad : Nat → Nat → Prop)
    (nd : labels.Nodup)
    (single : ∀ m ∈ rows, ∀ p ∈ labels, ∀ q ∈ labels, bad m p → bad m q → p = q) :
    ∃ keep : List Nat, keep.Nodup ∧ (∀ p ∈ keep, p ∈ labels) ∧
      labels.length ≤ keep.length + rows.length ∧
      ∀ p ∈ keep, ∀ m ∈ rows, ¬ bad m p := by
  induction rows with
  | nil => exact ⟨labels,nd,fun _ a => a,Nat.le_refl _,by simp⟩
  | cons m rows ih =>
    obtain ⟨xs,dups,sub,len,safe⟩ := ih (fun x hx => single x (by simp [hx]))
    by_cases ex : ∃ p ∈ xs, bad m p
    · obtain ⟨p,hp,bp⟩ := ex
      have inc : ∀ q ∈ xs.erase p, q ∈ xs := fun _ hq => List.mem_of_mem_erase hq
      have drop := List.length_erase_of_mem hp
      have hlen := List.length_pos_of_mem hp
      refine ⟨xs.erase p,dups.erase _,fun q hq => sub q (inc q hq),?_,?_⟩
      · rw [List.length_cons]
        omega
      · intro q hq r hr f
        rcases List.mem_cons.mp hr with rfl | rest
        · have eq := single r (by simp) p (sub _ hp) q (sub _ (inc _ hq)) bp f
          subst q
          exact (List.Nodup.not_mem_erase dups) hq
        · exact safe _ (inc _ hq) r rest f
    · refine ⟨xs,dups,sub,?_,?_⟩
      · rw [List.length_cons]
        omega
      · intro p hp r hr f
        rcases List.mem_cons.mp hr with rfl | rest
        · exact ex ⟨p,hp,f⟩
        · exact safe p hp r rest f

/-- Each row may use its own set of prime labels. If a list of K rows
has at least R+K−1 distinct labels per row, keep R per row such that the
resulting K*R windows are disjoint for K different indices. No lower cutoff for the primes
is needed. Duplicates in ns use the same selection. -/
theorem selection {M P R : Nat} (large : 40*P^2 ≤ M)
    (ns : List Nat) (labels : Nat → List Nat)
    (bounds : ∀ n ∈ ns, M ≤ n ∧ n ≤ 2*M)
    (many : ∀ n ∈ ns, R + ns.length ≤ (labels n).length + 1)
    (nd : ∀ n ∈ ns, (labels n).Nodup)
    (prime : ∀ n ∈ ns, ∀ p ∈ labels n, Prime p ∧ p ≤ 2*P) :
    ∃ keep : Nat → List Nat,
      (∀ n ∈ ns, (keep n).Nodup ∧ (keep n).length = R ∧
        ∀ p ∈ keep n, p ∈ labels n) ∧
      ∀ n ∈ ns, ∀ m ∈ ns, ∀ p ∈ keep n, ∀ q ∈ keep m,
        Overlap n m p q → n = m ∧ p = q := by
  classical
  let bad (n m p : Nat) : Prop := n ≠ m ∧ ∃ q ∈ labels m, Overlap n m p q
  have choose (n : Nat) : ∃ xs : List Nat, n ∈ ns →
      xs.Nodup ∧ xs.length = R ∧ (∀ p ∈ xs, p ∈ labels n) ∧
        ∀ p ∈ xs, ∀ m ∈ ns, ¬ bad n m p := by
    by_cases mem : n ∈ ns
    · have single : ∀ m ∈ ns, ∀ p ∈ labels n, ∀ r ∈ labels n,
          bad n m p → bad n m r → p = r := by
        rintro m hm p hp r hr ⟨ne,q,hq,h⟩ ⟨_,s,hs,g⟩
        obtain ⟨pp,up⟩ := prime n mem p hp
        obtain ⟨pq,uq⟩ := prime m hm q hq
        obtain ⟨pr,ur⟩ := prime n mem r hr
        obtain ⟨ps,us⟩ := prime m hm s hs
        exact (unique_pair large ne (bounds n mem).2 (bounds m hm).1 (bounds m hm).2
          up uq ur us pp pq pr ps h g).1
      obtain ⟨xs,dups,sub,len,safe⟩ := prune (ns.erase n) (labels n) (bad n) (nd n mem)
        (fun m hm => single m (List.mem_of_mem_erase hm))
      have drop := List.length_erase_of_mem mem
      have positive := List.length_pos_of_mem mem
      have size := many n mem
      have inc : ∀ p ∈ xs.take R, p ∈ xs := fun _ h => List.mem_of_mem_take h
      refine ⟨xs.take R,fun _ => ⟨dups.take,?_,fun p hp => sub _ (inc p hp),
        fun p hp m hm hit => safe _ (inc p hp) m ((List.mem_erase_of_ne (Ne.symm hit.1)).mpr hm) hit⟩⟩
      rw [List.length_take, Nat.min_eq_left (by omega)]
    · exact ⟨[],fun h => False.elim (mem h)⟩
  obtain ⟨keep,good⟩ := Classical.axiomOfChoice choose
  refine ⟨keep,fun n hn => ⟨(good n hn).1,(good n hn).2.1,(good n hn).2.2.1⟩,?_⟩
  intro n hn m hm p hp q hq inter
  have pm := (good n hn).2.2.1 p hp
  have qm := (good m hm).2.2.1 q hq
  by_cases eq : n = m
  · subst m
    obtain ⟨pp,up⟩ := prime n hn p pm
    obtain ⟨pq,uq⟩ := prime n hn q qm
    exact ⟨rfl,same_index large (bounds n hn).1 (bounds n hn).2 up uq pp pq inter⟩
  · exact False.elim ((good n hn).2.2.2 p hp m hm ⟨eq,q,qm,inter⟩)

#print axioms same_index
#print axioms selection
#print axioms same_ratio
#print axioms off_diagonal
#print axioms unique_pair
end QuotientOverlap
