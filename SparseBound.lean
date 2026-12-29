import QuotientOverlap

/-!
Finite transfer from a bound for disjoint deficient intervals to a bound
on the number of exceptional square windows. The endpoint function can
be r + ceil(r^(9/20)). The analytic estimate is an explicit hypothesis.
-/
namespace SparseBound
open QuotientOverlap Replication

def Apart (stop : Nat → Nat) (r s : Nat) := stop r < s ∨ stop s < r

def Fits (stop : Nat → Nat) (n p r : Nat) :=
  n^2 < r*p ∧ stop r * p < (n+1)^2

/-- 'bad' can include both a restriction on the location and a bound
on the number of primes in the interval starting at r. -/
def Limit (stop : Nat → Nat) (bad : Nat → Prop) (B : Nat) :=
  ∀ rs : List Nat, rs.Pairwise (Apart stop) → (∀ r ∈ rs, bad r) → rs.length ≤ B

private theorem cross {n m p q r s : Nat} {stop : Nat → Nat}
    (pp : 0 < p) (pq : 0 < q) (hr : Fits stop n p r)
    (hs : Fits stop m q s) (le : r ≤ stop s) : n^2*q < (m+1)^2*p := by
  have a := Nat.mul_lt_mul_of_pos_right hr.1 pq
  have b := Nat.mul_le_mul_right (p*q) le
  have c := Nat.mul_lt_mul_of_pos_right hs.2 pp
  rw [Nat.mul_assoc r] at a
  rw [Nat.mul_assoc (stop s), Nat.mul_comm q p] at c
  exact Nat.lt_trans (Nat.lt_of_lt_of_le a b) c

theorem separate {n m p q r s : Nat} {stop : Nat → Nat}
    (pp : 0 < p) (pq : 0 < q) (hr : Fits stop n p r)
    (hs : Fits stop m q s) (no : ¬ Overlap n m p q) : Apart stop r s := by
  unfold Apart
  by_cases a : stop r < s
  · exact Or.inl a
  by_cases b : stop s < r
  · exact Or.inr b
  exact False.elim (no ⟨cross pp pq hr hs (by omega),cross pq pp hs hr (by omega)⟩)

private theorem many {xs : List Nat} {f : Nat → List Nat} {k : Nat}
    (h : ∀ x ∈ xs, k ≤ (f x).length) : xs.length*k ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h a (by simp)) (ih fun x m => h x (by simp [m]))

/-- A row lists prime labels. A label supplies at least d disjoint bad
intervals, strictly inside its quotient interval. -/
structure Family (M P d : Nat) (stop : Nat → Nat) (bad : Nat → Prop) where
  labels : Nat → List Nat
  windows : Nat → Nat → List Nat
  valid : ∀ n, M ≤ n → n ≤ 2*M → (labels n).Nodup ∧
    ∀ p ∈ labels n, Prime p ∧ p ≤ 2*P ∧ d ≤ (windows n p).length ∧
      (windows n p).Pairwise (Apart stop) ∧
      ∀ r ∈ windows n p, Fits stop n p r ∧ bad r

theorem disjoint_bound {M P d B R : Nat} {stop : Nat → Nat} {bad : Nat → Prop}
    (large : 40*P^2 ≤ M) (cap : Limit stop bad B) (fam : Family M P d stop bad)
    (ns : List Nat) (nd : ns.Nodup) (bounds : ∀ n ∈ ns, M ≤ n ∧ n ≤ 2*M)
    (supply : ∀ n ∈ ns, R + ns.length ≤ (fam.labels n).length + 1) :
    ns.length*(R*d) ≤ B := by
  have ok (n : Nat) (hn : n ∈ ns) := fam.valid n (bounds n hn).1 (bounds n hn).2
  obtain ⟨keep,good,unique⟩ := selection large ns fam.labels bounds supply
    (fun n hn => (ok n hn).1) (fun n hn p hp => ⟨((ok n hn).2 p hp).1,((ok n hn).2 p hp).2.1⟩)
  have info (n : Nat) (hn : n ∈ ns) (p : Nat) (hp : p ∈ keep n) :=
    (ok n hn).2 p ((good n hn).2.2 p hp)
  have apart (n m : Nat) (hn : n ∈ ns) (hm : m ∈ ns)
      (p q : Nat) (hp : p ∈ keep n) (hq : q ∈ keep m)
      (ne : ¬ (n = m ∧ p = q)) (r : Nat) (hr : r ∈ fam.windows n p)
      (s : Nat) (hs : s ∈ fam.windows m q) : Apart stop r s := by
    have a := info n hn p hp
    have b := info m hm q hq
    exact separate (Nat.lt_of_lt_of_le (by decide) a.1.1) (Nat.lt_of_lt_of_le (by decide) b.1.1)
      (a.2.2.2.2 r hr).1 (b.2.2.2.2 s hs).1
      (fun h => ne (unique n hn m hm p hp q hq h))
  let row (n : Nat) := (keep n).flatMap (fam.windows n)
  have count : ns.length*(R*d) ≤ (ns.flatMap row).length := by
    apply many
    intro n hn
    rw [← (good n hn).2.1]
    exact many (fun p hp => (info n hn p hp).2.2.1)
  refine Nat.le_trans count (cap _ ?_ ?_)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro n hn
      apply List.pairwise_flatMap.mpr
      refine ⟨fun p hp => (info n hn p hp).2.2.2.1,?_⟩
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (good n hn).1)
      intro p q hp hq ne
      exact apart n n hn hn p q hp hq (fun e => ne e.2)
    · apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
      intro n m hn hm ne r hr s hs
      obtain ⟨p,hp,rp⟩ := List.mem_flatMap.mp hr
      obtain ⟨q,hq,sq⟩ := List.mem_flatMap.mp hs
      exact apart n m hn hm p q hp hq (fun e => ne e.1) r rp s sq
  · intro r hr
    obtain ⟨n,hn,mem⟩ := List.mem_flatMap.mp hr
    obtain ⟨p,hp,rp⟩ := List.mem_flatMap.mp mem
    exact ((info n hn p hp).2.2.2.2 r rp).2

/-- First truncate the exceptional list at R. If R² d exceeds the
disjoint-interval limit, this truncation cannot be active. -/
theorem exception_bound {M P d B R : Nat} {stop : Nat → Nat} {bad : Nat → Prop}
    (large : 40*P^2 ≤ M) (cap : Limit stop bad B) (fam : Family M P d stop bad)
    (ns : List Nat) (nd : ns.Nodup) (bounds : ∀ n ∈ ns, M ≤ n ∧ n ≤ 2*M)
    (supply : ∀ n ∈ ns, 2*R ≤ (fam.labels n).length)
    (room : B < R*(R*d)) : ns.length*(R*d) ≤ B := by
  have bound := disjoint_bound (R := R) large cap fam (ns.take R) (nd.take)
    (fun n hn => bounds n (List.mem_of_mem_take hn)) (by
      intro n hn
      have := supply n (List.mem_of_mem_take hn)
      rw [List.length_take]
      omega)
  rw [List.length_take] at bound
  by_cases h : R ≤ ns.length
  · rw [Nat.min_eq_left h] at bound
    omega
  · rwa [Nat.min_eq_right (by omega)] at bound

#print axioms separate
#print axioms disjoint_bound
#print axioms exception_bound
end SparseBound
