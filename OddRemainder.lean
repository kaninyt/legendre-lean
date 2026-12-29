import Std

/-!
Counting a list of distinct odd squarefree integers by excluding the
moduli 2, 9, 25, 49, 121, 169. The prefix recurrence is adapted from
Wheel.lean. Keeping the two endpoint errors separate saves a factor of
almost two compared with a translated-interval error.
-/
namespace OddRemainder

def SquareFree (n : Nat) : Prop := ∀ r : Nat, 2 ≤ r → ¬ r*r ∣ n

private def survives (ps : List Nat) (n : Nat) : Prop :=
  ∀ d ∈ ps, ¬ d ∣ n

private instance (ps : List Nat) (n : Nat) : Decidable (survives ps n) := by
  unfold survives
  infer_instance

private def pref (ps : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref ps n + if survives ps n then 1 else 0

/-- Number of multiples of p in [0,n), including 0 for n > 0. -/
private def hits (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hits p n + if p ∣ n then 1 else 0

private theorem hit_eq {p n : Nat} (hu : n ≤ p*hits p n)
    (hv : p*hits p n < n+p) (hd : p ∣ n) : p*hits p n = n := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : hits p n ≤ k
  · have := Nat.mul_le_mul_left p h
    omega
  have := Nat.mul_le_mul_left p (show k+1 ≤ hits p n by omega)
  rw [Nat.mul_succ] at this
  omega

private theorem hit_bounds {p : Nat} (hp : 0 < p) (n : Nat) :
    n ≤ p*hits p n ∧ p*hits p n < n+p := by
  induction n with
  | zero => simp [hits, hp]
  | succ n ih =>
    rw [hits]
    by_cases h : p ∣ n
    · have e := hit_eq ih.1 ih.2 h
      rw [if_pos h, Nat.mul_succ]
      omega
    · have ne : n ≠ p*hits p n := fun e => h ⟨_, e⟩
      simp only [if_neg h, Nat.add_zero]
      omega

private theorem scale {ps : List Nat} {p : Nat} (cop : ∀ d ∈ ps, Nat.Coprime d p)
    (n : Nat) : survives ps (p*n) ↔ survives ps n := by
  constructor
  · intro h d hd hdiv
    exact h d hd (Nat.dvd_mul_left_of_dvd hdiv p)
  · intro h d hd hdiv
    exact h d hd ((cop d hd).dvd_of_dvd_mul_left hdiv)

private theorem sieve {ps : List Nat} {p : Nat} (hp : 0 < p)
    (cop : ∀ d ∈ ps, Nat.Coprime d p) (n : Nat) :
    pref (p::ps) n + pref ps (hits p n) = pref ps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have test : survives (p::ps) n ↔ ¬p ∣ n ∧ survives ps n := by simp [survives]
    rw [pref, pref, hits]
    by_cases hd : p ∣ n
    · have e := hit_eq (hit_bounds hp n).1 (hit_bounds hp n).2 hd
      have h : survives ps (hits p n) ↔ survives ps n := by
        rw [← scale cop (hits p n), e]
      rw [if_pos hd, pref, if_neg (fun v => (test.mp v).1 hd)]
      simp only [h]
      omega
    · rw [if_neg hd, Nat.add_zero]
      have h : survives (p::ps) n ↔ survives ps n := by simp [test, hd]
      simp only [h]
      omega


private def bounds (ps : List Nat) (D A U V : Nat) : Prop :=
  ∀ n : Nat, D * pref ps (n+1) ≤ A*n+U ∧ A*n ≤ D*pref ps (n+1)+V

private theorem start : bounds [2] 2 1 1 0 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pref]
    have e : survives [2] (n+1) ↔ ¬ 2 ∣ (n+1) := by simp [survives]
    simp only [e]
    split <;> omega

private theorem next {ps : List Nat} {D A U V : Nat} (p : Nat)
    (cop : ∀ d ∈ ps, Nat.Coprime d (p+1)) (prev : bounds ps D A U V) :
    bounds ((p+1)::ps) (D*(p+1)) (A*p)
      ((U+V)*(p+1)+A*p) ((U+V)*(p+1)) := by
  intro n
  have hp : 0 < p+1 := Nat.succ_pos p
  let m := hits (p+1) (n+1)-1
  have hm : (p+1)*m ≤ n ∧ n ≤ (p+1)*m+p := by
    have hh := hit_bounds hp (n+1)
    have pos : 0 < hits (p+1) (n+1) := by
      by_cases z : hits (p+1) (n+1) = 0
      · rw [z, Nat.mul_zero] at hh
        omega
      omega
    have he : hits (p+1) (n+1) = m+1 := by unfold m; omega
    rw [he, Nat.mul_succ] at hh
    omega
  have he : hits (p+1) (n+1) = m+1 := by
    have hh := (hit_bounds hp (n+1)).1
    by_cases z : hits (p+1) (n+1) = 0
    · rw [z, Nat.mul_zero] at hh
      omega
    unfold m
    omega
  have e := sieve hp cop (n+1)
  rw [he] at e
  have hu := Nat.mul_le_mul_left (p+1) (prev n).1
  have hv := Nat.mul_le_mul_left (p+1) (prev n).2
  rw [← e] at hu hv
  have hmu := Nat.mul_le_mul_left (p+1) (prev m).1
  have hmv := Nat.mul_le_mul_left (p+1) (prev m).2
  have hi := Nat.mul_le_mul_left A hm.1
  have hj := Nat.mul_le_mul_left A hm.2
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] at hu hv hmu hmv hi hj ⊢
  omega

private def moduli : List Nat := [169,121,49,25,9,2]

private theorem certificate : bounds moduli 450900450 185794560 6729552976 6543758416 := by
  have h9 : bounds [9,2] 18 8 17 9 := next 8 (by decide) start
  have h25 : bounds [25,9,2] 450 192 842 650 := next 24 (by decide) h9
  have h49 : bounds [49,25,9,2] 22050 9216 82324 73108 := next 48 (by decide) h25
  have h121 : bounds [121,49,25,9,2] 2668050 1105920 19913192 18807272 :=
    next 120 (by decide) h49
  exact next 168 (by decide) h121

/-- All candidates in [1,L]. Zero is removed since 2 divides zero. -/
def candidates (L : Nat) : List Nat :=
  (List.range (L+1)).filter (fun d => decide (survives moduli d))

theorem candidate_count (L : Nat) :
    450900450 * (candidates L).length ≤ 185794560*L+6729552976 := by
  have len (n : Nat) :
      ((List.range n).filter (fun d => decide (survives moduli d))).length =
        pref moduli n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, pref]
      by_cases h : survives moduli n <;> simp [h]
  rw [candidates, len]
  exact (certificate L).1

private theorem length_subset (xs ys : List Nat) (h : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    have ha := sub a (by simp)
    have e : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have ne : x ≠ a := by intro eq; subst x; exact hn hx
      exact (List.mem_erase_of_ne ne).mpr (sub x (List.mem_cons_of_mem _ hx))
    have m := ih _ ht e
    rw [List.length_erase_of_mem ha] at m
    have p : ys.length > 0 := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem support_le {L : Nat} {ds : List Nat} (hn : ds.Nodup)
    (ok : ∀ d ∈ ds, d ≤ L ∧ ¬ 2 ∣ d ∧ SquareFree d) :
    ds.length ≤ (candidates L).length := by
  apply length_subset _ _ hn
  intro d hd
  obtain ⟨hu,ho,hs⟩ := ok d hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
  intro r hr
  have h : ∀ u ∈ moduli, u = 2 ∨ ∃ j, 2 ≤ j ∧ j*j = u := by
    simp only [moduli, List.forall_mem_cons]
    exact ⟨Or.inr ⟨13,by decide,rfl⟩,Or.inr ⟨11,by decide,rfl⟩,
      Or.inr ⟨7,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,
      Or.inr ⟨3,by decide,rfl⟩,Or.inl trivial,by simp⟩
  rcases h r hr with rfl | ⟨j,hj,rfl⟩
  · exact ho
  · exact hs j hj

theorem count_le {L : Nat} {ds : List Nat} (hL : 7257 ≤ L) (hn : ds.Nodup)
    (ok : ∀ d ∈ ds, d ≤ L ∧ ¬ 2 ∣ d ∧ SquareFree d) :
    1000*ds.length ≤ 415*L := by
  have := candidate_count L
  have := support_le hn ok
  omega

#print axioms candidate_count
#print axioms support_le
#print axioms count_le
end OddRemainder
