import Std

/-!
Copying a hypothetical prime-free square interval by divisibility.
The copies have fixed width. A separate obstruction shows that the
original small divisors cannot certify the whole enlarged interval.
-/

namespace Replication

def Prime (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ d : Nat, d ∣ x → d = 1 ∨ d = x

def EmptySquare (n : Nat) : Prop :=
  ∀ x : Nat, n*n < x → x < (n+1)*(n+1) → ¬ Prime x

def Period (n M : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ≤ n → d ∣ M

def point (n M k r j : Nat) : Nat :=
  (n+k*M)*(n+k*M) + r*M + j

private theorem sqSucc (n : Nat) :
    (n+1)*(n+1) = n*n + 2*n + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem period_exists (n : Nat) : ∃ M : Nat, n*n + 2*n < M ∧ Period n M := by
  have aux (m : Nat) : ∃ T : Nat, 0 < T ∧ Period m T := by
    induction m with
    | zero => exact ⟨1, by decide, fun d h hd => by omega⟩
    | succ m ih =>
      obtain ⟨T, hT, h⟩ := ih
      refine ⟨(m+1)*T, Nat.mul_pos (by omega) hT, ?_⟩
      intro d hd hdm
      by_cases e : d = m+1
      · exact ⟨T, by rw [e]⟩
      obtain ⟨u, hu⟩ := h d hd (by omega)
      exact ⟨(m+1)*u, by rw [hu]; ac_rfl⟩
  obtain ⟨T, hT, h⟩ := aux n
  let B := n*n + 2*n + 1
  refine ⟨T*B, ?_, ?_⟩
  · have := Nat.mul_le_mul_right B (show 1 ≤ T by omega)
    rw [Nat.one_mul] at this
    exact Nat.lt_of_succ_le this
  · intro d hd hdn
    obtain ⟨u, hu⟩ := h d hd hdn
    exact ⟨u*B, by rw [hu, Nat.mul_assoc]⟩

theorem small_factor {n x : Nat} (hx : 2 ≤ x)
    (hupper : x < (n+1)*(n+1)) (hc : ¬ Prime x) :
    ∃ d : Nat, 2 ≤ d ∧ d ≤ n ∧ d ∣ x := by
  have hex : ∃ d : Nat, d ∣ x ∧ d ≠ 1 ∧ d ≠ x := by
    apply Classical.byContradiction
    intro h
    apply hc
    refine ⟨hx, ?_⟩
    intro d hd
    by_cases e : d = 1
    · exact Or.inl e
    exact Or.inr (Classical.byContradiction fun ne => h ⟨d, hd, e, ne⟩)
  obtain ⟨d, hd, hd1, hdx⟩ := hex
  obtain ⟨q, hq⟩ := hd
  have hd2 : 2 ≤ d := by
    by_cases e : d = 0
    · rw [e, Nat.zero_mul] at hq
      omega
    omega
  have hq2 : 2 ≤ q := by
    by_cases e : q = 0
    · rw [e, Nat.mul_zero] at hq
      omega
    by_cases e : q = 1
    · rw [e, Nat.mul_one] at hq
      omega
    omega
  by_cases e : d ≤ n
  · exact ⟨d, hd2, e, q, hq⟩
  refine ⟨q, hq2, ?_, d, by rw [hq, Nat.mul_comm]⟩
  by_cases f : q ≤ n
  · exact f
  have := Nat.mul_le_mul (show n+1 ≤ d by omega) (show n+1 ≤ q by omega)
  omega

private theorem shift (n M k r j : Nat) :
    point n M k r j = n*n+j + (n*k + k*(n+k*M) + r)*M := by
  unfold point
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- Blocks indexed by 0 through 2k lie inside the new square interval. -/
theorem inside {n M k r j : Nat} (hr : r ≤ 2*k) (hj : 1 ≤ j) (hj' : j ≤ 2*n) :
    (n+k*M)*(n+k*M) < point n M k r j ∧
    point n M k r j < (n+k*M+1)*(n+k*M+1) := by
  have h := Nat.mul_le_mul_right M hr
  rw [Nat.mul_assoc] at h
  unfold point
  rw [sqSucc]
  omega

theorem separated {n M k r s j i : Nat} (hM : 2*n < M) (hrs : r < s)
    (hj : j ≤ 2*n) (hi : 1 ≤ i) :
    point n M k r j < point n M k s i := by
  have := Nat.mul_le_mul_right M (show r+1 ≤ s by omega)
  rw [Nat.succ_mul] at this
  unfold point
  omega

/-- The divisibility witnesses continue to work even beyond the new interval. -/
theorem replicate {n M : Nat} (hn : 1 ≤ n) (h : EmptySquare n) (hp : Period n M)
    (k r j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 2*n) : ¬ Prime (point n M k r j) := by
  have hnn : n ≤ n*n := by
    have := Nat.mul_le_mul_left n hn
    rw [Nat.mul_one] at this
    exact this
  have hu : n*n+j < (n+1)*(n+1) := by rw [sqSucc]; omega
  obtain ⟨d, hd, hdn, a, ha⟩ := small_factor (by omega) hu (h _ (by omega) hu)
  obtain ⟨b, hb⟩ := hp d hd hdn
  rw [shift]
  intro hprime
  have dv : d ∣ n*n+j + (n*k + k*(n+k*M) + r)*M := by
    let t := n*k + k*(n+k*M) + r
    change d ∣ n*n+j + t*M
    refine ⟨a+t*b, ?_⟩
    rw [ha, hb, Nat.mul_add]
    ac_rfl
  have := hprime.2 d dv
  omega

/-- Every gap between successive copies contains a position congruent to 1
modulo M. No non-unit divisor of M can cover this position. -/
theorem obstruction {n M : Nat} (hn : 1 ≤ n) (hM : n*n + 2*n < M)
    (k r : Nat) :
    ∃ j : Nat, 2*n < j ∧ j ≤ M ∧
      ∀ d : Nat, 2 ≤ d → d ∣ M → ¬ d ∣ point n M k r j := by
  have hnn : 1 ≤ n*n := Nat.mul_pos hn hn
  let j := M - n*n + 1
  have he : n*n+j = M+1 := by unfold j; omega
  refine ⟨j, by omega, by omega, ?_⟩
  intro d hd hdM hdpt
  rw [shift, he] at hdpt
  let t := n*k + k*(n+k*M) + r
  have hdiv : d ∣ M + t*M := by
    obtain ⟨b,hb⟩ := hdM
    refine ⟨b+t*b, ?_⟩
    rw [hb, Nat.mul_add]
    ac_rfl
  obtain ⟨u, hu⟩ := hdiv
  obtain ⟨v, hv⟩ := hdpt
  change M+1+t*M = d*v at hv
  by_cases e : v ≤ u
  · have := Nat.mul_le_mul_left d e
    omega
  have hh := Nat.mul_le_mul_left d (show u+1 ≤ v by omega)
  rw [Nat.mul_succ] at hh
  omega

#print axioms period_exists
#print axioms small_factor
#print axioms inside
#print axioms separated
#print axioms replicate
#print axioms obstruction

/-- In every full period, take the offset whose value is 1 modulo M.
Using n² - 1 in the remainder also covers M dividing n². -/
theorem free_offset {n M : Nat} (hn : 1 ≤ n) (hM : 0 < M) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ M ∧
      ∀ d : Nat, 2 ≤ d → d ∣ M → ¬ d ∣ n*n+j := by
  let a := n*n - 1
  let j := M - (a % M)
  have ha : a + 1 = n*n := Nat.sub_add_cancel (Nat.mul_pos hn hn)
  have hr := Nat.mod_lt a hM
  have hj : j + a % M = M := Nat.sub_add_cancel (by omega)
  have he : n*n+j = 1 + M*(a/M+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div a M
    omega
  refine ⟨j, by omega, by omega, ?_⟩
  intro d hd hdM hdiv
  rw [he] at hdiv
  have hprod : d ∣ M*(a/M+1) := by
    obtain ⟨b,hb⟩ := hdM
    exact ⟨b*(a/M+1), by rw [← Nat.mul_assoc, ← hb]⟩
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left hprod).mpr hdiv)
  omega

/-- A free offset must lie outside the original copy. Its residue
is preserved simultaneously at every translated position. -/
theorem free_offset_transfer {n M j : Nat} (hn : 1 ≤ n)
    (h : EmptySquare n) (hp : Period n M) (hj : 1 ≤ j)
    (hf : ∀ d : Nat, 2 ≤ d → d ∣ M → ¬ d ∣ n*n+j) :
    2*n < j ∧
    ∀ k r d : Nat, 2 ≤ d → d ∣ M → ¬ d ∣ point n M k r j := by
  constructor
  · by_cases he : j ≤ 2*n
    · have hu : n*n+j < (n+1)*(n+1) := by rw [sqSucc]; omega
      have hnn : 1 ≤ n*n := Nat.mul_pos hn hn
      obtain ⟨d, hd, hdn, hdv⟩ := small_factor (by omega) hu (h _ (by omega) hu)
      exact False.elim (hf d hd (hp d hd hdn) hdv)
    omega
  · intro k r d hd hdM hdiv
    rw [shift] at hdiv
    let t := n*k + k*(n+k*M) + r
    have hprod : d ∣ t*M := by
      obtain ⟨b,hb⟩ := hdM
      exact ⟨t*b, by rw [hb]; ac_rfl⟩
    exact hf d hd hdM ((Nat.dvd_add_iff_left hprod).mpr hdiv)

/-- Even for an arbitrary positive period, a single offset escapes
all of its nontrivial divisors in every gap. In particular M > 2n
follows from the hypotheses. -/
theorem uniform_obstruction {n M : Nat} (hn : 1 ≤ n)
    (h : EmptySquare n) (hp : Period n M) (hM : 0 < M) :
    ∃ j : Nat, 2*n < j ∧ j ≤ M ∧
      ∀ k r d : Nat, 2 ≤ d → d ∣ M → ¬ d ∣ point n M k r j := by
  obtain ⟨j, hj, hjM, hf⟩ := free_offset hn hM
  obtain ⟨hout, hcopy⟩ := free_offset_transfer hn h hp hj hf
  exact ⟨j, hout, hjM, hcopy⟩

#print axioms free_offset
#print axioms free_offset_transfer
#print axioms uniform_obstruction

end Replication
