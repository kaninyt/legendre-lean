import Std

/-!
Finite Richert weight accounting for k = 3, k₂ = 3, λ = 1.
Each row groups the prime factors of one sifted integer by distinct prime.
Use units of 1/D, with D positive. An upper approximation to the
positive part of 1 − log p / log y is allowed, where y = X^(1/3).
The multiplicity-weighted loss has a lower bound from the product of the
factors. The sieve charges only the sum over distinct factors.

No estimates involving real logarithms, or asymptotic sieve estimates,
are assumed as axioms. The public lemmas state their input inequalities.
-/

namespace Richert

structure Factor where
  mult : Nat
  loss : Nat

abbrev Row := List Factor

def omegaCount (r : Row) := (r.map Factor.mult).sum
def loss (r : Row) := (r.map Factor.loss).sum
def withMult (r : Row) := (r.map fun f => f.mult * f.loss).sum
def hit (f : Factor) := if 2 ≤ f.mult ∧ 0 < f.loss then 1 else 0
def hits (r : Row) := (r.map hit).sum

def Valid (D : Nat) (r : Row) : Prop :=
  D*omegaCount r ≤ 3*D + withMult r ∧
  (omegaCount r = 4 → ∀ f ∈ r, f.mult ≤ 3)

def sumLoss (rows : List Row) := (rows.map loss).sum
def small (rows : List Row) :=
  (rows.map fun r => if omegaCount r ≤ 3 then 1 else 0).sum
def repeats (rows : List Row) := (rows.map hits).sum

private theorem cap (r : Row) (m : Nat) (h : ∀ f ∈ r, f.mult ≤ m) :
    withMult r ≤ m * loss r := by
  induction r with
  | nil => simp [withMult, loss]
  | cons f fs ih =>
    have a := Nat.mul_le_mul_right f.loss (h f (by simp))
    have b := ih (fun v hv => h v (by simp [hv]))
    simp only [withMult, loss, List.map_cons, List.sum_cons, Nat.mul_add] at b ⊢
    exact Nat.add_le_add a b

private theorem count_cap (r : Row) : ∀ f ∈ r, f.mult ≤ omegaCount r := by
  induction r with
  | nil => simp
  | cons f fs ih =>
    intro g hg
    simp only [omegaCount, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hg with same | rest
    · subst g; omega
    · have := ih g rest
      omega

private theorem clean (r : Row) (h : hits r = 0) :
    withMult r ≤ loss r := by
  induction r with
  | nil => simp [withMult, loss]
  | cons f fs ih =>
    have hh : hit f + hits fs = 0 := h
    have b := ih (by omega)
    have a : f.mult*f.loss ≤ f.loss := by
      unfold hit at hh
      by_cases hz : f.loss = 0
      · simp [hz]
      · have m : f.mult ≤ 1 := by split at hh <;> omega
        simpa using Nat.mul_le_mul_right f.loss m
    exact Nat.add_le_add a b

/-- If Ω ≥ 4, every row has at least a third of the full loss.
At Ω = 4 the only forbidden multiplicity pattern is the fourth power.
At Ω ≥ 5 we may allow the largest multiplicity to reach Ω itself. -/
theorem third (D : Nat) (r : Row) (ok : Valid D r) (large : 4 ≤ omegaCount r) :
    D ≤ 3*loss r := by
  obtain ⟨h,c⟩ := ok
  by_cases e : omegaCount r = 4
  · have a := cap r 3 (c e)
    rw [e, Nat.mul_comm D 4] at h
    omega
  · have a := cap r (omegaCount r) (count_cap r)
    by_cases g : D ≤ 3*loss r
    · exact g
    have b := Nat.mul_le_mul_right (omegaCount r) (show 3*loss r ≤ D by omega)
    rw [Nat.mul_assoc 3, Nat.mul_comm (loss r)] at b
    have t := Nat.mul_le_mul_left D (show 5 ≤ omegaCount r by omega)
    rw [Nat.mul_comm D 5] at t
    omega

/-- A row with Ω ≤ 3 contributes at most λ.
A row with Ω ≥ 4 contributes at most 2λ/3 per square incidence. -/
theorem row_bound (D : Nat) (r : Row) (ok : Valid D r) :
    3*D ≤ 3*loss r + 3*D*(if omegaCount r ≤ 3 then 1 else 0) + 2*D*hits r := by
  split
  · rw [Nat.mul_one]; omega
  · rw [Nat.mul_zero]
    have large : 4 ≤ omegaCount r := by omega
    by_cases z : hits r = 0
    · have a := clean r z
      have b := Nat.mul_le_mul_left (D) large
      have h := ok.1
      rw [Nat.mul_comm D 4] at b
      omega
    · have a := third D r ok large
      have b := Nat.mul_le_mul_left (2*D) (show 1 ≤ hits r by omega)
      rw [Nat.mul_one] at b
      omega

/-- In unscaled notation W ≤ λ r₃ + (2/3) λ S_sq.
Here S_sq counts incidences, and only the sifted rows are needed. -/
theorem accounting (D : Nat) (rows : List Row) (ok : ∀ r ∈ rows, Valid D r) :
    3*D*rows.length ≤ 3*sumLoss rows + 3*D*small rows + 2*D*repeats rows := by
  induction rows with
  | nil => simp [sumLoss, small, repeats]
  | cons r rs ih =>
    have a := row_bound D r (ok r (by simp))
    have b := ih (fun v hv => ok v (by simp [hv]))
    simp only [sumLoss, small, repeats, List.length_cons, List.map_cons, List.sum_cons,
      Nat.mul_succ, Nat.mul_add] at b ⊢
    omega

#print axioms third
#print axioms row_bound
#print axioms accounting

/-!
Power certificates give a purely integral way to certify Valid.
A group represents p^mult. For p above the threshold the loss is zero.
For p below the threshold choose the least L satisfying
X^D ≤ p^(3 D) X^L. This is the ceiling of the scaled loss.
The proof only needs the displayed inequality.
-/

structure Group where
  p : Nat
  f : Factor

def pack (gs : List Group) : Row := gs.map Group.f
def value : List Group → Nat
  | [] => 1
  | g :: gs => g.p ^ g.f.mult * value gs

private theorem zero_value (gs : List Group) (h : omegaCount (pack gs) = 0) :
    value gs = 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g.f.mult + omegaCount (pack gs) = 0 at h
    change g.p ^ g.f.mult * value gs = 1
    rw [show g.f.mult = 0 by omega, ih (by omega), Nat.pow_zero, Nat.one_mul]

private theorem exclusive (gs : List Group) (g : Group) (mem : g ∈ gs)
    (same : omegaCount (pack gs) ≤ g.f.mult) :
    value gs = g.p ^ g.f.mult := by
  induction gs with
  | nil => simp at mem
  | cons u gs ih =>
    change u.f.mult + omegaCount (pack gs) ≤ g.f.mult at same
    change u.p ^ u.f.mult * value gs = _
    rcases List.mem_cons.mp mem with e|e
    · subst u
      rw [zero_value gs (by omega), Nat.mul_one]
    · have h := count_cap (pack gs) g.f (List.mem_map_of_mem e)
      rw [show u.f.mult = 0 by omega, Nat.pow_zero, Nat.one_mul, ih e (by omega)]

private theorem fourth_free (n x : Nat) (lo : n*n < x)
    (hi : x < (n+1)*(n+1)) (p : Nat) : x ≠ p^4 := by
  intro e
  rw [show p^4 = p^2 * p^2 by rw [← Nat.pow_add]] at e
  by_cases h : p^2 ≤ n
  · have := Nat.mul_le_mul h h
    omega
  · have a : n+1 ≤ p^2 := by omega
    have := Nat.mul_le_mul a a
    omega

private theorem power_join (X D : Nat) (gs : List Group)
    (cert : ∀ g ∈ gs, X^D ≤ g.p^(3*D)*X^g.f.loss) :
    X^(D*omegaCount (pack gs)) ≤ value gs ^ (3*D) * X^withMult (pack gs) := by
  induction gs with
  | nil => simp [pack, omegaCount, value, withMult]
  | cons g gs ih =>
    have a := Nat.pow_le_pow_left (cert g (by simp)) g.f.mult
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (3*D), Nat.pow_mul g.p, Nat.mul_comm g.f.loss] at a
    have b := ih (fun v hv => cert v (by simp [hv]))
    change X^(D*(g.f.mult + omegaCount (pack gs))) ≤
      (g.p ^ g.f.mult * value gs)^(3*D)*X^(g.f.mult*g.f.loss + withMult (pack gs))
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_pow, Nat.pow_add X, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul a b

/-- A verified source of valid rows in an open square interval.
The implication only needs a product representation, irrespective of
whether the bases are prime. For a prime-factor count the input groups
must of course come from the actual prime factorisation. -/
theorem valid_of_powers {n X D : Nat} (gs : List Group) (hx : 1 < X)
    (lo : n*n < value gs) (hi : value gs < (n+1)*(n+1)) (size : value gs ≤ X)
    (cert : ∀ g ∈ gs, X^D ≤ g.p^(3*D)*X^g.f.loss) :
    Valid D (pack gs) := by
  constructor
  · apply (Nat.pow_le_pow_iff_right hx).mp
    rw [Nat.pow_add]
    exact Nat.le_trans (power_join X D gs cert)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _))
  · intro h f hf
    obtain ⟨g,mem,eq⟩ := List.mem_map.mp hf
    subst f
    have cm := count_cap (pack gs) g.f (List.mem_map_of_mem mem)
    by_cases e : g.f.mult ≤ 3
    · exact e
    · have a := exclusive gs g mem (by omega)
      rw [show g.f.mult = 4 by omega] at a
      exact False.elim (fourth_free n _ lo hi _ a)

#print axioms valid_of_powers

private theorem least_witness (P : Nat → Prop) (t : Nat) (h : P t) :
    ∃ L ≤ t, P L ∧ ∀ j < L, ¬ P j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ j < t, P j
    · obtain ⟨j,hj,pj⟩ := e
      obtain ⟨L,hl,a,b⟩ := ih j hj pj
      exact ⟨L, by omega, a, b⟩
    · exact ⟨t, Nat.le_refl _, h, fun j hj hj' => e ⟨j,hj,hj'⟩⟩

/-- There is always an integer loss rounded up to the next multiple
of 1/D. The minimality condition certifies an error of less than one
unit, and the test for positive loss is the exact sieve cutoff. -/
theorem rounded_loss (X D p : Nat) (hp : 0 < p) (hd : 0 < D) :
    ∃ L ≤ D, X^D ≤ p^(3*D)*X^L ∧
      (∀ j < L, p^(3*D)*X^j < X^D) ∧ (0 < L ↔ p^3 < X) := by
  have a : 1 ≤ p^(3*D) := Nat.pow_pos hp
  have bound : X^D ≤ p^(3*D)*X^D := by
    simpa using Nat.mul_le_mul_right (X^D) a
  obtain ⟨L,hl,c,d⟩ := least_witness (fun j => X^D ≤ p^(3*D)*X^j) D bound
  refine ⟨L, hl, c, fun j hj => Nat.lt_of_not_ge (d j hj), ?_⟩
  constructor
  · intro pos
    have e := Nat.lt_of_not_ge (d 0 pos)
    rw [Nat.pow_zero, Nat.mul_one, Nat.pow_mul] at e
    exact (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hd)).mp e
  · intro lower
    by_cases z : L = 0
    · rw [z, Nat.pow_zero, Nat.mul_one, Nat.pow_mul] at c
      exact False.elim (Nat.not_lt_of_ge c (Nat.pow_lt_pow_left lower (Nat.ne_of_gt hd)))
    · omega

#print axioms rounded_loss

end Richert
