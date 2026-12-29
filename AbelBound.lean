import Std

/-!
Finite Abel summation with a one-sided discrepancy.

A block carries a mass, its comparison mass and its grid position.
A single error E for all prefixes costs at most E times the initial
weight cap. The masses and E can be rational by clearing a common
denominator. The weight scale is independent of this denominator.

For the two functions in WEIGHTS.md §4 and a clipped linear weight we prove
monotonicity, left endpoint caps and bounds on a rational grid. At finitely
many rational grid points one may choose a common multiple of the weight
denominators for an exact evaluation. At other scales the weights here
are rounded down. Passing to an integral is a separate analytic step.
-/
namespace AbelBound

structure Block where
  actual : Nat
  refMass : Nat
  pos : Nat

def Prefix (xs : List Block) (E : Nat) : Prop :=
  ∀ k : Nat, ((xs.take k).map Block.actual).sum ≤
    ((xs.take k).map Block.refMass).sum + E

def Below (w : Nat → Nat) : Nat → List Block → Prop
  | _, [] => True
  | cap, b :: xs => w b.pos ≤ cap ∧ Below w (w b.pos) xs

def total (mass : Block → Nat) (w : Nat → Nat) (xs : List Block) : Nat :=
  (xs.map fun b => mass b * w b.pos).sum

/-- No error is accumulated over the number of blocks. -/
theorem weighted {xs : List Block} {E W : Nat} {w : Nat → Nat}
    (h : Prefix xs E) (hw : Below w W xs) :
    total Block.actual w xs ≤ total Block.refMass w xs + E*W := by
  induction xs generalizing E W with
  | nil => simp [total]
  | cons b xs ih =>
    have h1 : b.actual ≤ b.refMass + E := by
      simpa using h 1
    have ht : Prefix xs (b.refMass + E - b.actual) := by
      intro k
      have e := h (k+1)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at e
      omega
    obtain ⟨le,dec⟩ := hw
    have tail := ih ht dec
    have adj := congrArg (fun m => m * w b.pos) (Nat.sub_add_cancel h1)
    simp only [Nat.add_mul] at adj
    have cap := Nat.mul_le_mul_left E le
    change b.actual * w b.pos + total Block.actual w xs ≤
      b.refMass * w b.pos + total Block.refMass w xs + E*W
    omega

/-- x/m in [1/8,1/3] with positive common denominator m. -/
def Valid (m x : Nat) : Prop := 0 < m ∧ m ≤ 8*x ∧ 3*x ≤ m

def linear (m s x : Nat) := s * (m-3*x) / m

def ratio (m s x : Nat) := s * 24 * (m-3*x) / (11*m-24*x)

private theorem denom {m x : Nat} (h : Valid m x) :
    11*m-24*x = 3*m + 8*(m-3*x) := by
  unfold Valid at h
  omega

/-- Monotonicity of (1-3u)/(11/24-u) before rounding. -/
theorem cross {m x y : Nat} (hx : Valid m x) (hy : Valid m y) (h : x ≤ y) :
    (m-3*y)*(11*m-24*x) ≤ (m-3*x)*(11*m-24*y) := by
  rw [denom hx, denom hy, Nat.mul_add, Nat.mul_add]
  have a := Nat.mul_le_mul_right (3*m) (show m-3*y ≤ m-3*x by omega)
  exact Nat.add_le_add a (Nat.le_of_eq (by ac_rfl))

private theorem div_compare {a b c d : Nat} (hc : 0 < c) (hd : 0 < d)
    (h : a*d ≤ b*c) : a/c ≤ b/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self a c)) h

theorem linear_mono (m s : Nat) {x y : Nat} (h : x ≤ y) :
    linear m s y ≤ linear m s x :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega : m-3*y ≤ m-3*x))

theorem ratio_mono {m x y : Nat} (s : Nat) (hx : Valid m x)
    (hy : Valid m y) (h : x ≤ y) : ratio m s y ≤ ratio m s x := by
  have e := Nat.mul_le_mul_left (s*24) (cross hx hy h)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at e
  unfold Valid at hx hy
  exact div_compare (by omega) (by omega) e

/-- The two left endpoint caps are 5/8 and 15/8. -/
theorem caps {m x : Nat} (t : Nat) (hx : Valid m x) :
    linear m (8*t) x ≤ 5*t ∧ ratio m (8*t) x ≤ 15*t := by
  unfold Valid at hx
  constructor
  · apply (Nat.div_le_iff_le_mul_add_pred hx.1).mpr
    have a := Nat.mul_le_mul_left t (show 8*(m-3*x) ≤ 5*m by omega)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm t 8, Nat.mul_comm t 5, Nat.mul_comm (5*t) m] at a
    omega
  · apply (Nat.div_le_iff_le_mul_add_pred (show 0 < 11*m-24*x by omega)).mpr
    have a := Nat.mul_le_mul_left t (show 8*24*(m-3*x) ≤ 15*(11*m-24*x) by omega)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm t 8,
      Nat.mul_comm t 15, Nat.mul_comm (15*t) (11*m-24*x)] at a
    omega

def Grid (m : Nat) : Nat → List Block → Prop
  | _, [] => True
  | start, b :: xs => start ≤ b.pos ∧ Valid m b.pos ∧ Grid m b.pos xs

/-- The third weight has numerator min(3m,8(m-3x)) over denominator 8m. -/
def clippedNum (m x : Nat) := min (3*m) (8*(m-3*x))

theorem clipped_mono (m : Nat) {x y : Nat} (h : x ≤ y) :
    clippedNum m y ≤ clippedNum m x := by
  unfold clippedNum
  omega

/-- With s=(11m-24x)/(3m), this encodes s ≥ 2 and 1-3x/m=3(s-1)/8. -/
theorem upper_branch {m x : Nat} (h : 24*x ≤ 5*m) :
    2*(3*m) ≤ 11*m-24*x ∧ 8*(m-3*x) = (11*m-24*x)-3*m ∧
      clippedNum m x = 3*m := by
  unfold clippedNum
  omega

/-- With F/(3m) at least s-1 this gives the 3/8 cap on the upper branch.
The analytic estimate exp(s-2) ≥ s-1 is external. -/
theorem upper_cap {m x F : Nat} (h : 24*x ≤ 5*m) (bound : 8*m-24*x ≤ F) :
    8*(m-3*x)*(3*m) ≤ 3*m*F := by
  rw [Nat.mul_comm _ (3*m)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- For s ≥ 2 use F/(3m) ≥ s-1, and otherwise use F/(3m) ≥ 1.
For example F/(3m) can majorize exp(max(0,s-2)). -/
theorem clipped_error {m x F : Nat} (hf : 3*m ≤ F)
    (bound : 24*x ≤ 5*m → 8*m-24*x ≤ F) :
    8*(m-3*x)*(3*m) ≤ clippedNum m x * F := by
  by_cases h : 24*x ≤ 5*m
  · rw [(upper_branch h).2.2]
    exact upper_cap h (bound h)
  · have he : clippedNum m x = 8*(m-3*x) := by unfold clippedNum; omega
    rw [he]
    exact Nat.mul_le_mul_left _ hf

def clipped (m t x : Nat) := t * clippedNum m x / m

private theorem clipped_cap {m x : Nat} (t : Nat) (hx : Valid m x) :
    clipped m t x ≤ 3*t := by
  apply (Nat.div_le_iff_le_mul_add_pred hx.1).mpr
  have v : clippedNum m x ≤ 3*m := Nat.min_le_left _ _
  have a := Nat.mul_le_mul_left t v
  rw [← Nat.mul_assoc, Nat.mul_comm t 3, Nat.mul_comm (3*t) m] at a
  omega

def mixed (m t c j k x : Nat) :=
  c * linear m (8*t) x + j * ratio m (8*t) x + k * clipped m t x

private theorem mixed_mono {m x y : Nat} (t c j k : Nat) (hx : Valid m x)
    (hy : Valid m y) (h : x ≤ y) : mixed m t c j k y ≤ mixed m t c j k x := by
  have z : clipped m t y ≤ clipped m t x :=
    Nat.div_le_div_right (Nat.mul_le_mul_left t (clipped_mono m h))
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left c (linear_mono m (8*t) h))
    (Nat.mul_le_mul_left j (ratio_mono (8*t) hx hy h))) (Nat.mul_le_mul_left k z)

private theorem from_grid {m x : Nat} {xs : List Block} (t c j k : Nat)
    (hx : Valid m x) (hg : Grid m x xs) :
    Below (mixed m t c j k) (mixed m t c j k x) xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons b xs ih =>
    obtain ⟨le,valid,rest⟩ := hg
    exact ⟨mixed_mono t c j k hx valid le, ih valid rest⟩

/-- The three unit vectors give individual bounds for the linear, fractional
and clipped weights at scale 8*t. Arbitrary nonnegative integer coefficients
incur the corresponding combined error. -/
theorem sieve_weights {m E : Nat} {xs : List Block} (t c j k : Nat)
    (h : Prefix xs E) (hg : Grid m 0 xs) :
    total Block.actual (mixed m t c j k) xs ≤
      total Block.refMass (mixed m t c j k) xs + E*(c*(5*t) + j*(15*t) + k*(3*t)) := by
  apply weighted h
  cases xs with
  | nil => trivial
  | cons b xs =>
    obtain ⟨_,hx,rest⟩ := hg
    have v := caps t hx
    exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left c v.1)
      (Nat.mul_le_mul_left j v.2)) (Nat.mul_le_mul_left k (clipped_cap t hx)),
      from_grid t c j k hx rest⟩

#print axioms weighted
#print axioms cross
#print axioms linear_mono
#print axioms ratio_mono
#print axioms caps
#print axioms clipped_mono
#print axioms upper_branch
#print axioms upper_cap
#print axioms clipped_error
#print axioms sieve_weights
end AbelBound
