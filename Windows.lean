import Std

/-!
Empty windows on a board of length 2n with m marks on one parity class.
Reflect the board if necessary so that the allowed positions are odd.
Write the unmarked run lengths as 2a, 2b₁-1, ..., 2bₘ-1. A mark separates
consecutive runs. For h ≥ 1, a run of length L contributes (L+1-h)₊ windows.
All subtractions below are truncated subtraction in ℕ.
-/
namespace Windows

def Valid (n m a : Nat) (bs : List Nat) : Prop :=
  a + bs.sum = n ∧ bs.length = m ∧ ∀ u ∈ bs, 0 < u

def empty (a : Nat) (bs : List Nat) (h : Nat) : Nat :=
  (2*a+1-h) + (bs.map fun u => 2*u-h).sum

def bound (n m h : Nat) : Nat :=
  (n - (m+1)*(h/2)) + (n+1 - (m+1)*((h+1)/2))

def tailSum (t : Nat) (xs : List Nat) := (xs.map fun u => u-t).sum

private theorem split_even (bs : List Nat) (h : Nat) :
    (bs.map fun u => 2*u-h).sum =
      tailSum (h/2) bs + tailSum ((h+1)/2) bs := by
  induction bs with
  | nil => simp [tailSum]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [tailSum, List.map_cons, List.sum_cons]
    omega

theorem split (a h : Nat) (bs : List Nat) :
    empty a bs h =
      tailSum (h/2) (a::bs) + tailSum ((h+1)/2) ((a+1)::bs) := by
  rw [empty, split_even]
  simp only [tailSum, List.map_cons, List.sum_cons]
  omega

theorem excess_lower (xs : List Nat) (t : Nat) :
    xs.sum - xs.length*t ≤ tailSum t xs := by
  induction xs with
  | nil => simp [tailSum]
  | cons b xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    simp only [tailSum, List.map_cons, List.sum_cons] at *
    omega

theorem lower {a n m : Nat} {bs : List Nat} (ok : Valid n m a bs) (h : Nat) :
    bound n m h ≤ empty a bs h := by
  obtain ⟨hs, hl, _⟩ := ok
  rw [split]
  have h₁ := excess_lower (a::bs) (h/2)
  have h₂ := excess_lower ((a+1)::bs) ((h+1)/2)
  simp only [List.sum_cons, List.length_cons, hl, hs] at h₁ h₂
  rw [show a+1+bs.sum = n+1 by omega] at h₂
  exact Nat.add_le_add h₁ h₂

private theorem excess_exact (xs : List Nat) (t q : Nat)
    (reg : ∀ u ∈ xs, q ≤ u ∧ u ≤ q+1) :
    tailSum t xs = xs.sum - xs.length*t := by
  by_cases h : t ≤ q
  · have eq : tailSum t xs + xs.length*t = xs.sum := by
      induction xs with
      | nil => simp [tailSum]
      | cons x xs ih =>
        have hx := (reg x (by simp)).1
        have ih' := ih (fun u hu => reg u (List.mem_cons_of_mem x hu))
        simp only [tailSum, List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at *
        omega
    omega
  · have eq : tailSum t xs = 0 ∧ xs.sum ≤ xs.length*t := by
      induction xs with
      | nil => simp [tailSum]
      | cons x xs ih =>
        have hx := (reg x (by simp)).2
        have ih' := ih (fun u hu => reg u (List.mem_cons_of_mem x hu))
        simp only [tailSum, List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at *
        omega
    omega

theorem balanced_attains {a n m : Nat} {bs : List Nat} (ok : Valid n m a bs)
    (reg : ∀ u ∈ bs, a ≤ u ∧ u ≤ a+1) (h : Nat) :
    empty a bs h = bound n m h := by
  obtain ⟨hs,hl,_⟩ := ok
  have h₁ : ∀ u ∈ (a::bs), a ≤ u ∧ u ≤ a+1 := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · omega
    · exact reg u hu
  have h₂ : ∀ u ∈ ((a+1)::bs), a ≤ u ∧ u ≤ a+1 := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · omega
    · exact reg u hu
  rw [split, excess_exact _ _ a h₁, excess_exact _ _ a h₂]
  simp only [List.length_cons, List.sum_cons, hl, hs, show a+1+bs.sum = n+1 by omega, bound]

private theorem app_sum (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons u us ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem rep_sum (k x : Nat) : (List.replicate k x).sum = k*x := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- A single placement minimizes the number of empty windows at every
positive width simultaneously, among placements subject only to parity. -/
theorem simultaneous (n m : Nat) (hm : m ≤ n) :
    ∃ a bs, Valid n m a bs ∧ ∀ h : Nat, empty a bs h = bound n m h := by
  let q := n/(m+1)
  let r := n%(m+1)
  have hr : r ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have div : r + (m+1)*q = n := Nat.mod_add_div n (m+1)
  let bs := List.replicate r (q+1) ++ List.replicate (m-r) q
  have mem (u : Nat) (hu : u ∈ bs) : u = q+1 ∨ (u = q ∧ 0 < m-r) := by
    rcases List.mem_append.mp hu with h | h
    · exact Or.inl (List.mem_replicate.mp h).2
    · obtain ⟨z,e⟩ := List.mem_replicate.mp h
      exact Or.inr ⟨e, by omega⟩
  have ok : Valid n m q bs := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [bs, app_sum, rep_sum, Nat.mul_succ]
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right q hr
      rw [Nat.succ_mul] at div
      omega
    · simp only [bs, List.length_append, List.length_replicate]
      omega
    · intro u hu
      have he := mem u hu
      by_cases z : q = 0
      · rw [z, Nat.mul_zero] at div
        omega
      · rcases he with h|⟨h,_⟩
        · rw [h]; exact Nat.succ_pos _
        · rw [h]; exact Nat.pos_of_ne_zero z
  refine ⟨q, bs, ok, balanced_attains ok ?_⟩
  intro u hu
  have := mem u hu
  omega

#print axioms lower
#print axioms simultaneous


/-! A simultaneous obstruction at the two widths 2q and 2q+2.
The integer x tracks the residue of the first mark in reading order. -/

def Avoid3 (x : Nat) : List Nat → Prop
  | [] => True
  | b :: bs => x % 3 ≠ 0 ∧ Avoid3 (x+2*b) bs

def penalty (q z : Nat) : Nat := (2*q-z) + (z-(2*q+2))

def cost (q : Nat) (bs : List Nat) := (bs.map fun b => penalty q (2*b)).sum

private theorem step (q x b : Nat) (hq : q%3 = 1)
    (hx : x%3 ≠ 0) (hy : (x+2*b)%3 ≠ 0) :
    4*b + 2*(x%3) ≤ 4*q+2 + 2*((x+2*b)%3) + 3*penalty q (2*b) ∧
    4*q+2 + 2*((x+2*b)%3) ≤ 4*b + 2*(x%3) + 3*penalty q (2*b) := by
  unfold penalty
  by_cases e : b = q
  · subst b; omega
  by_cases f : b = q+1
  · subst b; omega
  omega

private theorem drift {q : Nat} (hq : q%3 = 1) (x : Nat) (bs : List Nat)
    (hn : bs ≠ []) (safe : Avoid3 x bs) :
    4*bs.sum + 2*(x%3) ≤ bs.length*(4*q+2) + 3*cost q bs + 6 ∧
    bs.length*(4*q+2) ≤ 4*bs.sum + 2*(x%3) + 3*cost q bs := by
  induction bs generalizing x with
  | nil => contradiction
  | cons b bs ih =>
    rw [Avoid3] at safe
    obtain ⟨hx,hs⟩ := safe
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul bs.length, cost, List.map_cons]
    by_cases h : bs = []
    · subst bs
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_mul, penalty]
      omega
    · have hy : (x+2*b)%3 ≠ 0 := by
        cases bs with
        | nil => contradiction
        | cons u us => exact (show _ ∧ _ from hs).1
      have hd := ih (x+2*b) h hs
      unfold cost at hd
      have hh := step q x b hq hx hy
      omega

private theorem accounting (q : Nat) (bs : List Nat) :
    (bs.map fun u => 2*u-2*q).sum +
    (bs.map fun u => 2*u-(2*q+2)).sum + 2*(bs.length*q) =
    2*bs.sum + cost q bs := by
  induction bs with
  | nil => simp [cost]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, cost, penalty] at *
    omega

/-- The excess over the parity benchmark equals a sum of local defects. -/
theorem cost_formula {n m a q r : Nat} {bs : List Nat}
    (ok : Valid n m a bs) (div : n = (m+1)*q+r) :
    empty a bs (2*q) + empty a bs (2*q+2) =
      2*r+1 + penalty q (2*a+1) + cost q bs := by
  obtain ⟨hs,hl,_⟩ := ok
  have hc := accounting q bs
  rw [hl] at hc
  rw [Nat.succ_mul] at div
  unfold empty
  have e : penalty q (2*a+1) = (2*q-(2*a+1)) + (2*a+1-(2*q+2)) := rfl
  omega

/-- For q ≡ 1 mod 3 a biased remainder forces extra empty windows.
The conclusion is written without division or signed subtraction. -/
theorem mod3_sharp {n m a q r : Nat} {bs : List Nat}
    (ok : Valid n m a bs) (div : n = (m+1)*q+r) (hq : q%3 = 1)
    (x : Nat) (safe : Avoid3 x bs) :
    let W := empty a bs (2*q) + empty a bs (2*q+2)
    2*r + 2*m ≤ 3*W + 2 ∧ 10*r ≤ 2*m + 3*W + 2 := by
  have f := cost_formula ok div
  obtain ⟨hs,hl,_⟩ := ok
  rw [Nat.succ_mul] at div
  have pair : 4*bs.sum ≤ m*(4*q+2) + 3*cost q bs + 4 ∧
      m*(4*q+2) ≤ 4*bs.sum + 3*cost q bs + 4 := by
    by_cases e : bs = []
    · subst bs; simp at hl; subst m; simp
    · have hd := drift hq x bs e safe
      rw [hl] at hd
      have hx : x%3 ≠ 0 := by
        cases bs with
        | nil => contradiction
        | cons u us => exact (show _ ∧ _ from safe).1
      omega
  rw [Nat.mul_add, Nat.mul_left_comm m 4 q, Nat.mul_comm m 2] at pair
  have ha : 4*a ≤ 4*q + 3*penalty q (2*a+1) + 1 ∧
            4*q ≤ 4*a + 3*penalty q (2*a+1) + 1 := by unfold penalty; omega
  dsimp only
  omega

theorem mod3_gain {n m a q r : Nat} {bs : List Nat}
    (ok : Valid n m a bs) (div : n = (m+1)*q+r) (hq : q%3 = 1)
    (x : Nat) (safe : Avoid3 x bs) :
    let W := empty a bs (2*q) + empty a bs (2*q+2)
    2*r + m ≤ 2*W ∧ 6*r ≤ m + 2*W := by
  have h := mod3_sharp ok div hq x safe
  have f := cost_formula ok div
  dsimp only at h ⊢
  omega

#print axioms cost_formula
#print axioms mod3_sharp
#print axioms mod3_gain

/-! Both directions of the inequality in mod3_sharp attain equality for
infinitely many parameter values. These are abstract placements. -/

def rising : Nat → List Nat
  | 0 => [2,1,2,2]
  | t+1 => 3 :: 2 :: 1 :: rising t

def falling : Nat → List Nat
  | 0 => [4,5,4,4]
  | t+1 => 3 :: 4 :: 5 :: falling t

private theorem rise_data (t : Nat) :
    (rising t).sum = 6*t+7 ∧ (rising t).length = 3*t+4 ∧
    (∀ u ∈ rising t, 0 < u) ∧ cost 1 (rising t) = 2*t ∧
    ∀ x, x%3 = 1 → Avoid3 x (rising t) := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, by decide, rfl, ?_⟩
    intro x hx
    simp only [rising, Avoid3]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  | succ t ih =>
    obtain ⟨hs,hl,hp,hc,ha⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [rising, List.sum_cons, hs]; omega
    · simp only [rising, List.length_cons, hl]; omega
    · simp [rising]
      exact hp
    · simp only [rising, cost, List.map_cons, List.sum_cons, penalty] at hc ⊢
      omega
    · intro x hx
      simp only [rising, Avoid3]
      refine ⟨by omega, by omega, by omega, ha _ (by omega)⟩

private theorem fall_data (t : Nat) :
    (falling t).sum = 12*t+17 ∧ (falling t).length = 3*t+4 ∧
    (∀ u ∈ falling t, 0 < u) ∧ cost 4 (falling t) = 2*t ∧
    ∀ x, x%3 = 2 → Avoid3 x (falling t) := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, by decide, rfl, ?_⟩
    intro x hx
    simp only [falling, Avoid3]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  | succ t ih =>
    obtain ⟨hs,hl,hp,hc,ha⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [falling, List.sum_cons, hs]; omega
    · simp only [falling, List.length_cons, hl]; omega
    · simp [falling]
      exact hp
    · simp only [falling, cost, List.map_cons, List.sum_cons, penalty] at hc ⊢
      omega
    · intro x hx
      simp only [falling, Avoid3]
      refine ⟨by omega, by omega, by omega, ha _ (by omega)⟩

/-- With n = 6t+9 and m = 3t+4, the minimum of W is exactly 8t+10. -/
theorem rise_minimum (t : Nat) :
    (∀ a bs x, Valid (6*t+9) (3*t+4) a bs → Avoid3 x bs →
      8*t+10 ≤ empty a bs 2 + empty a bs 4) ∧
    Valid (6*t+9) (3*t+4) 2 (rising t) ∧ Avoid3 1 (rising t) ∧
      empty 2 (rising t) 2 + empty 2 (rising t) 4 = 8*t+10 := by
  have div : 6*t+9 = (3*t+4+1)*1 + (3*t+4) := by omega
  obtain ⟨hs,hl,hp,hc,ha⟩ := rise_data t
  have ok : Valid (6*t+9) (3*t+4) 2 (rising t) := ⟨by omega, hl, hp⟩
  refine ⟨?_, ok, ha 1 rfl, ?_⟩
  · intro a bs x hv hx
    have h := (mod3_sharp hv div rfl x hx).2
    change 10*(3*t+4) ≤ 2*(3*t+4) + 3*(empty a bs 2 + empty a bs 4) + 2 at h
    omega
  · change empty _ _ (2*1) + empty _ _ (2*1+2) = _
    rw [cost_formula ok div, hc]
    unfold penalty
    omega

/-- With n = 12t+20 and m = 3t+4, the minimum of W is exactly 2t+2. -/
theorem fall_minimum (t : Nat) :
    (∀ a bs x, Valid (12*t+20) (3*t+4) a bs → Avoid3 x bs →
      2*t+2 ≤ empty a bs 8 + empty a bs 10) ∧
    Valid (12*t+20) (3*t+4) 3 (falling t) ∧ Avoid3 2 (falling t) ∧
      empty 3 (falling t) 8 + empty 3 (falling t) 10 = 2*t+2 := by
  have div : 12*t+20 = (3*t+4+1)*4 + 0 := by omega
  obtain ⟨hs,hl,hp,hc,ha⟩ := fall_data t
  have ok : Valid (12*t+20) (3*t+4) 3 (falling t) := ⟨by omega, hl, hp⟩
  refine ⟨?_, ok, ha 2 rfl, ?_⟩
  · intro a bs x hv hx
    have h := (mod3_sharp hv div rfl x hx).1
    change 2*0 + 2*(3*t+4) ≤ 3*(empty a bs 8 + empty a bs 10) + 2 at h
    omega
  · change empty _ _ (2*4) + empty _ _ (2*4+2) = _
    rw [cost_formula ok div, hc]
    unfold penalty
    omega

#print axioms rise_minimum
#print axioms fall_minimum

/-! A board is a list of pairs of cells. 'true' means [mark, blank],
'false' means [blank, blank]. 'scan' closes the current blank run at
each mark, and the last run at the end of the board. -/

def encode : List Bool → Nat × List Nat
  | [] => (0, [])
  | false :: xs => ((encode xs).1 + 1, (encode xs).2)
  | true :: xs => (0, ((encode xs).1 + 1) :: (encode xs).2)

def marks : List Bool → Nat
  | [] => 0
  | false :: xs => marks xs
  | true :: xs => marks xs + 1

def Good (x : Nat) : List Bool → Prop
  | [] => True
  | false :: xs => Good (x+2) xs
  | true :: xs => x%3 ≠ 0 ∧ Good (x+2) xs

def scan (h s : Nat) : List Bool → Nat
  | [] => s+1-h
  | false :: xs => scan h (s+2) xs
  | true :: xs => (s+1-h) + scan h 1 xs

theorem encoded (xs : List Bool) :
    Valid xs.length (marks xs) (encode xs).1 (encode xs).2 := by
  induction xs with
  | nil => simp [Valid, encode, marks]
  | cons c xs ih =>
    obtain ⟨hs,hl,hp⟩ := ih
    cases c
    · exact ⟨by simp only [encode, List.length_cons]; omega, hl, hp⟩
    · simp only [Valid, marks, encode, List.length_cons, List.sum_cons]
      refine ⟨by omega, by omega, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with e | hu
      · omega
      · exact hp u hu

theorem allowed (x : Nat) (xs : List Bool) (ok : Good x xs) :
    Avoid3 (x + 2*(encode xs).1) (encode xs).2 := by
  induction xs generalizing x with
  | nil => trivial
  | cons c xs ih =>
    cases c
    · simp only [encode]
      rw [show x + 2*((encode xs).1+1) = x+2+2*(encode xs).1 by omega]
      exact ih _ ok
    · simp only [encode, Nat.mul_zero, Nat.add_zero, Avoid3]
      rw [Good] at ok
      rw [show x + 2*((encode xs).1+1) = x+2+2*(encode xs).1 by omega]
      exact ⟨ok.1, ih _ ok.2⟩

theorem scan_spec (h s : Nat) (xs : List Bool) :
    scan h s xs = (s+2*(encode xs).1+1-h) +
      ((encode xs).2.map fun u => 2*u-h).sum := by
  induction xs generalizing s with
  | nil => simp [scan, encode]
  | cons c xs ih =>
    cases c <;> simp only [scan, encode, ih, List.map_cons, List.sum_cons] <;> omega

theorem count_eq (h : Nat) (xs : List Bool) :
    scan h 0 xs = empty (encode xs).1 (encode xs).2 h := by
  simp only [scan_spec, Nat.zero_add, empty]

theorem board_lower (xs : List Bool) (h : Nat) :
    bound xs.length (marks xs) h ≤ scan h 0 xs := by
  rw [count_eq]
  exact lower (encoded xs) h

theorem board_gain (xs : List Bool) (x q r : Nat) (ok : Good x xs)
    (div : xs.length = (marks xs+1)*q+r) (hq : q%3 = 1) :
    let W := scan (2*q) 0 xs + scan (2*q+2) 0 xs
    2*r + 2*marks xs ≤ 3*W + 2 ∧ 10*r ≤ 2*marks xs + 3*W + 2 := by
  simp only [count_eq]
  exact mod3_sharp (encoded xs) div hq _ (allowed x xs ok)

/-- Positions 17, 19, 23 on the board 17 through 24. -/
example : let xs := [true, true, false, true]
          Good 17 xs ∧ marks xs = 3 ∧ scan 2 0 xs = 2 ∧ scan 4 0 xs = 0 := by
  simp [Good, marks, scan]

#print axioms board_lower
#print axioms board_gain

end Windows
