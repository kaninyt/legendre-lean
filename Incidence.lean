import CubicTail
import Richert

/-!
Bound the total number of repeated prime factors carrying positive loss
by counting pairs (x, p) with p² ∣ x over the ambient interval.
-/

namespace Incidence
open Richert SieveTail
open Replication (Prime)

private def acc (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => acc f a k + f (a+k)

private theorem remove_one (f : Nat → Nat) (a k x : Nat) :
    acc (fun p => if p = x then 0 else f p) a k +
      (if a ≤ x ∧ x < a+k then f x else 0) = acc f a k := by
  induction k with
  | zero => rw [if_neg (by omega), Nat.add_zero]; rfl
  | succ k ih =>
    simp only [acc]
    by_cases e : a+k = x
    · subst x
      rw [if_pos rfl, if_pos (by omega), Nat.add_zero]
      rw [if_neg (by omega), Nat.add_zero] at ih
      rw [ih]
    · rw [if_neg e]
      split at ih <;> split <;> omega

private theorem dominate {α : Type} (xs : List α) (idx wt : α → Nat) (a k : Nat)
    (f : Nat → Nat) (uniq : (xs.map idx).Nodup)
    (covered : ∀ x ∈ xs, 0 < wt x → a ≤ idx x ∧ idx x < a+k ∧ wt x ≤ f (idx x)) :
    (xs.map wt).sum ≤ acc f a k := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp uniq
    have b := ih (fun p => if p = idx x then 0 else f p) rest (by
      intro y hy pos
      have e : idx y ≠ idx x := fun g => absent (List.mem_map.mpr ⟨y,hy,g⟩)
      simp only [if_neg e]
      exact covered y (by simp [hy]) pos)
    rw [List.map_cons, List.sum_cons, Nat.add_comm, ← remove_one f a k (idx x)]
    apply Nat.add_le_add b
    by_cases h : 0 < wt x
    · obtain ⟨u,v,w⟩ := covered x (by simp) h
      rwa [if_pos ⟨u,v⟩]
    · omega

theorem square_dvd {gs : List Group} {g : Group} (mem : g ∈ gs)
    (mult : 2 ≤ g.f.mult) : g.p * g.p ∣ value gs := by
  induction gs with
  | nil => simp at mem
  | cons u gs ih =>
    rw [value]
    rcases List.mem_cons.mp mem with eq|tail
    · subst u
      rw [← Nat.pow_two]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow g.p mult) _
    · exact Nat.dvd_mul_left_of_dvd (ih tail) _

private noncomputable def mark (x p : Nat) : Nat := by
  classical
  exact if Prime p ∧ p*p ∣ x then 1 else 0

private theorem column (N H p : Nat) (bs : List (List Group))
    (uniq : (bs.map value).Nodup)
    (inRange : ∀ gs ∈ bs, N < value gs ∧ value gs ≤ N+H) :
    (bs.map (fun gs => mark (value gs) p)).sum ≤ term N H p := by
  classical
  have e : acc (fun x => mark x p) (N+1) H = term N H p := by
    unfold term
    split
    · rename_i hp
      have hp' : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
      rw [multiples_eq _ _ _ (Nat.mul_pos hp' hp')]
      clear inRange
      induction H with
      | zero => rfl
      | succ H ih =>
        rw [acc, tally, ih, show N+1+H = N+H+1 by omega]
        simp [mark,hp]
    · rename_i hp
      clear inRange
      induction H with
      | zero => rfl
      | succ H ih => rw [acc, ih]; simp [mark,hp]
  rw [← e]
  apply dominate bs value _ _ _ _ uniq
  intro gs hgs _
  obtain ⟨lo,hi⟩ := inRange gs hgs
  exact ⟨by omega, by omega, Nat.le_refl _⟩

private theorem rectangle (N H a k : Nat) (bs : List (List Group))
    (uniq : (bs.map value).Nodup)
    (inRange : ∀ gs ∈ bs, N < value gs ∧ value gs ≤ N+H) :
    (bs.map (fun gs => acc (mark (value gs)) a k)).sum ≤ mass N H a k := by
  induction k with
  | zero =>
    clear uniq inRange
    induction bs with
    | nil => simp [mass]
    | cons gs bs ih => simpa [acc, mass] using ih
  | succ k ih =>
    have b := column N H (a+k) bs uniq inRange
    rw [mass]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add ih b)
    clear b ih uniq inRange
    induction bs with
    | nil => rfl
    | cons gs bs ih =>
      simp only [List.map_cons, List.sum_cons, acc] at ih ⊢
      rw [ih]; omega

/-- Groups carrying positive loss are restricted to the cubic sieve range. -/
def Eligible (X : Nat) (gs : List Group) : Prop :=
  (gs.map Group.p).Nodup ∧
  ∀ g ∈ gs, Prime g.p ∧ X ≤ g.p^8 ∧ (0 < g.f.loss → g.p^3 < X)

private theorem row (X : Nat) (gs : List Group) (ok : Eligible X gs) :
    hits (pack gs) ≤ acc (mark (value gs)) (left X) (CubicTail.right X - left X) := by
  unfold hits pack
  rw [List.map_map]
  apply dominate gs Group.p _ _ _ _ ok.1
  intro g hg pos
  obtain ⟨hp,lo,hi⟩ := ok.2 g hg
  simp only [Function.comp_apply, hit] at pos ⊢
  split at pos
  · rename_i h
    obtain ⟨u,v⟩ := (CubicTail.cutoffs X g.p).mpr ⟨lo,hi h.2⟩
    refine ⟨u,by omega,?_⟩
    rw [if_pos h, mark, if_pos ⟨hp,square_dvd hg h.1⟩]
    exact Nat.le_refl 1
  · omega

/-- Distinct integer rows and distinct prime bases within each row give
an injection of the repeated factors into the ambient square incidences. -/
theorem repeats_le {N H : Nat} (bs : List (List Group))
    (uniq : (bs.map value).Nodup)
    (inRange : ∀ gs ∈ bs, N < value gs ∧ value gs ≤ N+H)
    (ok : ∀ gs ∈ bs, Eligible (N+H) gs) :
    repeats (bs.map pack) ≤ CubicTail.errorSum N H := by
  apply Nat.le_trans _ (rectangle N H (left (N+H)) (CubicTail.right (N+H) - left (N+H))
    bs uniq inRange)
  clear uniq inRange
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons gs bs ih =>
    exact Nat.add_le_add (row _ gs (ok gs (by simp)))
      (ih (fun v hv => ok v (by simp [hv])))

theorem square_bound {n : Nat} (hn : 10^31 ≤ n^2) (bs : List (List Group))
    (uniq : (bs.map value).Nodup)
    (inRange : ∀ gs ∈ bs, n*n < value gs ∧ value gs ≤ n*n+(2*n-1))
    (ok : ∀ gs ∈ bs, Eligible (n*n+(2*n-1)) gs) :
    (1000 * repeats (bs.map pack))^4 ≤ 211^4 * (2*n-1)^3 :=
  Nat.le_trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 1000 (repeats_le bs uniq inRange ok)) 4)
    (CubicTail.square_estimate hn)

#print axioms square_dvd
#print axioms repeats_le
#print axioms square_bound

end Incidence
