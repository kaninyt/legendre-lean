import PrimeSupply

/-!
Count the prime slots by horizontal layers. A prime with capacity c
occurs in the first min(c,J) layers of a sum cut off at J.
The per-layer prime count estimates are explicit hypotheses.
-/
namespace PrimeLayers
open Replication

def eligibleCount (n G j : Nat) (ps : List Nat) :=
  (ps.filter fun p => decide (j*(p*G) ≤ 2*n)).length

def harm : Nat → Nat
  | 0 => 0
  | j+1 => harm j + 999700/(j+1)

def layerSum (n G : Nat) (ps : List Nat) : Nat → Nat
  | 0 => 0
  | j+1 => layerSum n G ps j + eligibleCount n G (j+1) ps

private theorem add_layer {n G j : Nat} (hg : 3 ≤ G)
    (ps : List Nat) (ok : ∀ p ∈ ps, Prime p) :
    (ps.map fun p => min j (2*n/(p*G))).sum + eligibleCount n G (j+1) ps =
    (ps.map fun p => min (j+1) (2*n/(p*G))).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := ih (fun q a => ok q (by simp [a]))
    have hp := (ok p (by simp)).1
    have pos := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < G)
    have iff : j+1 ≤ 2*n/(p*G) ↔ (j+1)*(p*G) ≤ 2*n := Nat.le_div_iff_mul_le pos
    simp only [List.map_cons, List.sum_cons, eligibleCount] at h ⊢
    by_cases e : (j+1)*(p*G) ≤ 2*n
    · rw [List.filter_cons_of_pos (by exact decide_eq_true e), List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simp [e])]
      omega

theorem count_layers {n G : Nat} (hg : 3 ≤ G)
    (ps : List Nat) (ok : ∀ p ∈ ps, Prime p) (J : Nat) :
    layerSum n G ps J = (ps.map fun p => min J (2*n/(p*G))).sum := by
  induction J with
  | zero =>
    clear ok
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons, List.sum_cons, Nat.zero_min, Nat.zero_add]; exact ih
  | succ j ih =>
    rw [layerSum, ih]
    exact add_layer hg ps ok

theorem sum_le_capacity {n G J : Nat} (hg : 3 ≤ G)
    (ps : List Nat) (ok : ∀ p ∈ ps, Prime p) :
    layerSum n G ps J ≤ PrimeSupply.capacity n G ps := by
  rw [count_layers hg ps ok]
  clear ok
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.min_le_right _ _) ih

/-- Sum integer lower estimates for each eligible count. The upper cut
on the smaller primes decreases with j. The excluded lower segment
is charged once per layer. -/
theorem layers {B G n J L : Nat} (hg : 3 ≤ G) (ps : List Nat)
    (ok : ∀ p ∈ ps, Prime p)
    (per : ∀ j, 1≤j → j≤J →
      (2*n*B)*(999700/j) ≤ (1000000*G)*(L*B*eligibleCount n G j ps + (n*n+2*n))) :
    (2*n*B)*(harm J) ≤
      (1000000*G)*(L*B*PrimeSupply.capacity n G ps + J*(n*n+2*n)) := by
  suffices tmp : (2*n*B)*(harm J) ≤
      (1000000*G)*(L*B*layerSum n G ps J + J*(n*n+2*n)) by
    exact Nat.le_trans tmp (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (sum_le_capacity hg ps ok)) _))
  induction J with
  | zero => simp [harm, layerSum]
  | succ j ih =>
    have lo := ih (fun u hu h => per u hu (Nat.le_succ_of_le h))
    have hi := per (j+1) (Nat.succ_pos _) (Nat.le_refl _)
    rw [harm, Nat.mul_add, layerSum, Nat.mul_add (L*B), Nat.succ_mul j,
      Nat.add_add_add_comm, Nat.mul_add (1000000*G)]
    exact Nat.add_le_add lo hi

#print axioms count_layers
#print axioms sum_le_capacity
#print axioms layers
end PrimeLayers
