import SparseBound
import SieveTail

/-!
A grid of disjoint closed intervals in one open quotient window.
The special endpoint is r + ceil(r^(9/20)), computed using natural powers.
-/
namespace PackGrid
open SparseBound

def first (n p : Nat) := n*n/p + 1

def starts (n p J w : Nat) := (List.range J).map fun i => first n p + i*w

/-- The full grid of J starts fits inside the quotient window.
The budget uses the entire step width even for the last start. -/
theorem pack {n p J w : Nat} {stop : Nat → Nat} (pos : 0 < p)
    (budget : J*w*p ≤ 2*n)
    (short : ∀ r ∈ starts n p J w, stop r < r+w) :
    (starts n p J w).length = J ∧ (starts n p J w).Pairwise (Apart stop) ∧
      ∀ r ∈ starts n p J w, Fits stop n p r := by
  refine ⟨by simp [starts],?_,?_⟩
  · unfold starts
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range)
    intro i j hi _ lt
    have a := short _ (List.mem_map_of_mem (f := fun i => first n p + i*w) hi)
    have b := Nat.mul_le_mul_right w (show i+1 ≤ j from lt)
    rw [Nat.succ_mul] at b
    apply Or.inl
    apply Nat.lt_of_lt_of_le a
    change first n p + i*w + w ≤ first n p + j*w
    omega
  · intro r hr
    have a := short r hr
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hr
    have b := Nat.mul_le_mul_right w (show i+1 ≤ J from List.mem_range.mp hi)
    rw [Nat.succ_mul] at b
    unfold first at eq
    have lo : n*n/p < r := by omega
    have hi' : stop r ≤ n*n/p + J*w := by omega
    have up := Nat.mul_le_mul_right p hi'
    rw [Nat.add_mul] at up
    have e := Nat.div_mul_le_self (n*n) p
    refine ⟨?_,?_⟩
    · rw [Nat.pow_two]
      exact (Nat.div_lt_iff_lt_mul pos).mp lo
    · rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

noncomputable def stop45 (r : Nat) := r + SieveTail.ceilRoot (r^9) 20

theorem width45 {r w : Nat} (step : 0 < w)
    (h : r^9 ≤ (w-1)^20) : stop45 r < r+w := by
  have le : SieveTail.ceilRoot (r^9) 20 ≤ w-1 := by
    by_cases e : w-1 < SieveTail.ceilRoot (r^9) 20
    · have := (SieveTail.root_spec (r^9) 20 (by decide)).2 (w-1) e
      omega
    · omega
  unfold stop45
  omega

theorem pack45 {n p J w : Nat} (pos : 0 < p) (step : 0 < w)
    (budget : J*w*p ≤ 2*n)
    (cap : ∀ r ∈ starts n p J w, r^9 ≤ (w-1)^20) :
    (starts n p J w).length = J ∧ (starts n p J w).Pairwise (Apart stop45) ∧
      ∀ r ∈ starts n p J w, Fits stop45 n p r :=
  pack pos budget (fun r hr => width45 step (cap r hr))

/-- It suffices to check a single width inequality at an upper bound
for the final start, independently of the number of grid points. -/
theorem grid45 {n p J w : Nat} (pos : 0 < p) (step : 0 < w)
    (budget : J*w*p ≤ 2*n)
    (cap : (n*n/p + J*w)^9 ≤ (w-1)^20) :
    (starts n p J w).length = J ∧ (starts n p J w).Pairwise (Apart stop45) ∧
      ∀ r ∈ starts n p J w, Fits stop45 n p r := by
  apply pack45 pos step budget
  intro r hr
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hr
  have b := Nat.mul_le_mul_right w (show i+1 ≤ J from List.mem_range.mp hi)
  rw [Nat.succ_mul] at b
  unfold first at eq
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : r ≤ n*n/p + J*w) 9) cap

#print axioms grid45
#print axioms pack
#print axioms width45
#print axioms pack45
end PackGrid
