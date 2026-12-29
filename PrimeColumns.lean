import Richert
import AbelBound

/-!
Regroup the loss by prime base and apply finite Abel summation.
A block's position is the prime itself. The masses can be scaled by
any common denominator. No analytic estimate over the primes is built in.
-/
namespace PrimeColumns
open Richert AbelBound

def column (bs : List (List Group)) (p : Nat) : Nat :=
  (bs.flatten.map fun g => if g.p = p then g.f.loss else 0).sum

private theorem append_sum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

/-- The loss of the rows equals the sum over the concatenated factor groups. -/
theorem flatten_loss (bs : List (List Group)) :
    sumLoss (bs.map pack) = (bs.flatten.map fun g => g.f.loss).sum := by
  induction bs with
  | nil => rfl
  | cons gs bs ih =>
    change loss (pack gs) + sumLoss (bs.map pack) = _
    rw [ih, List.flatten_cons, List.map_append, append_sum]
    simp [loss, pack, Function.comp_def]

private theorem split_at (gs : List Group) (f : Group → Nat) (p : Nat) :
    (gs.map f).sum =
      (gs.map fun g => if g.p = p then f g else 0).sum +
      (gs.map fun g => if g.p = p then 0 else f g).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

private theorem cover_cost (gs : List Group) (f : Group → Nat) (xs : List Block)
    (le : ∀ g ∈ gs, f g ≤ g.f.loss)
    (hit : ∀ g ∈ gs, 0 < f g → ∃ b ∈ xs, b.pos = g.p) :
    (gs.map f).sum ≤ (xs.map fun b =>
      (gs.map fun g => if g.p = b.pos then g.f.loss else 0).sum).sum := by
  induction xs generalizing f with
  | nil =>
    have hz : gs.map f = gs.map (fun _ => (0:Nat)) := by
      apply List.map_congr_left
      intro g hg
      by_cases h : 0 < f g
      · have := hit g hg h
        simp at this
      · omega
    rw [hz]
    clear hit le hz
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih => simpa using ih
  | cons b xs ih =>
    let rest := fun g : Group => if g.p = b.pos then 0 else f g
    have h := ih rest (by
      intro g hg
      unfold rest
      split
      · exact Nat.zero_le _
      · exact le g hg) (by
      intro g hg pos
      unfold rest at pos
      split at pos
      · omega
      · rename_i ne
        obtain ⟨u,hu,eq⟩ := hit g hg pos
        rcases List.mem_cons.mp hu with rfl | mem
        · exact False.elim (ne eq.symm)
        · exact ⟨u,mem,eq⟩)
    rw [split_at gs f b.pos, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ h
    clear hit h ih rest
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ (ih (fun y hy => le y (by simp [hy])))
      split
      · exact le g (by simp)
      · omega

/-- The upper sieve counts rows divisible by p, with weight one each. -/
def sifted (bs : List (List Group)) (p : Nat) :=
  (bs.map fun gs => if p ∣ value gs then 1 else 0).sum

private theorem base_dvd {gs : List Group} {g : Group} (hg : g ∈ gs)
    (hm : 0 < g.f.mult) : g.p ∣ value gs := by
  induction gs with
  | nil => simp at hg
  | cons h gs ih =>
    rw [value]
    rcases List.mem_cons.mp hg with rfl | tail
    · apply Nat.dvd_mul_right_of_dvd
      simpa using Nat.pow_dvd_pow g.p (show 1 ≤ g.f.mult from hm)
    · exact Nat.dvd_mul_left_of_dvd (ih tail) _

private def rowPrice (gs : List Group) (p : Nat) :=
  (gs.map fun g => if g.p = p then g.f.loss else 0).sum

private theorem row_price_le (gs : List Group) (p rate : Nat)
    (nd : (gs.map Group.p).Nodup)
    (ok : ∀ g ∈ gs, g.p = p → 0 < g.f.mult ∧ g.f.loss ≤ rate) :
    rowPrice gs p ≤ rate ∧ (0 < rowPrice gs p → p ∈ gs.map Group.p ∧ p ∣ value gs) := by
  induction gs with
  | nil => simp [rowPrice]
  | cons g gs ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp (by simpa only [List.map_cons] using nd)
    obtain ⟨le,hit⟩ := ih tail (fun h m => ok h (by simp [m]))
    change (if g.p = p then g.f.loss else 0) + rowPrice gs p ≤ rate ∧ _
    by_cases eq : g.p = p
    · subst p
      have z : rowPrice gs g.p = 0 := by
        by_cases h : 0 < rowPrice gs g.p
        · exact False.elim (none (hit h).1)
        · omega
      obtain ⟨hm,hf⟩ := ok _ (by simp) rfl
      refine ⟨by simp [z,hf], fun _ => ⟨by simp, ?_⟩⟩
      exact base_dvd (by simp) hm
    · rw [if_neg eq, Nat.zero_add]
      refine ⟨le,?_⟩
      intro h
      change 0 < (if g.p = p then g.f.loss else 0) + rowPrice gs p at h
      rw [if_neg eq, Nat.zero_add] at h
      obtain ⟨m,d⟩ := hit h
      exact ⟨by simp [m], Nat.dvd_mul_left_of_dvd d _⟩

theorem column_le (bs : List (List Group)) (p rate : Nat)
    (nd : ∀ gs ∈ bs, (gs.map Group.p).Nodup)
    (ok : ∀ gs ∈ bs, ∀ g ∈ gs, g.p = p → 0 < g.f.mult ∧ g.f.loss ≤ rate) :
    column bs p ≤ rate * sifted bs p := by
  induction bs with
  | nil => simp [column,sifted]
  | cons gs bs ih =>
    have a := row_price_le gs p rate (nd _ (by simp)) (ok _ (by simp))
    have b := ih (fun u m => nd u (by simp [m])) (fun u m => ok u (by simp [m]))
    have step : rowPrice gs p ≤ rate * (if p ∣ value gs then 1 else 0) := by
      split
      · simpa using a.1
      · rename_i no
        have h : ¬ 0 < rowPrice gs p := fun pos => no (a.2 pos).2
        omega
    simp only [column, List.flatten_cons, List.map_append, append_sum, sifted,
      List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add step b

/-- The finite objects needed for the upper sieve. The additive term can
absorb the endpoint and the ceiling of each individual loss. -/
structure Envelope (bs : List (List Group)) where
  xs : List Block
  w : Nat → Nat
  extra : Nat → Nat
  E : Nat
  W : Nat
  prefixOK : Prefix xs E
  falling : Below w W xs
  cover : ∀ g ∈ bs.flatten, 0 < g.f.loss → ∃ b ∈ xs, b.pos = g.p
  rate : Nat → Nat
  unique : ∀ gs ∈ bs, (gs.map Group.p).Nodup
  prices : ∀ gs ∈ bs, ∀ g ∈ gs, 0 < g.f.mult ∧ g.f.loss ≤ rate g.p
  localBound : ∀ b ∈ xs, 10000 * (rate b.pos * sifted bs b.pos) ≤
    b.actual * w b.pos + extra b.pos

def budget {bs : List (List Group)} (env : Envelope bs) : Nat :=
  total Block.refMass env.w env.xs + env.E*env.W +
    (env.xs.map fun b => env.extra b.pos).sum

private theorem add_local (bs : List (List Group)) (xs : List Block)
    (w extra : Nat → Nat)
    (ok : ∀ b ∈ xs, 10000 * column bs b.pos ≤ b.actual * w b.pos + extra b.pos) :
    10000 * (xs.map fun b => column bs b.pos).sum ≤
      total Block.actual w xs + (xs.map fun b => extra b.pos).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    have a := ok b (by simp)
    have h := ih (fun u hu => ok u (by simp [hu]))
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at h ⊢
    omega

/-- Only an upper estimate per prime and a single prefix error are required. -/
theorem charge {bs : List (List Group)} (env : Envelope bs) :
    10000 * sumLoss (bs.map pack) ≤ budget env := by
  rw [flatten_loss]
  have a := cover_cost bs.flatten (fun g => g.f.loss) env.xs
    (fun _ _ => Nat.le_refl _) env.cover
  refine Nat.le_trans (Nat.mul_le_mul_left 10000 a) ?_
  have each : ∀ b ∈ env.xs, 10000 * column bs b.pos ≤
      b.actual * env.w b.pos + env.extra b.pos := by
    intro b m
    have c := column_le bs b.pos (env.rate b.pos) env.unique (by
      intro gs a g h eq
      rw [← eq]
      exact env.prices gs a g h)
    exact Nat.le_trans (Nat.mul_le_mul_left _ c) (env.localBound b m)
  exact Nat.le_trans (add_local bs env.xs env.w env.extra each)
    (Nat.add_le_add_right (weighted env.prefixOK env.falling) _)

#print axioms flatten_loss
#print axioms column_le
#print axioms charge
end PrimeColumns
