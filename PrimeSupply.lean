import ManyPairs

/-!
A prime-gap assumption is used only to locate the larger factor.
Every supplied prime p contributes floor(2 n / (p G)) disjoint slots
for the other factor, including zero slots for primes above the cutoff.
The list itself need not be ordered and may be a strict subset of the
available primes. No particular prime count or gap table is assumed.
-/
namespace PrimeSupply
open GapCover Replication ManyPairs

def capacity (n G : Nat) (ps : List Nat) :=
  (ps.map fun p => 2*n/(p*G)).sum

/-- Enumerate (p,j) with p in the list and 0 ≤ j < width p. -/
private theorem grid (width : Nat → Nat) (ps : List Nat) (nd : ps.Nodup) :
    ∃ f : Fin ((ps.map width).sum) → Nat × Nat,
      Function.Injective f ∧ ∀ t, (f t).1 ∈ ps ∧ (f t).2 < width (f t).1 := by
  induction ps with
  | nil => exact ⟨fun _ => (0,0), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons p ps ih =>
    obtain ⟨notMem,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨f,hf,hs⟩ := ih tail
    let g (t : Fin (((p::ps).map width).sum)) :=
      if h : t.val < (ps.map width).sum then f ⟨t.val,h⟩ else (p, t.val-(ps.map width).sum)
    refine ⟨g, ?_, ?_⟩
    · intro i j eq
      unfold g at eq
      split at eq <;> split at eq
      · have val := congrArg Fin.val (hf eq)
        exact Fin.ext val
      · rename_i hi hj
        have := (hs ⟨i.val,hi⟩).1
        rw [eq] at this
        exact False.elim (notMem this)
      · rename_i hi hj
        have := (hs ⟨j.val,hj⟩).1
        rw [← eq] at this
        exact False.elim (notMem this)
      · have h := congrArg Prod.snd eq
        simp only at h
        exact Fin.ext (by omega)
    · intro i
      unfold g
      split
      · rename_i h
        obtain ⟨mem,lt⟩ := hs ⟨i.val,h⟩
        exact ⟨List.mem_cons_of_mem _ mem,lt⟩
      · have bound : i.val < width p + (ps.map width).sum := i.isLt
        refine ⟨by simp,?_⟩
        change i.val - (ps.map width).sum < width p
        omega

private theorem unique_small {a b c e n : Nat}
    (ha : Prime a) (hb : Prime b) (he : Prime e)
    (han : a < n) (hne : n < e) (eq : a*c = b*e) : a = b := by
  have hg := ha.2 _ (Nat.gcd_dvd_left a b)
  rcases hg with one | same
  · have h : a ∣ b*e := by rw [← eq]; exact Nat.dvd_mul_right _ _
    have v := Nat.dvd_gcd (Nat.dvd_mul_right a e) h
    rw [Nat.gcd_mul_right, one, Nat.one_mul] at v
    have := he.2 a v
    have := ha.1
    omega
  · have h := Nat.gcd_dvd_right a b
    rw [same] at h
    have := hb.2 a h
    have := ha.1
    omega

private theorem same_block {s i j p G : Nat}
    (a : s+i*G < p) (b : p ≤ s+(i+1)*G)
    (c : s+j*G < p) (d : p ≤ s+(j+1)*G) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := Nat.mul_le_mul_right G (show i+1 ≤ j from h)
    omega
  · exact h
  · have := Nat.mul_le_mul_right G (show j+1 ≤ i from h)
    omega

private theorem slot {B G n p j : Nat} (cover : Covers B G) (hg : 3 ≤ G)
    (hp : Prime p) (bp : n*n+2*n < p*B) (avail : j < 2*n/(p*G)) :
    ∃ q, Prime q ∧ p < n ∧ n < q ∧ n*n < p*q ∧ p*q < (n+1)*(n+1) ∧
      n*n/p+j*G < q ∧ q ≤ n*n/p+(j+1)*G := by
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have cp : p*((j+1)*G) ≤ 2*n := by
    have h := (Nat.le_div_iff_mul_le (Nat.mul_pos pos (by omega : 0 < G))).mp
      (show j+1 ≤ 2*n/(p*G) from avail)
    rw [Nat.mul_left_comm]
    exact h
  have pn : p < n := by
    have v := Nat.mul_le_mul_right G (show 1 ≤ j+1 by omega)
    rw [Nat.one_mul] at v
    have e := Nat.mul_le_mul_left p (show 3 ≤ (j+1)*G by omega)
    rw [Nat.mul_comm p 3] at e
    omega
  have fit : (n*n/p+(j+1)*G)*p ≤ n*n+2*n := by
    rw [Nat.add_mul, Nat.mul_comm _ p]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (by rw [Nat.mul_comm]; exact cp)
  have idx : n*n/p+(j+1)*G < B := by
    rw [Nat.mul_comm p B] at bp
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt fit bp)
  obtain ⟨q,hq,ql,qu⟩ := cover (n*n/p+j*G) (by rw [Nat.succ_mul] at idx; omega)
  have quh : q ≤ n*n/p+(j+1)*G := by rw [Nat.succ_mul]; omega
  have prod : n*n < p*q := by
    rw [Nat.mul_comm p q]
    exact (Nat.div_lt_iff_lt_mul pos).mp (show n*n/p < q by omega)
  have qn : n < q :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_of_lt pn)) prod)
  have up : p*q < (n+1)*(n+1) := by
    have hh := Nat.le_trans (Nat.mul_le_mul_right p quh) fit
    rw [Nat.mul_comm] at hh
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  exact ⟨q,hq,pn,qn,prod,up,ql,quh⟩

/-- All slots in the supplied list give different products. -/
theorem transfer {B G n k : Nat} (cover : Covers B G) (hg : 3 ≤ G)
    (ps : List Nat) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, Prime p ∧ n*n+2*n < p*B)
    (count : k ≤ capacity n G ps) : Distinct n k := by
  obtain ⟨f,hf,hc⟩ := grid (fun p => 2*n/(p*G)) ps nd
  let u (i : Fin k) : Fin (capacity n G ps) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt count⟩
  let p (i : Fin k) := (f (u i)).1
  let a (i : Fin k) := (f (u i)).2
  have h (i : Fin k) := ok (p i) (hc (u i)).1
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice
    (fun i : Fin k => slot cover hg (h i).1 (h i).2 (hc (u i)).2)
  refine ⟨p,q,?_,?_⟩
  · intro i
    obtain ⟨qi,pn,qn,lo,hi,_,_⟩ := hq i
    exact ⟨(h i).1,qi,pn,qn,lo,hi⟩
  · intro i j eq
    obtain ⟨_,pn,_,_,_,ci,di⟩ := hq i
    obtain ⟨qj,_,nq,_,_,cj,dj⟩ := hq j
    have ep := unique_small (h i).1 (h j).1 qj pn nq eq
    change p i * q i = p j * q j at eq
    change n*n/p i+a i*G < q i at ci
    change q i ≤ n*n/p i+(a i+1)*G at di
    rw [ep] at eq ci di
    have eq' := Nat.eq_of_mul_eq_mul_left
      (show 0 < p j from Nat.lt_of_lt_of_le (by decide) (h j).1.1) eq
    rw [eq'] at ci di
    have eu : f (u i) = f (u j) := Prod.ext ep (same_block ci di cj dj)
    have val := congrArg Fin.val (hf eu)
    exact Fin.ext val

theorem capacity_lower {n G m u : Nat} (hg : 3 ≤ G)
    (ps : List Nat) (ok : ∀ p ∈ ps, Prime p ∧ p ≤ u)
    (budget : m*u*G ≤ 2*n) : m*ps.length ≤ capacity n G ps := by
  induction ps with
  | nil => simp [capacity]
  | cons p ps ih =>
    obtain ⟨hp,le⟩ := ok p (by simp)
    have tail := ih (fun v hv => ok v (by simp [hv]))
    have h : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have cost : m ≤ 2*n/(p*G) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos h (by omega : 0 < G))).mpr
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right G (Nat.mul_le_mul_left m le)) budget
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add cost tail

/-- The same lower bound m on the number of slots for every supplied prime. -/
theorem uniform {B G n m u : Nat} (cover : Covers B G) (hg : 3 ≤ G)
    (ps : List Nat) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, Prime p ∧ n*n+2*n < p*B ∧ p ≤ u)
    (budget : m*u*G ≤ 2*n) : Distinct n (m*ps.length) := by
  apply transfer cover hg ps nd (fun p a => ⟨(ok p a).1,(ok p a).2.1⟩)
  exact capacity_lower hg ps (fun p a => ⟨(ok p a).1,(ok p a).2.2⟩) budget

private theorem index_eq (xs : List Nat) (nd : xs.Nodup) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (eq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
      exact False.elim (absent (eq.symm ▸ List.getElem_mem (by simpa using hj)))
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
      exact False.elim (absent (eq ▸ List.getElem_mem (by simpa using hi)))
    · simp only [List.getElem_cons_succ] at eq
      exact congrArg Nat.succ (ih tail _ _ (by simpa using hi) (by simpa using hj) eq)

private theorem index_match (qs : Nat → List Nat) {x y i j : Nat}
    (nd : (qs x).Nodup) (hi : i < (qs x).length) (hj : j < (qs y).length)
    (same : x = y) (eq : (qs x)[i] = (qs y)[j]) : i = j := by
  subst y
  exact index_eq (qs x) nd _ _ hi hj eq

/-- Count supplied pairs directly. Each smaller prime p may have its own
list of larger prime partners. No prime-gap hypothesis is needed here. -/
theorem direct {n k : Nat} (ps : List Nat) (qs : Nat → List Nat)
    (nd : ps.Nodup) (qnd : ∀ p ∈ ps, (qs p).Nodup)
    (ok : ∀ p ∈ ps, Prime p ∧ p < n ∧
      ∀ q ∈ qs p, Prime q ∧ n*n < p*q ∧ p*q < (n+1)*(n+1))
    (count : k ≤ (ps.map fun p => (qs p).length).sum) : Distinct n k := by
  let width (p : Nat) := (qs p).length
  obtain ⟨f,hf,hc⟩ := grid width ps nd
  let u (i : Fin k) : Fin (ps.map width).sum := ⟨i.val, Nat.lt_of_lt_of_le i.isLt count⟩
  let p (i : Fin k) := (f (u i)).1
  let j (i : Fin k) := (f (u i)).2
  have size (i : Fin k) : j i < (qs (p i)).length := (hc (u i)).2
  let q (i : Fin k) := (qs (p i))[j i]'(size i)
  have hp (i : Fin k) := ok (p i) (hc (u i)).1
  have h (i : Fin k) : Prime (p i) ∧ Prime (q i) ∧ p i < n ∧ n < q i ∧
      n*n < p i*q i ∧ p i*q i < (n+1)*(n+1) := by
    obtain ⟨a,b,c⟩ := hp i
    obtain ⟨d,lo,hi⟩ := c (q i) (List.getElem_mem (size i))
    have nq : n < q i := Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_of_lt b)) lo)
    exact ⟨a,d,b,nq,lo,hi⟩
  refine ⟨p,q,h,?_⟩
  intro i l eq
  have ep := unique_small (h i).1 (h l).1 (h l).2.1 (h i).2.2.1 (h l).2.2.2.1 eq
  change p i * q i = p l * q l at eq
  rw [ep] at eq
  have eq' := Nat.eq_of_mul_eq_mul_left
    (show 0 < p l from Nat.lt_of_lt_of_le (by decide) (h l).1.1) eq
  have ej := index_match qs (qnd (p i) (hc (u i)).1) (size i) (size l) ep eq'
  have val := congrArg Fin.val (hf (show f (u i) = f (u l) from Prod.ext ep ej))
  exact Fin.ext val

#print axioms direct
#print axioms transfer
#print axioms capacity_lower
#print axioms uniform
end PrimeSupply
