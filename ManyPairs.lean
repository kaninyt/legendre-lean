import GapCover

/-!
A hyperbolic array of prime pairs from one finite prime-gap hypothesis.
Each small-prime block can be reused with several large-prime blocks.
No assertion from a table of prime gaps is postulated here.
-/
namespace ManyPairs
open GapCover Replication

/-- Different products are required. The small prime may be repeated. -/
def Distinct (n k : Nat) : Prop :=
  ∃ p q : Fin k → Nat,
    (∀ i, Prime (p i) ∧ Prime (q i) ∧ p i < n ∧ n < q i ∧
      n*n < p i * q i ∧ p i * q i < (n+1)*(n+1)) ∧
    Function.Injective (fun i => p i * q i)

def capacity (x d : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => capacity x d r + (x/(r+1) - d)

private theorem array (x d r : Nat) :
    ∃ f : Fin (capacity x d r) → Nat × Nat,
      Function.Injective f ∧ ∀ t, (f t).2 < r ∧ (d+(f t).1+1)*((f t).2+1) ≤ x := by
  induction r with
  | zero =>
    exact ⟨fun _ => (0,0), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨f,hf,hs⟩ := ih
    let g (t : Fin (capacity x d (r+1))) :=
      if h : t.val < capacity x d r then f ⟨t.val,h⟩ else (t.val-capacity x d r, r)
    refine ⟨g, ?_, ?_⟩
    · intro i j eq
      unfold g at eq
      split at eq <;> split at eq
      · have h := congrArg Fin.val (hf eq)
        exact Fin.ext h
      · rename_i hi hj
        have := (hs ⟨i.val,hi⟩).1
        rw [eq] at this
        exact False.elim ((Nat.lt_irrefl _) this)
      · rename_i hi hj
        have := (hs ⟨j.val,hj⟩).1
        rw [← eq] at this
        exact False.elim ((Nat.lt_irrefl _) this)
      · have h := congrArg Prod.fst eq
        simp only at h
        exact Fin.ext (by omega)
    · intro t
      unfold g
      split
      · rename_i h
        have ht := hs ⟨t.val,h⟩
        exact ⟨Nat.lt_succ_of_lt ht.1, ht.2⟩
      · have bound : t.val < capacity x d r + (x/(r+1) - d) := t.isLt
        refine ⟨Nat.lt_succ_self _, ?_⟩
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mp
        change d + (t.val-capacity x d r) + 1 ≤ x/(r+1)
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

private theorem entry {B G n x d i j : Nat} (cover : Covers B G)
    (hn : 0 < n) (hnB : n ≤ B) (hg : 3 ≤ G)
    (low : n*n+2*n ≤ d*G*B) (high : x*G*G ≤ 2*n)
    (cell : (d+i+1)*(j+1) ≤ x) :
    ∃ z : Nat × Nat,
      (Prime z.1 ∧ Prime z.2 ∧ z.1 < n ∧ n < z.2 ∧
        n*n < z.1*z.2 ∧ z.1*z.2 < (n+1)*(n+1)) ∧
      (d*G+i*G < z.1 ∧ z.1 ≤ d*G+(i+1)*G) ∧
      (n*n/z.1+j*G < z.2 ∧ z.2 ≤ n*n/z.1+(j+1)*G) := by
  have cap : (d*G+(i+1)*G)*((j+1)*G) ≤ 2*n := by
    rw [← Nat.add_mul, ← Nat.add_assoc]
    have e := Nat.mul_le_mul_right G (Nat.mul_le_mul_right G cell)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e high)
  have top : d*G+(i+1)*G < n := by
    have t := Nat.mul_le_mul_right G (show 1 ≤ j+1 by omega)
    rw [Nat.one_mul] at t
    have := Nat.mul_le_mul_left (d*G+(i+1)*G) (show 3 ≤ (j+1)*G by omega)
    omega
  obtain ⟨p,hp,pl,pu⟩ := cover (d*G+i*G) (by rw [Nat.succ_mul] at top; omega)
  have puh : p ≤ d*G+(i+1)*G := by rw [Nat.succ_mul]; omega
  have pn : p < n := by omega
  have pos : 0 < p := by omega
  have cp := Nat.le_trans (Nat.mul_le_mul_right _ puh) cap
  have bp : n*n + 2*n < p*B :=
    Nat.lt_of_le_of_lt low (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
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
  exact ⟨(p,q),⟨hp,hq,pn,qn,prod,up⟩,⟨pl,puh⟩,⟨ql,quh⟩⟩


/-- A general counting result. Each lattice point designates one prime pair. -/
theorem transfer_array {B G n x d k : Nat} (r : Nat) (cover : Covers B G)
    (hn : 0 < n) (hnB : n ≤ B) (hg : 3 ≤ G)
    (low : n*n+2*n ≤ d*G*B) (high : x*G*G ≤ 2*n)
    (count : k ≤ capacity x d r) : Distinct n k := by
  obtain ⟨f,hf,hc⟩ := array x d r
  let u (i : Fin k) : Fin (capacity x d r) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt count⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice
    (fun i : Fin k => entry cover hn hnB hg low high (hc (u i)).2)
  refine ⟨fun i => (z i).1,fun i => (z i).2,fun i => (hz i).1,?_⟩
  intro i j eq
  obtain ⟨⟨ha,_,han,_,_⟩,⟨ia,ib⟩,ic,id⟩ := hz i
  obtain ⟨⟨hb,hd,_,hnd,_⟩,⟨ja,jb⟩,jc,jd⟩ := hz j
  have ep := unique_small ha hb hd han hnd eq
  change (z i).1 * (z i).2 = (z j).1 * (z j).2 at eq
  rw [ep] at eq ia ib ic id
  have eq' := Nat.eq_of_mul_eq_mul_left (show 0 < (z j).1 by have := hb.1; omega) eq
  rw [eq'] at ic id
  have eu := hf (Prod.ext (same_block ia ib ja jb) (same_block ic id jc jd))
  have val := congrArg Fin.val eu
  exact Fin.ext val

private theorem chord {l n u : Nat} (hl : l ≤ n) (hu : n ≤ u) :
    n*n + u*l ≤ (n*l + u*n) := by
  have e := Nat.mul_le_mul_right (n-l) hu
  rw [Nat.mul_sub, Nat.mul_sub] at e
  have e1 := Nat.mul_le_mul_left n hl
  have e2 := Nat.mul_le_mul_left u hl
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem first (cover : Covers 68000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 500000000000000) :
    Distinct n 300000000 := by
  by_cases h : n ≤ 80000000000000
  · apply transfer_array (x := 47439990) (d := 54593) 868 cover
      (by omega) (by omega) (by decide) _ (by omega) (by decide +kernel)
    have := Nat.mul_le_mul h h
    omega
  by_cases s : n ≤ 100000000000000
  · apply transfer_array (x := 53832612) (d := 85301) 631 cover
      (by omega) (by omega) (by decide) _ (by omega) (by decide +kernel)
    have := Nat.mul_le_mul s s
    omega
  by_cases t : n ≤ 200000000000000
  · apply transfer_array (x := 67290766) (d := 341204) 197 cover
      (by omega) (by omega) (by decide) _ (by omega) (by decide +kernel)
    have := Nat.mul_le_mul t t
    omega
  · apply transfer_array (x := 134581532) (d := 2132524) 63 cover
      (by omega) (by omega) (by decide) _ (by omega) (by decide +kernel)
    have := Nat.mul_le_mul hu hu
    omega

private theorem relax {n k : Nat} (h : Many n k) : Distinct n k := by
  obtain ⟨p,q,hp,_,hi⟩ := h
  exact ⟨p,q,hp,hi⟩

/-- This uses the same gap hypothesis as Campbell's finite verification. -/
theorem campbell_range (cover : Covers 68000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 78000000000000000) :
    Distinct n 300000000 := by
  by_cases h : n ≤ 500000000000000
  · exact first cover hl h
  apply relax
  apply GapCover.transfer cover (by omega) (by omega) (by decide)
  have := chord (show 500000000000000 ≤ n by omega) hu
  omega

/-- The larger finite gap hypothesis extends the upper endpoint. -/
theorem extended_range (cover : Covers 100000000000000000000 1724)
    {n : Nat} (hl : 70500000000000 ≤ n) (hu : n ≤ 115000000000000000) :
    Distinct n 300000000 := by
  by_cases h : n ≤ 500000000000000
  · exact first (fun u hu => cover u (by omega)) hl h
  apply relax
  apply GapCover.transfer cover (by omega) (by omega) (by decide)
  have := chord (show 500000000000000 ≤ n by omega) hu
  omega

#print axioms transfer_array
#print axioms campbell_range
#print axioms extended_range
end ManyPairs
