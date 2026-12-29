import PackGrid

/-!
A prime-poor quotient window contains many deficient short intervals.
The counts use an arbitrary list of points. In the application this is a
list of the primes up to the largest right endpoint, without duplicates.
-/
namespace ThinWindows
open SparseBound Replication

def inner (stop : Nat → Nat) (r x : Nat) : Nat :=
  if r < x ∧ x ≤ stop r then 1 else 0

def outer (n p x : Nat) : Nat :=
  if n^2 < x*p ∧ x*p < (n+1)^2 then 1 else 0

def hits (stop : Nat → Nat) (r : Nat) (xs : List Nat) :=
  (xs.map (inner stop r)).sum

def population (n p : Nat) (xs : List Nat) :=
  (xs.map (outer n p)).sum

private theorem zero_hits {stop : Nat → Nat} {rs : List Nat} {x : Nat}
    (h : ∀ r ∈ rs, ¬ (r < x ∧ x ≤ stop r)) :
    (rs.map (fun r => inner stop r x)).sum = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, inner, if_neg (h _ (by simp)), Nat.zero_add]
    exact ih (fun u m => h u (by simp [m]))

private theorem one_point {n p : Nat} {stop : Nat → Nat} {rs : List Nat}
    (sep : rs.Pairwise (Apart stop)) (incl : ∀ r ∈ rs, Fits stop n p r) (x : Nat) :
    (rs.map (fun r => inner stop r x)).sum ≤ outer n p x := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp sep
    rw [List.map_cons, List.sum_cons, inner]
    split
    · rename_i h
      have t : ∀ u ∈ rs, ¬ (u < x ∧ x ≤ stop u) := by
        intro u hu
        have e := a u hu
        unfold Apart at e
        omega
      have i := incl r (by simp)
      have l := Nat.lt_of_lt_of_le i.1 (Nat.mul_le_mul_right p (Nat.le_of_lt h.1))
      have u := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p h.2) i.2
      rw [zero_hits t, outer, if_pos ⟨l,u⟩]
      exact Nat.le_refl _
    · rw [Nat.zero_add]
      exact ih b (fun u m => incl u (by simp [m]))

private theorem split (stop : Nat → Nat) (rs : List Nat) (x : Nat) (xs : List Nat) :
    (rs.map (fun r => hits stop r (x::xs))).sum =
      (rs.map (fun r => inner stop r x)).sum + (rs.map (fun r => hits stop r xs)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, hits] at ih ⊢
    omega

theorem disjoint_sum {n p : Nat} {stop : Nat → Nat} {rs : List Nat}
    (sep : rs.Pairwise (Apart stop)) (incl : ∀ r ∈ rs, Fits stop n p r) (xs : List Nat) :
    (rs.map (fun r => hits stop r xs)).sum ≤ population n p xs := by
  induction xs with
  | nil =>
    clear sep incl
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      rw [List.map_cons,List.sum_cons]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ih
  | cons x xs ih =>
    rw [split]
    exact Nat.add_le_add (one_point sep incl x) ih

private theorem total_needed (rs : List Nat) (bad : Nat → Bool) (L : Nat) (f : Nat → Nat)
    (many : ∀ r ∈ rs, bad r = false → L ≤ f r) :
    rs.length*L ≤ (rs.map f).sum + (rs.filter bad).length*L := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have t := ih (fun u m => many u (by simp [m]))
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, List.filter_cons]
    cases h : bad r with
    | false =>
      have := many r (by simp) h
      simp only [Bool.false_eq_true, if_false]
      omega
    | true =>
      rw [if_pos rfl, List.length_cons, Nat.succ_mul]
      omega

/-- If the whole population is below half the combined threshold,
strictly more than half the chosen starts are bad. -/
theorem majority {n p L : Nat} {stop : Nat → Nat} {rs : List Nat}
    (bad : Nat → Bool) (xs : List Nat) (sep : rs.Pairwise (Apart stop))
    (incl : ∀ r ∈ rs, Fits stop n p r)
    (many : ∀ r ∈ rs, bad r = false → L ≤ hits stop r xs)
    (few : 2*population n p xs < rs.length*L) :
    rs.length < 2*(rs.filter bad).length := by
  have h := total_needed rs bad L (fun r => hits stop r xs) many
  have a := disjoint_sum sep incl xs
  by_cases e : rs.length < 2*(rs.filter bad).length
  · exact e
  · have t := Nat.mul_le_mul_right L (Nat.le_of_not_gt e)
    rw [Nat.mul_assoc] at t
    omega

/-- Apply the finite exception theorem using an upper bound on the number
of points in each selected quotient window. The analytic input is cap. -/
theorem count {M P B R d L : Nat} {stop : Nat → Nat} (bad : Nat → Bool) (xs : List Nat)
    (large : 40*P^2 ≤ M) (cap : Limit stop (fun r => bad r = true) B)
    (labels : Nat → List Nat) (pack : Nat → Nat → List Nat)
    (valid : ∀ n, M ≤ n → n ≤ 2*M → (labels n).Nodup ∧
      ∀ p ∈ labels n, Prime p ∧ p ≤ 2*P ∧ 2*d ≤ (pack n p).length+1 ∧
        (pack n p).Pairwise (Apart stop) ∧
        (∀ r ∈ pack n p, Fits stop n p r ∧ (bad r = false → L ≤ hits stop r xs)) ∧
        2*population n p xs < (pack n p).length*L)
    (ns : List Nat) (nd : ns.Nodup) (bounds : ∀ n ∈ ns, M ≤ n ∧ n ≤ 2*M)
    (supply : ∀ n ∈ ns, 2*R ≤ (labels n).length)
    (room : B < R*(R*d)) : ns.length*(R*d) ≤ B := by
  let fam : Family M P d stop (fun r => bad r = true) :=
    { labels := labels
      windows := fun n p => (pack n p).filter bad
      valid := by
        intro n lo hi
        obtain ⟨uniq,col⟩ := valid n lo hi
        refine ⟨uniq,?_⟩
        intro p m
        obtain ⟨h,up,len,dis,fit,few⟩ := col p m
        have t := majority bad xs dis (fun r hr => (fit r hr).1)
          (fun r hr => (fit r hr).2) few
        refine ⟨h,up,by omega,dis.filter bad,?_⟩
        intro r hr
        obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
        exact ⟨(fit r mem).1,yes⟩ }
  exact exception_bound large cap fam ns nd bounds supply room

/-- Deficiency is tested using the rounded-up endpoint. The original
interval contains no more points, so the external upper bound applies. -/
noncomputable def deficient (M P L : Nat) (xs : List Nat) (r : Nat) : Bool :=
  decide (M*M ≤ r*(2*P) ∧ r*P ≤ 5*(M*M) ∧ hits PackGrid.stop45 r xs < L)

/-- A bound for deficient short intervals now controls rows with many
prime-poor quotient intervals. No disjointness assumption on rows is needed. -/
theorem grid_count {M P B R J w L : Nat} (xs : List Nat)
    (large : 40*P^2 ≤ M) (hm : 5 ≤ M)
    (step : 0 < w) (budget : J*w*(2*P) ≤ 2*M)
    (width : ((2*M)*(2*M)/P + J*w)^9 ≤ (w-1)^20)
    (cap : Limit PackGrid.stop45 (fun r => deficient M P L xs r = true) B)
    (labels : Nat → List Nat)
    (valid : ∀ n, M ≤ n → n ≤ 2*M → (labels n).Nodup ∧
      ∀ p ∈ labels n, Prime p ∧ P ≤ p ∧ p ≤ 2*P ∧ 2*population n p xs < J*L)
    (ns : List Nat) (nd : ns.Nodup) (bounds : ∀ n ∈ ns, M ≤ n ∧ n ≤ 2*M)
    (supply : ∀ n ∈ ns, 2*R ≤ (labels n).length)
    (room : B < R*(R*((J+1)/2))) : ns.length*(R*((J+1)/2)) ≤ B := by
  refine count (L := L) _ xs large cap labels (fun n p => PackGrid.starts n p J w)
    ?_ ns nd bounds supply room
  intro n lo hi
  obtain ⟨uniq,ok⟩ := valid n lo hi
  refine ⟨uniq,?_⟩
  intro p m
  obtain ⟨pp,hp,up,few⟩ := ok p m
  have pos := pp.1
  have fit := Nat.le_trans (Nat.mul_le_mul_left (J*w) up)
    (Nat.le_trans budget (Nat.mul_le_mul_left 2 lo))
  have top : n*n/p ≤ (2*M)*(2*M)/P := Nat.le_trans
    (Nat.div_le_div_right (Nat.mul_le_mul hi hi)) (Nat.div_le_div_left hp (by omega))
  have wd := Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right top (J*w)) 9) width
  obtain ⟨len,dis,each⟩ := PackGrid.grid45 (by omega : 0 < p) step fit wd
  refine ⟨pp,up,by rw [len]; omega,dis,?_,by rwa [len]⟩
  intro r hr
  have a := each r hr
  refine ⟨a,?_⟩
  intro good
  have lb := Nat.le_trans (Nat.mul_le_mul lo lo)
    (Nat.le_trans (by rw [← Nat.pow_two]; exact Nat.le_of_lt a.1) (Nat.mul_le_mul_left r up))
  have h : r*p < (n+1)^2 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right p (show r ≤ PackGrid.stop45 r by unfold PackGrid.stop45; omega)) a.2
  have ht := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left (Nat.add_le_add_right hi 1) 2)
  have t := Nat.mul_le_mul_left r hp
  have big := Nat.mul_le_mul_right M hm
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ht
  rw [Nat.mul_assoc 2 M (2*M), Nat.mul_left_comm M 2 M] at ht
  have ub : r*P ≤ 5*(M*M) := by omega
  simp [deficient,lb,ub] at good
  exact good

#print axioms grid_count
#print axioms disjoint_sum
#print axioms majority
#print axioms count
end ThinWindows
