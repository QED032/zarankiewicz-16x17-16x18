import Zarankiewicz.Basic

namespace Zarankiewicz

def choose2 (n : Nat) := n * (n - 1) / 2
def choose3 (n : Nat) := n * (n - 1) * (n - 2) / 6

private def pairsOf : Nat → Nat
  | 0 => 0
  | n + 1 => pairsOf n + n

private def triplesOf : Nat → Nat
  | 0 => 0
  | n + 1 => triplesOf n + pairsOf n

private theorem pairs_formula (n : Nat) : pairsOf n * 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [pairsOf, Nat.add_mul, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ] at *
      omega

private theorem triples_formula (n : Nat) : triplesOf n * 6 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := pairs_formula n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [triplesOf, pairsOf, Nat.add_mul, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero, Nat.succ_mul, Nat.mul_succ] at *
        omega

private theorem choose2_eq (n : Nat) : choose2 n = pairsOf n := by
  unfold choose2
  rw [← pairs_formula]
  omega

private theorem choose3_eq (n : Nat) : choose3 n = triplesOf n := by
  unfold choose3
  rw [← triples_formula]
  omega

theorem choose2_succ (s : Nat) : choose2 (s + 1) = choose2 s + s := by
  simp only [choose2_eq, pairsOf]

theorem choose3_succ (s : Nat) : choose3 (s + 1) = choose3 s + choose2 s := by
  simp only [choose2_eq, choose3_eq, triplesOf]

theorem choose2_mono {a b : Nat} (h : a ≤ b) : choose2 a ≤ choose2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [choose2_succ]; omega

theorem choose3_mono {a b : Nat} (h : a ≤ b) : choose3 a ≤ choose3 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [choose3_succ]; omega

/-- Sum over strictly increasing indices, with the largest index outermost. -/
private def pairSum {n : Nat} (f : Fin n → Fin n → Nat) :=
  sumFin n fun k => sumFin k.val fun i => f (i.castLE (Nat.le_of_lt k.isLt)) k

private def tripleSum {n : Nat} (f : Fin n → Fin n → Fin n → Nat) :=
  sumFin n fun k => pairSum fun (i j : Fin k.val) =>
    f (i.castLE (Nat.le_of_lt k.isLt)) (j.castLE (Nat.le_of_lt k.isLt)) k

private theorem pair_count {n : Nat} (b : Fin n → Bool) :
    pairSum (fun i j => b2n (b i && b j)) = choose2 (sumFin n (fun i => b2n (b i))) := by
  induction n with
  | zero => change 0 = choose2 0; decide
  | succ n ih =>
    let c := fun i : Fin n => b i.castSucc
    change pairSum (fun i j => b2n (c i && c j)) +
      sumFin n (fun i => b2n (c i && b (Fin.last n))) =
      choose2 (sumFin n (fun i => b2n (c i)) + b2n (b (Fin.last n)))
    rw [ih]
    cases h : b (Fin.last n) <;> simp [b2n, sumFin_zero, choose2_succ]

private theorem triple_count {n : Nat} (b : Fin n → Bool) :
    tripleSum (fun i j k => b2n (b i && b j && b k)) =
      choose3 (sumFin n (fun i => b2n (b i))) := by
  induction n with
  | zero => change 0 = choose3 0; decide
  | succ n ih =>
    let c := fun i : Fin n => b i.castSucc
    change tripleSum (fun i j k => b2n (c i && c j && c k)) +
      pairSum (fun i j => b2n (c i && c j && b (Fin.last n))) =
      choose3 (sumFin n (fun i => b2n (c i)) + b2n (b (Fin.last n)))
    rw [ih]
    cases h : b (Fin.last n)
    · simp [b2n, pairSum, sumFin_zero]
    · simp only [Bool.and_true, b2n, ↓reduceIte, choose3_succ]
      exact congrArg (_ + ·) (pair_count c)

private theorem triple_mono {n : Nat} {f g : Fin n → Fin n → Fin n → Nat}
    (h : ∀ i j k, i < j → j < k → f i j k ≤ g i j k) : tripleSum f ≤ tripleSum g :=
  sumFin_le_sumFin fun _ => sumFin_le_sumFin fun j =>
    sumFin_le_sumFin fun i => h _ _ _ i.isLt j.isLt

private theorem triple_exchange {n m : Nat} (f : Fin m → Fin n → Fin n → Fin n → Nat) :
    sumFin m (fun c => tripleSum (f c)) =
      tripleSum (fun i j k => sumFin m (fun c => f c i j k)) := by
  unfold tripleSum pairSum
  rw [sumFin_comm]
  apply sumFin_eq_of_eq
  intro k
  rw [sumFin_comm]
  apply sumFin_eq_of_eq
  intro j
  exact sumFin_comm _

private theorem triple_one (n : Nat) :
    tripleSum (n := n) (fun _ _ _ => 1) = choose3 n := by
  simpa [b2n, sumFin_const] using triple_count (fun _ : Fin n => true)

private theorem triple_const_two (n : Nat) :
    tripleSum (n := n) (fun _ _ _ => 2) = 2 * choose3 n := by
  rw [← triple_one, Nat.two_mul]
  unfold tripleSum pairSum
  simp only [← sumFin_add]

private theorem common_le_two {F N : Nat} {M : BinMatrix F N} (h : K33Free M)
    (a b c : Fin F) (hab : a < b) (hbc : b < c) :
    sumFin N (fun j => b2n (M a j && M b j && M c j)) ≤ 2 := by
  let hit := fun j => M a j && M b j && M c j
  have hz : tripleSum (fun i j k => b2n (hit i && hit j && hit k)) ≤
      tripleSum (fun _ _ _ : Fin N => 0) := by
    apply triple_mono
    intro i j k hij hjk
    cases he : hit i && hit j && hit k with
    | false => decide
    | true =>
      simp only [hit, Bool.and_eq_true] at he
      obtain ⟨⟨⟨⟨ai, bi⟩, ci⟩, ⟨⟨aj, bj⟩, cj⟩⟩, ⟨⟨ak, bk⟩, ck⟩⟩ := he
      exact False.elim (h ⟨a,b,c,i,j,k,hab,hbc,hij,hjk,ai,aj,ak,bi,bj,bk,ci,cj,ck⟩)
  rw [triple_count] at hz
  simp only [tripleSum, pairSum, sumFin_zero] at hz
  change sumFin N (fun j => b2n (hit j)) ≤ 2
  apply Classical.byContradiction
  intro hn
  have hp := choose3_mono (a := 3) (b := sumFin N (fun j => b2n (hit j))) (by omega)
  have : choose3 3 = 1 := by decide
  omega

theorem triple_budget_bound {F N : Nat} (M : BinMatrix F N) (h : K33Free M) :
    sumFin N (fun j => choose3 (colDeg M j)) ≤ 2 * choose3 F := by
  calc
    _ = sumFin N (fun j => tripleSum (fun a b c => b2n (M a j && M b j && M c j))) :=
      sumFin_eq_of_eq fun j => (triple_count (fun i => M i j)).symm
    _ = _ := triple_exchange _
    _ ≤ tripleSum (n := F) (fun _ _ _ => 2) := triple_mono (common_le_two h)
    _ = _ := triple_const_two F

/-- A supporting line to the cubic binomial coefficient at degree `t`. -/
private theorem choose3_support (t d : Nat) :
    choose2 t * d + choose3 t ≤ choose3 d + choose2 t * t := by
  by_cases h : d ≤ t
  · induction h with
    | refl => omega
    | @step t h ih =>
      have hmul := Nat.mul_le_mul_left t h
      simp only [choose2_succ, choose3_succ, Nat.add_mul, Nat.mul_succ]
      omega
  · have h' : t ≤ d := by omega
    clear h
    induction h' with
    | refl => omega
    | @step d h ih =>
      have := choose2_mono h
      rw [choose3_succ, Nat.mul_succ]
      omega

private theorem sum_scale {n : Nat} (a : Nat) (f : Fin n → Nat) :
    sumFin n (fun j => a * f j) = a * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, Nat.mul_add, ih]

theorem convex_weight_bound {F N : Nat} (M : BinMatrix F N) (h : K33Free M) (t : Nat) :
    choose2 t * weight M + N * choose3 t ≤ 2 * choose3 F + N * (choose2 t * t) := by
  have hs := sumFin_le_sumFin (fun j : Fin N => choose3_support t (colDeg M j))
  simp only [sumFin_add, sum_scale, sumFin_const, ← weight_eq_sum_colDeg] at hs
  have hb := triple_budget_bound M h
  rw [Nat.mul_left_comm N (choose2 t) t]
  omega

/-- Restrict a matrix to its first k rows, preserving column order. -/
def prefixMat (A : BinMatrix F N) (k : Nat) (hk : k ≤ F) : BinMatrix k N :=
  fun i j => A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ j

def NonIncreasingRows (A : BinMatrix F N) : Prop :=
  ∀ i₁ i₂ : Fin F, i₁ ≤ i₂ → rowDeg A i₂ ≤ rowDeg A i₁

theorem prefix_k33Free {A : BinMatrix F N} (h : K33Free A) (hk : k ≤ F) :
    K33Free (prefixMat A k hk) := by
  rintro ⟨a,b,c,i,j,l,hab,hbc,rest⟩
  exact h ⟨a.castLE hk,b.castLE hk,c.castLE hk,i,j,l,hab,hbc,rest⟩

private def suffixMat (A : BinMatrix F N) (k : Nat) : BinMatrix (F-k) N :=
  fun i j => A ⟨k+i.val, by have := i.isLt; omega⟩ j

private theorem splitSum {k F : Nat} (hk : k ≤ F) (f : Fin F → Nat) :
    sumFin F f = sumFin k (fun i => f (i.castLE hk)) +
      sumFin (F-k) (fun i => f ⟨k+i.val, by have := i.isLt; omega⟩) := by
  have aux (t : Nat) (g : Fin (k+t) → Nat) :
      sumFin (k+t) g = sumFin k (fun i => g ⟨i.val, by omega⟩) +
        sumFin t (fun i => g ⟨k+i.val, by omega⟩) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [sumFin]
      exact (congrArg (· + g (Fin.last (k+t))) (ih (fun i => g i.castSucc))).trans
        (Nat.add_assoc _ _ _)
  have transport {a b : Nat} (hab : a = b) (u : Fin a → Nat) (v : Fin b → Nat)
      (huv : ∀ i, u i = v (i.cast hab)) : sumFin a u = sumFin b v := by
    subst b
    exact sumFin_eq_of_eq huv
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  have hF : F = k+t := by omega
  subst F
  apply (aux t f).trans
  apply congrArg (_ + ·)
  apply transport (by omega)
  intro i
  rfl

private theorem splitCol (A : BinMatrix F N) (hk : k ≤ F) (j : Fin N) :
    colDeg A j = colDeg (prefixMat A k hk) j + colDeg (suffixMat A k) j :=
  splitSum hk (fun i => b2n (A i j))

private theorem splitWeight (A : BinMatrix F N) (hk : k ≤ F) :
    weight A = weight (prefixMat A k hk) + weight (suffixMat A k) :=
  splitSum hk (rowDeg A)

theorem colDeg_prefix_le (A : BinMatrix F N) (hk : k ≤ F) (j : Fin N) :
    colDeg (prefixMat A k hk) j ≤ colDeg A j := by
  rw [splitCol A hk j]; omega

theorem colDeg_reachability (A : BinMatrix F N) (hk : k ≤ F)
    (hc : ∀ j, c_min ≤ colDeg A j) (j : Fin N) :
    c_min ≤ colDeg (prefixMat A k hk) j + (F-k) := by
  have := hc j
  have := splitCol A hk j
  have := colDeg_le (suffixMat A k) j
  omega

theorem forced_add_le_rem_times_d (A : BinMatrix F N) (hk : k ≤ F) (hp : 0 < k)
    (hn : NonIncreasingRows A) (hd : d = rowDeg A ⟨k-1, by omega⟩)
    (hc : ∀ j, c_min ≤ colDeg A j) :
    sumFin N (fun j => c_min - colDeg (prefixMat A k hk) j) ≤ (F-k)*d := by
  calc
    _ ≤ sumFin N (colDeg (suffixMat A k)) := sumFin_le_sumFin fun j => by
      have := hc j
      have := splitCol A hk j
      omega
    _ = weight (suffixMat A k) := (weight_eq_sum_colDeg _).symm
    _ ≤ sumFin (F-k) (fun _ => d) := by
      apply sumFin_le_sumFin
      intro i
      rw [hd]
      exact hn _ ⟨k+i.val, by have := i.isLt; omega⟩ (by show k-1 ≤ k+i.val; omega)
    _ = _ := sumFin_const _ _

/-- All five bounds on the next row of a completion of exact weight T. -/
theorem next_row_window (A : BinMatrix F N) (hfree : K33Free A) (hw : weight A = T)
    (hn : NonIncreasingRows A) (hr : ∀ i, r_min ≤ rowDeg A i) (hk : k+1 ≤ F)
    (hz : ∀ B : BinMatrix (k+1) N, K33Free B → weight B ≤ Z_k1) :
    let E := weight (prefixMat A k (by omega))
    let x := rowDeg A ⟨k,hk⟩
    r_min ≤ x ∧ (∀ _ : k > 0, x ≤ rowDeg A ⟨k-1, by omega⟩) ∧
      E+x ≤ Z_k1 ∧ E+x+r_min*(F-k-1) ≤ T ∧ T ≤ E+(F-k)*x := by
  dsimp only
  have hstep : weight (prefixMat A (k+1) hk) =
      weight (prefixMat A k (by omega)) + rowDeg A ⟨k,hk⟩ := rfl
  have hpred := splitWeight A hk
  have hcur := splitWeight A (k := k) (by omega)
  have hlo : sumFin (F-(k+1)) (fun _ => r_min) ≤ weight (suffixMat A (k+1)) := by
    apply sumFin_le_sumFin
    intro i
    exact hr ⟨k+1+i.val, by have := i.isLt; omega⟩
  have hhi : weight (suffixMat A k) ≤ sumFin (F-k) (fun _ => rowDeg A ⟨k,hk⟩) := by
    apply sumFin_le_sumFin
    intro i
    exact hn _ ⟨k+i.val, by have := i.isLt; omega⟩ (by show k ≤ k+i.val; omega)
  rw [sumFin_const, Nat.mul_comm] at hlo
  rw [sumFin_const] at hhi
  have hdiff : F-(k+1) = F-k-1 := by omega
  have hmul := congrArg (r_min * ·) hdiff
  have := hz _ (prefix_k33Free hfree hk)
  exact ⟨hr _, fun _ => hn _ _ (by show k-1 ≤ k; omega), by omega, by omega, by omega⟩

theorem prefix_ceiling {A : BinMatrix F N} (h : K33Free A) (hk : k ≤ F)
    (hz : ∀ B : BinMatrix k N, K33Free B → weight B ≤ Z) :
    weight (prefixMat A k hk) ≤ Z := hz _ (prefix_k33Free h hk)

/-- The intermediate-prefix test in the loop over j in bound_ok. -/
theorem intermediate_prefix_bound (A : BinMatrix F N) (hn : NonIncreasingRows A)
    (hfree : K33Free A) (hkj : k ≤ j) (hj : j ≤ F)
    (hd : ∀ i : Fin F, k ≤ i.val → rowDeg A i ≤ d)
    (hz : ∀ B : BinMatrix j N, K33Free B → weight B ≤ Z) :
    let E := weight (prefixMat A k (Nat.le_trans hkj hj))
    let Ej := min (E + (j-k)*d) Z
    weight A ≤ Ej + (F-j) * (if j = 0 then d else min d (Ej / j)) := by
  let B := prefixMat A j hj
  have hu : weight (suffixMat B k) ≤ (j-k)*d := by
    rw [← sumFin_const]
    apply sumFin_le_sumFin
    intro i
    exact hd ⟨k+i.val, by have := i.isLt; omega⟩ (by simp)
  let Ej := min (weight (prefixMat A k (Nat.le_trans hkj hj)) + (j-k)*d) Z
  have he : weight B ≤ Ej := by
    apply Nat.le_min.mpr
    refine ⟨?_, prefix_ceiling hfree hj hz⟩
    rw [splitWeight B hkj]
    exact Nat.add_le_add_left hu _
  have ht : weight (suffixMat A j) ≤ (F-j)*(if j = 0 then d else min d (Ej / j)) := by
    rw [← sumFin_const]
    apply sumFin_le_sumFin
    intro i
    let p : Fin F := ⟨j+i.val, by have := i.isLt; omega⟩
    change rowDeg A p ≤ _
    have hp : k ≤ p.val := by dsimp [p]; omega
    split
    · exact hd p hp
    · rename_i hpos
      apply Nat.le_min.mpr
      refine ⟨hd p hp, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      have hl : sumFin j (fun _ => rowDeg A p) ≤ weight B := by
        apply sumFin_le_sumFin
        intro u
        exact hn ⟨u.val, by have := u.isLt; omega⟩ p
          (by change u.val ≤ j+i.val; have := u.isLt; omega)
      rw [sumFin_const, Nat.mul_comm] at hl
      exact Nat.le_trans hl he
  rw [splitWeight A hj]
  exact Nat.add_le_add he ht

theorem two_col_floor {M : BinMatrix F (N+2)} (hf : K33Free M)
    (hz : ∀ B : BinMatrix F N, K33Free B → weight B ≤ Z)
    (a : Fin (N+2)) (b : Fin (N+1)) :
    weight M - Z ≤ colDeg M a + colDeg M (skipFin a b) := by
  have h₁ := weight_delCol M a
  have h₂ := weight_delCol (delCol M a) b
  have hu := hz _ (k33Free_delCol (k33Free_delCol hf a) b)
  change _ + colDeg M (skipFin a b) = _ at h₂
  omega

theorem two_col_reachability (A : BinMatrix F N) (hk : k ≤ F) (a b : Fin N)
    (h : L ≤ colDeg A a + colDeg A b) :
    L ≤ (colDeg (prefixMat A k hk) a + (F-k)) +
        (colDeg (prefixMat A k hk) b + (F-k)) := by
  have bound (u : Fin N) := Nat.add_le_add_left (colDeg_le (suffixMat A k) u)
    (colDeg (prefixMat A k hk) u)
  rw [splitCol A hk a, splitCol A hk b] at h
  exact Nat.le_trans h (Nat.add_le_add (bound a) (bound b))

/-- Sum over the half-open interval [lo, hi). -/
def sumRange (lo hi : Nat) (f : Nat → Nat) : Nat :=
  ((List.range' lo (hi - lo)).map f).sum

def floorCost (cd : Fin n → Nat) (c_min : Nat) : Nat :=
  sumFin n fun j => choose3 (max (cd j) c_min)

theorem marginal_decomposition {lo hi : Nat} (h : lo ≤ hi) :
    choose3 hi = choose3 lo + sumRange lo hi choose2 := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  clear h
  induction d with
  | zero => simp [sumRange]
  | succ d ih =>
    rw [show lo + (d + 1) = (lo + d) + 1 by omega, choose3_succ, ih]
    simp [sumRange, List.range'_concat, Nat.add_assoc]

/-- Each column contributes one marginal per admissible unit increase.
    Equal costs from different steps retain their multiplicity. -/
def marginalCosts : (n : Nat) → (Fin n → Nat) → (Fin n → Nat) → List Nat
  | 0, _, _ => []
  | n + 1, lo, hi =>
    marginalCosts n (fun j => lo j.castSucc) (fun j => hi j.castSucc) ++
      (List.range' (lo (Fin.last n)) (hi (Fin.last n) - lo (Fin.last n))).map choose2

def greedyCost (lo cap : Fin n → Nat) (q : Nat) : Nat :=
  (((marginalCosts n lo cap).mergeSort).take q).sum

private theorem marginalCosts_length (lo hi : Fin n → Nat) :
    (marginalCosts n lo hi).length = sumFin n (fun j => hi j - lo j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [marginalCosts, sumFin, ih]

private theorem marginalCosts_sum (lo hi : Fin n → Nat) (h : ∀ j, lo j ≤ hi j) :
    (marginalCosts n lo hi).sum = sumFin n (fun j => choose3 (hi j) - choose3 (lo j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [marginalCosts, List.sum_append_nat, sumFin]
    rw [ih _ _ (fun j => h j.castSucc)]
    exact congrArg (_ + ·) (show sumRange _ _ choose2 = _ by
      have hm := marginal_decomposition (h (Fin.last n))
      omega)

private theorem marginalCosts_sublist (lo hi cap : Fin n → Nat) (h : ∀ j, hi j ≤ cap j) :
    (marginalCosts n lo hi).Sublist (marginalCosts n lo cap) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    apply List.Sublist.append (ih _ _ _ (fun j => h j.castSucc))
    apply List.Sublist.map
    exact List.range'_sublist_right.mpr (Nat.sub_le_sub_right (h _) _)

private theorem sorted_take_le {xs ys : List Nat} (h : ys.Sublist xs)
    (hs : xs.Pairwise (· ≤ ·)) (hq : q ≤ ys.length) :
    (xs.take q).sum ≤ ys.sum := by
  induction q generalizing xs ys with
  | zero => simp
  | succ q ih =>
    cases ys with
    | nil => simp at hq
    | cons y ys =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
        have hmem : y ∈ x :: xs := h.subset (by simp)
        have hxy : x ≤ y := by
          rcases List.mem_cons.mp hmem with he | he
          · omega
          · exact (List.pairwise_cons.mp hs).1 _ he
        have htail := ih h.of_cons_cons (List.pairwise_cons.mp hs).2 (by simpa using hq)
        simp only [List.take_succ_cons, List.sum_cons]
        omega

theorem greedy_optimality {cd final_d cap : Fin n → Nat} {c_min q : Nat}
    (h : ∀ j, cd j ≤ final_d j ∧ c_min ≤ final_d j ∧ final_d j ≤ cap j)
    (hq : q ≤ sumFin n (fun j => final_d j - max (cd j) c_min)) :
    greedyCost (fun j => max (cd j) c_min) cap q ≤
      sumFin n (fun j => choose3 (final_d j) - choose3 (max (cd j) c_min)) := by
  let lo j := max (cd j) c_min
  let all := marginalCosts n lo cap
  let selected := marginalCosts n lo final_d
  have hl : ∀ j, lo j ≤ final_d j := fun j => Nat.max_le.mpr ⟨(h j).1, (h j).2.1⟩
  have hsub : selected.Sublist all := marginalCosts_sublist _ _ _ fun j => (h j).2.2
  obtain ⟨ys, hp, hys⟩ := List.exists_perm_sublist hsub (List.mergeSort_perm all _).symm
  have hs : all.mergeSort.Pairwise (· ≤ ·) := by
    simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) all)
  have hlen : q ≤ ys.length := by
    rw [hp.length_eq, marginalCosts_length]
    exact hq
  have ht := sorted_take_le hys hs hlen
  rw [hp.sum_nat, marginalCosts_sum lo final_d hl] at ht
  exact ht

theorem floor_greedy_budget {A : BinMatrix F n} (hA : K33Free A)
    {cd cap : Fin n → Nat} {c_min q : Nat}
    (h : ∀ j, cd j ≤ colDeg A j ∧ c_min ≤ colDeg A j ∧ colDeg A j ≤ cap j)
    (hq : q ≤ sumFin n (fun j => colDeg A j - max (cd j) c_min)) :
    floorCost cd c_min + greedyCost (fun j => max (cd j) c_min) cap q ≤ 2 * choose3 F := by
  have hg := greedy_optimality h hq
  have hb := triple_budget_bound A hA
  unfold floorCost
  apply Nat.le_trans (Nat.add_le_add_left hg _)
  rw [← sumFin_add]
  apply Nat.le_trans (sumFin_le_sumFin _) hb
  intro j
  have hl := choose3_mono (Nat.max_le.mpr ⟨(h j).1, (h j).2.1⟩)
  omega
end Zarankiewicz