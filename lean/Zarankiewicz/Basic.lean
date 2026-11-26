/-
  Zarankiewicz/Basic.lean
  Core definitions, double counting, hereditary exact-weight reduction,
  and minimum-line deletion lemmas for K_{3,3}-free binary matrices.
  Zero external dependencies (pure Lean 4.36.0), complete proofs.
-/

namespace Zarankiewicz

/-- An `m × n` binary matrix represented as a function `Fin m → Fin n → Bool`. -/
abbrev BinMatrix (m n : Nat) := Fin m → Fin n → Bool

/-- Order-preserving embedding `Fin k ↪ Fin (k + 1)` omitting `p`. -/
def skipFin {k : Nat} (p : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_ne {k : Nat} (p : Fin (k + 1)) (i : Fin k) : skipFin p i ≠ p := by
  intro heq
  unfold skipFin at heq
  split at heq
  · have hv := congrArg Fin.val heq; simp at hv; omega
  · have hv := congrArg Fin.val heq; simp at hv; omega

theorem skipFin_strictMono {k : Nat} (p : Fin (k + 1)) {a b : Fin k} (h : a < b) :
    skipFin p a < skipFin p b := by
  unfold skipFin
  simp only [Fin.lt_def] at h ⊢
  split <;> split <;> simp_all <;> omega

/-- Sum of `f` over `0, 1, ..., k - 1`. -/
def sumFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f i.castSucc) + f (Fin.last k)

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add {k : Nat} (f g : Fin k → Nat) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_le_sumFin {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem sumFin_const (k c : Nat) : sumFin k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp [sumFin, ih, Nat.succ_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_eq_of_eq {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih (fun i => h i.castSucc), h (Fin.last k)]

/-- Extracting one term from `sumFin` using `skipFin`. -/
theorem sumFin_skipFin {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → Nat) :
    sumFin (k + 1) f = sumFin k (fun i => f (skipFin p i)) + f p := by
  induction k with
  | zero =>
    have hp : p = Fin.last 0 := by apply Fin.ext; omega
    subst hp
    rfl
  | succ k ih =>
    by_cases hlast : p.val = k + 1
    · have hp : p = Fin.last (k + 1) := Fin.ext hlast
      subst hp
      show sumFin (k + 1) (fun i => f i.castSucc) + f (Fin.last (k + 1)) =
           sumFin (k + 1) (fun i => f (skipFin (Fin.last (k + 1)) i)) + f (Fin.last (k + 1))
      congr 1
      apply sumFin_eq_of_eq
      intro i
      congr 1
      apply Fin.ext
      unfold skipFin
      have : i.val < (Fin.last (k + 1)).val := i.isLt
      split <;> simp_all [Fin.castSucc, Fin.last]
    · have hlt : p.val < k + 1 := by omega
      let p' : Fin (k + 1) := ⟨p.val, hlt⟩
      have hp_eq : p = p'.castSucc := Fin.ext rfl
      rw [hp_eq]
      show sumFin (k + 1) (fun i => f i.castSucc) + f (Fin.last (k + 1)) =
           (sumFin k (fun i => f (skipFin p'.castSucc i.castSucc)) + f (skipFin p'.castSucc (Fin.last k))) +
           f p'.castSucc
      have hsub := ih p' (fun i => f i.castSucc)
      rw [hsub]
      have hlast_eq : skipFin p'.castSucc (Fin.last k) = Fin.last (k + 1) := by
        apply Fin.ext
        unfold skipFin
        split <;> simp_all [Fin.last, Fin.castSucc] <;> omega
      rw [hlast_eq]
      have hcast_eq : sumFin k (fun i => f (skipFin p'.castSucc i.castSucc)) =
                      sumFin k (fun i => f (skipFin p' i).castSucc) := by
        apply sumFin_eq_of_eq
        intro i
        congr 1
        apply Fin.ext
        unfold skipFin
        split <;> split <;> simp_all [Fin.castSucc] <;> omega
      rw [hcast_eq]
      omega

/-- Every nonempty finite sequence has an element `≤` the floor average. -/
theorem exists_le_avg {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ i : Fin k, k * f i ≤ sumFin k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨Fin.last 0, ?_⟩
      simp [sumFin]
    | succ k' =>
      have hk' : 0 < k' + 1 := Nat.succ_pos k'
      obtain ⟨i₀, hi₀⟩ := ih hk' (fun i => f i.castSucc)
      have hsum : sumFin (k' + 1 + 1) f = sumFin (k' + 1) (fun i => f i.castSucc) + f (Fin.last (k' + 1)) := rfl
      rw [hsum]
      by_cases hle : f (Fin.last (k' + 1)) ≤ f i₀.castSucc
      · refine ⟨Fin.last (k' + 1), ?_⟩
        have h1 : (k' + 1) * f (Fin.last (k' + 1)) ≤ (k' + 1) * f i₀.castSucc :=
          Nat.mul_le_mul_left (k' + 1) hle
        have h2 : (k' + 1 + 1) * f (Fin.last (k' + 1)) =
                  (k' + 1) * f (Fin.last (k' + 1)) + f (Fin.last (k' + 1)) := by
          rw [Nat.succ_mul]
        omega
      · refine ⟨i₀.castSucc, ?_⟩
        have h2 : (k' + 1 + 1) * f i₀.castSucc = (k' + 1) * f i₀.castSucc + f i₀.castSucc := by
          rw [Nat.succ_mul]
        omega

/-- Indicator function `Bool → Nat`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

/-- Row degree of row `i`. -/
def rowDeg {m n : Nat} (M : BinMatrix m n) (i : Fin m) : Nat :=
  sumFin n (fun j => b2n (M i j))

/-- Column degree of column `j`. -/
def colDeg {m n : Nat} (M : BinMatrix m n) (j : Fin n) : Nat :=
  sumFin m (fun i => b2n (M i j))

/-- Total number of `1`-entries (weight) of matrix `M`. -/
def weight {m n : Nat} (M : BinMatrix m n) : Nat :=
  sumFin m (fun i => rowDeg M i)

theorem weight_eq_sum_colDeg {m n : Nat} (M : BinMatrix m n) :
    weight M = sumFin n (fun j => colDeg M j) := by
  unfold weight rowDeg colDeg
  exact sumFin_comm (fun i j => b2n (M i j))

theorem rowDeg_le {m n : Nat} (M : BinMatrix m n) (i : Fin m) : rowDeg M i ≤ n := by
  unfold rowDeg
  have h := sumFin_le_sumFin (k := n) (f := fun j => b2n (M i j)) (g := fun _ => 1)
              (fun j => b2n_le_one (M i j))
  rw [sumFin_const, Nat.mul_one] at h
  exact h

theorem colDeg_le {m n : Nat} (M : BinMatrix m n) (j : Fin n) : colDeg M j ≤ m := by
  unfold colDeg
  have h := sumFin_le_sumFin (k := m) (f := fun i => b2n (M i j)) (g := fun _ => 1)
              (fun i => b2n_le_one (M i j))
  rw [sumFin_const, Nat.mul_one] at h
  exact h

/-- `M` contains an all-ones `3 × 3` submatrix (`K_{3,3}`). -/
def HasK33 {m n : Nat} (M : BinMatrix m n) : Prop :=
  ∃ i₁ i₂ i₃ : Fin m, ∃ j₁ j₂ j₃ : Fin n,
    i₁ < i₂ ∧ i₂ < i₃ ∧ j₁ < j₂ ∧ j₂ < j₃ ∧
    M i₁ j₁ = true ∧ M i₁ j₂ = true ∧ M i₁ j₃ = true ∧
    M i₂ j₁ = true ∧ M i₂ j₂ = true ∧ M i₂ j₃ = true ∧
    M i₃ j₁ = true ∧ M i₃ j₂ = true ∧ M i₃ j₃ = true

/-- `M` is `K_{3,3}`-free (contains no all-ones `3 × 3` submatrix). -/
def K33Free {m n : Nat} (M : BinMatrix m n) : Prop := ¬ HasK33 M

/-- Transpose of an `m × n` binary matrix. -/
def transpose {m n : Nat} (M : BinMatrix m n) : BinMatrix n m :=
  fun j i => M i j

theorem weight_transpose {m n : Nat} (M : BinMatrix m n) :
    weight (transpose M) = weight M := by
  rw [weight_eq_sum_colDeg]
  rfl

theorem k33Free_transpose {m n : Nat} {M : BinMatrix m n} (h : K33Free M) :
    K33Free (transpose M) := by
  intro ⟨j₁, j₂, j₃, i₁, i₂, i₃, hj₁, hj₂, hi₁, hi₂, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact h ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi₁, hi₂, hj₁, hj₂, h11, h21, h31, h12, h22, h32, h13, h23, h33⟩

/-- Monotonicity: turning off entries preserves `K33Free`. -/
theorem k33Free_of_le {m n : Nat} {M M' : BinMatrix m n}
    (hfree : K33Free M) (hle : ∀ i j, M' i j = true → M i j = true) :
    K33Free M' := by
  intro ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi₁, hi₂, hj₁, hj₂, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact hfree ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi₁, hi₂, hj₁, hj₂,
    hle _ _ h11, hle _ _ h12, hle _ _ h13,
    hle _ _ h21, hle _ _ h22, hle _ _ h23,
    hle _ _ h31, hle _ _ h32, hle _ _ h33⟩

/-- Matrix with entry `(i₀, j₀)` cleared to `false`. -/
def clearEntry {m n : Nat} (M : BinMatrix m n) (i₀ : Fin m) (j₀ : Fin n) : BinMatrix m n :=
  fun i j => if i = i₀ ∧ j = j₀ then false else M i j

theorem k33Free_clearEntry {m n : Nat} {M : BinMatrix m n} (h : K33Free M)
    (i₀ : Fin m) (j₀ : Fin n) : K33Free (clearEntry M i₀ j₀) := by
  apply k33Free_of_le h
  intro i j hij
  unfold clearEntry at hij
  split at hij
  · cases hij
  · exact hij

theorem exists_true_of_weight_pos {m n : Nat} (M : BinMatrix m n) (hw : 0 < weight M) :
    ∃ i : Fin m, ∃ j : Fin n, M i j = true := by
  have aux : ∀ {k : Nat} (f : Fin k → Nat), 0 < sumFin k f → ∃ i : Fin k, 0 < f i := by
    intro k f hf
    induction k with
    | zero => simp [sumFin] at hf
    | succ k ih =>
      simp only [sumFin] at hf
      by_cases hlast : 0 < f (Fin.last k)
      · exact ⟨Fin.last k, hlast⟩
      · have hprev : 0 < sumFin k (fun i => f i.castSucc) := by omega
        obtain ⟨i, hi⟩ := ih (fun i => f i.castSucc) hprev
        exact ⟨i.castSucc, hi⟩
  obtain ⟨i, hi⟩ := aux (rowDeg M) hw
  obtain ⟨j, hj⟩ := aux (fun j => b2n (M i j)) hi
  refine ⟨i, j, ?_⟩
  cases h : M i j
  · simp [b2n, h] at hj
  · rfl

theorem weight_clearEntry {m n : Nat} (M : BinMatrix m n) (i₀ : Fin m) (j₀ : Fin n)
    (h1 : M i₀ j₀ = true) :
    weight (clearEntry M i₀ j₀) + 1 = weight M := by
  cases m with
  | zero => exact Fin.elim0 i₀
  | succ m' =>
    cases n with
    | zero => exact Fin.elim0 j₀
    | succ n' =>
      unfold weight
      rw [sumFin_skipFin i₀, sumFin_skipFin i₀]
      have hother : sumFin m' (fun i => rowDeg (clearEntry M i₀ j₀) (skipFin i₀ i)) =
                    sumFin m' (fun i => rowDeg M (skipFin i₀ i)) := by
        apply sumFin_eq_of_eq
        intro i
        unfold rowDeg
        apply sumFin_eq_of_eq
        intro j
        have hne : skipFin i₀ i ≠ i₀ := skipFin_ne i₀ i
        simp [clearEntry, hne]
      rw [hother]
      have hrow : rowDeg (clearEntry M i₀ j₀) i₀ + 1 = rowDeg M i₀ := by
        unfold rowDeg
        rw [sumFin_skipFin j₀, sumFin_skipFin j₀]
        have hcolother : sumFin n' (fun j => b2n (clearEntry M i₀ j₀ i₀ (skipFin j₀ j))) =
                         sumFin n' (fun j => b2n (M i₀ (skipFin j₀ j))) := by
          apply sumFin_eq_of_eq
          intro j
          have hne : skipFin j₀ j ≠ j₀ := skipFin_ne j₀ j
          simp [clearEntry, hne]
        rw [hcolother]
        simp [clearEntry, b2n, h1]
      omega

/-- **Exact-weight reduction (justifies setting `Z[F] = T` in exhaustive search):**
    Any `K_{3,3}`-free matrix with weight `≥ T` can be pruned to a `K_{3,3}`-free matrix
    of weight *exactly* `T`. -/
theorem exists_exact_weight_k33Free {m n T : Nat} {M : BinMatrix m n}
    (hfree : K33Free M) (hge : T ≤ weight M) :
    ∃ M' : BinMatrix m n, K33Free M' ∧ weight M' = T := by
  have aux : ∀ d : Nat, ∀ M : BinMatrix m n, K33Free M → weight M = T + d →
      ∃ M' : BinMatrix m n, K33Free M' ∧ weight M' = T := by
    intro d
    induction d with
    | zero =>
      intro M hM hw
      exact ⟨M, hM, by omega⟩
    | succ d ih =>
      intro M hM hw
      have hpos : 0 < weight M := by omega
      obtain ⟨i₀, j₀, h1⟩ := exists_true_of_weight_pos M hpos
      have hw' : weight (clearEntry M i₀ j₀) = T + d := by
        have hc := weight_clearEntry M i₀ j₀ h1
        omega
      exact ih (clearEntry M i₀ j₀) (k33Free_clearEntry hM i₀ j₀) hw'
  exact aux (weight M - T) M hfree (by omega)

/-- Delete row `p` from an `(m + 1) × n` matrix. -/
def delRow {m n : Nat} (M : BinMatrix (m + 1) n) (p : Fin (m + 1)) : BinMatrix m n :=
  fun i j => M (skipFin p i) j

/-- Delete column `q` from an `m × (n + 1)` matrix. -/
def delCol {m n : Nat} (M : BinMatrix m (n + 1)) (q : Fin (n + 1)) : BinMatrix m n :=
  fun i j => M i (skipFin q j)

theorem k33Free_delRow {m n : Nat} {M : BinMatrix (m + 1) n} (h : K33Free M) (p : Fin (m + 1)) :
    K33Free (delRow M p) := by
  intro ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi₁, hi₂, hj₁, hj₂, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact h ⟨skipFin p i₁, skipFin p i₂, skipFin p i₃, j₁, j₂, j₃,
    skipFin_strictMono p hi₁, skipFin_strictMono p hi₂, hj₁, hj₂,
    h11, h12, h13, h21, h22, h23, h31, h32, h33⟩

theorem k33Free_delCol {m n : Nat} {M : BinMatrix m (n + 1)} (h : K33Free M) (q : Fin (n + 1)) :
    K33Free (delCol M q) := by
  intro ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi₁, hi₂, hj₁, hj₂, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  exact h ⟨i₁, i₂, i₃, skipFin q j₁, skipFin q j₂, skipFin q j₃,
    hi₁, hi₂, skipFin_strictMono q hj₁, skipFin_strictMono q hj₂,
    h11, h12, h13, h21, h22, h23, h31, h32, h33⟩

theorem weight_delRow {m n : Nat} (M : BinMatrix (m + 1) n) (p : Fin (m + 1)) :
    weight (delRow M p) + rowDeg M p = weight M := by
  unfold weight delRow rowDeg
  rw [sumFin_skipFin p]

theorem weight_delCol {m n : Nat} (M : BinMatrix m (n + 1)) (q : Fin (n + 1)) :
    weight (delCol M q) + colDeg M q = weight M := by
  rw [weight_eq_sum_colDeg, weight_eq_sum_colDeg]
  unfold delCol colDeg
  rw [sumFin_skipFin q]

/-- **Rule 1 (Row Degree Floor):** Every row of a `K_{3,3}`-free `(m+1)×n` matrix of weight `≥ T`
    has degree at least `T - Z_row`, where `Z_row` is any valid upper bound on `z(m, n; 3, 3)`. -/
theorem rowDeg_ge_of_upperBound {m n T Z_row : Nat}
    (hZ : ∀ M' : BinMatrix m n, K33Free M' → weight M' ≤ Z_row)
    {M : BinMatrix (m + 1) n} (hfree : K33Free M) (hT : T ≤ weight M) (p : Fin (m + 1)) :
    T - Z_row ≤ rowDeg M p := by
  have hdel := hZ (delRow M p) (k33Free_delRow hfree p)
  have hw := weight_delRow M p
  omega

/-- **Rule 1 (Column Degree Floor):** Every column of a `K_{3,3}`-free `m×(n+1)` matrix of weight `≥ T`
    has degree at least `T - Z_col`, where `Z_col` is any valid upper bound on `z(m, n; 3, 3)`. -/
theorem colDeg_ge_of_upperBound {m n T Z_col : Nat}
    (hZ : ∀ M' : BinMatrix m n, K33Free M' → weight M' ≤ Z_col)
    {M : BinMatrix m (n + 1)} (hfree : K33Free M) (hT : T ≤ weight M) (q : Fin (n + 1)) :
    T - Z_col ≤ colDeg M q := by
  have hdel := hZ (delCol M q) (k33Free_delCol hfree q)
  have hw := weight_delCol M q
  omega

/-- **Minimum-Column Deletion Lemma:**
    If `z(m, n; 3, 3) ≤ B` and `(U + 1) - (U + 1) / (n + 1) > B`, then `z(m, n + 1; 3, 3) ≤ U`. -/
theorem min_col_deletion_bound {m n B U : Nat}
    (hZ : ∀ M' : BinMatrix m n, K33Free M' → weight M' ≤ B)
    (hstep : B < (U + 1) - (U + 1) / (n + 1)) :
    ∀ M : BinMatrix m (n + 1), K33Free M → weight M ≤ U := by
  intro M hfree
  by_cases hle : weight M ≤ U
  · exact hle
  · exfalso
    have hge : U + 1 ≤ weight M := by omega
    obtain ⟨M', hfree', hw'⟩ := exists_exact_weight_k33Free hfree hge
    obtain ⟨q, hq⟩ := exists_le_avg (Nat.succ_pos n) (colDeg M')
    rw [← weight_eq_sum_colDeg, hw'] at hq
    have hq_div : colDeg M' q ≤ (U + 1) / (n + 1) := by
      have := Nat.div_le_div_right (c := n + 1) hq
      rw [Nat.mul_div_right _ (Nat.succ_pos n)] at this
      exact this
    have hdel := hZ (delCol M' q) (k33Free_delCol hfree' q)
    have hwd := weight_delCol M' q
    omega

/-- **Minimum-Row Deletion Lemma:**
    If `z(m, n; 3, 3) ≤ B` and `(U + 1) - (U + 1) / (m + 1) > B`, then `z(m + 1, n; 3, 3) ≤ U`. -/
theorem min_row_deletion_bound {m n B U : Nat}
    (hZ : ∀ M' : BinMatrix m n, K33Free M' → weight M' ≤ B)
    (hstep : B < (U + 1) - (U + 1) / (m + 1)) :
    ∀ M : BinMatrix (m + 1) n, K33Free M → weight M ≤ U := by
  intro M hfree
  have hZ' : ∀ M' : BinMatrix n m, K33Free M' → weight M' ≤ B := by
    intro M' hM'
    rw [← weight_transpose M']
    exact hZ (transpose M') (k33Free_transpose hM')
  have hres := min_col_deletion_bound hZ' hstep (transpose M) (k33Free_transpose hfree)
  rwa [weight_transpose] at hres

end Zarankiewicz
