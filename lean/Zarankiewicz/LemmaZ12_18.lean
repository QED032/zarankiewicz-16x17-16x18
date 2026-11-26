import Zarankiewicz.Basic
import Zarankiewicz.Witnesses

namespace Zarankiewicz

private def rows12 : Fin 12 → Nat := fun i =>
  #v[83692, 11507, 76596, 29966, 51622, 45786, 34619, 70045, 23125, 105542, 122985, 130945][i]

def M12x17 : BinMatrix 12 17 := bitMatrix 17 rows12

theorem M12x17_weight : weight M12x17 = 103 := by decide +kernel

theorem M12x17_k33Free : K33Free M12x17 :=
  k33Free_of_bitmask_check rows12 (by decide +kernel)

def appendCol (M : BinMatrix m n) (col : Fin m → Bool) : BinMatrix m (n + 1) :=
  fun i => Fin.lastCases (col i) (M i)

/-- Each certificate gives a row triple already appearing in two old columns. -/
private structure Block where
  a : Fin 12
  b : Fin 12
  c : Fin 12
  x : Fin 17
  y : Fin 17

private def blocks : List Block := [
  ⟨0, 1, 4, 5, 7⟩,
  ⟨2, 3, 7, 2, 8⟩,
  ⟨5, 6, 8, 4, 9⟩,
  ⟨9, 10, 11, 15, 16⟩,
  ⟨0, 2, 6, 5, 9⟩,
  ⟨1, 3, 5, 1, 13⟩,
  ⟨4, 7, 11, 7, 8⟩,
  ⟨0, 8, 9, 2, 6⟩,
  ⟨1, 8, 10, 0, 6⟩,
  ⟨2, 4, 9, 2, 11⟩,
  ⟨3, 6, 11, 8, 10⟩,
  ⟨0, 5, 10, 3, 6⟩,
  ⟨1, 6, 7, 0, 4⟩,
  ⟨2, 5, 11, 9, 13⟩,
  ⟨3, 4, 8, 2, 14⟩,
  ⟨4, 6, 10, 5, 15⟩,
  ⟨3, 7, 9, 2, 12⟩,
  ⟨2, 7, 8, 2, 4⟩,
  ⟨0, 1, 11, 7, 10⟩,
  ⟨4, 5, 9, 1, 15⟩,
  ⟨1, 2, 10, 5, 13⟩,
  ⟨0, 3, 10, 3, 14⟩,
  ⟨1, 8, 9, 6, 11⟩,
  ⟨0, 5, 7, 3, 7⟩,
  ⟨3, 5, 10, 3, 13⟩,
  ⟨0, 8, 10, 6, 14⟩,
  ⟨2, 6, 8, 4, 9⟩,
  ⟨2, 5, 6, 4, 9⟩]

private def Block.valid (t : Block) : Bool :=
  decide (t.a < t.b ∧ t.b < t.c ∧ t.x < t.y) &&
    M12x17 t.a t.x && M12x17 t.b t.x && M12x17 t.c t.x &&
    M12x17 t.a t.y && M12x17 t.b t.y && M12x17 t.c t.y

private theorem valid_blocks : blocks.all Block.valid = true := by decide +kernel

private def Block.hit (s : Nat) (t : Block) : Bool :=
  s.testBit t.a.val && s.testBit t.b.val && s.testBit t.c.val

/-- Low bits encode the chosen rows in their original order. -/
private def encodeCol : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, col =>
    let lo := encodeCol n (fun i => col i.castSucc)
    if col (Fin.last n) then 2^n + lo else lo

private theorem encode_lt (col : Fin n → Bool) : encodeCol n col < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := ih (fun i => col i.castSucc)
    simp only [encodeCol, Nat.pow_succ]
    split <;> omega

private theorem encode_bit (col : Fin n → Bool) (i : Fin n) :
    (encodeCol n col).testBit i.val = col i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h := Nat.testBit_lt_two_pow (encode_lt (fun j : Fin n => col j.castSucc))
      simp only [encodeCol, Fin.val_last]
      split <;> simp_all [Nat.testBit_two_pow_add_eq]
    · have h := ih (fun j => col j.castSucc) j
      simp only [encodeCol, Fin.val_castSucc]
      split <;> simpa only [Nat.testBit_two_pow_add_gt j.isLt] using h

/-- Traverse all masks, updating the Hamming weight once per branch. -/
private def checkMasks : Nat → Nat → Nat → Bool
  | 0, s, w => w != 6 || blocks.any (Block.hit s)
  | n+1, s, w => checkMasks n s w && checkMasks n (s + 2^n) (w+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem mask_table : checkMasks 12 0 0 = true := by decide +kernel

private theorem checkMasks_sound (col : Fin n → Bool) (s w : Nat)
    (ht : checkMasks n s w = true) (hw : w + sumFin n (fun i => b2n (col i)) = 6) :
    blocks.any (Block.hit (s + encodeCol n col)) = true := by
  induction n generalizing s w with
  | zero =>
    have h : w = 6 := by simpa only [sumFin, Nat.add_zero] using hw
    simpa [checkMasks, h, encodeCol] using ht
  | succ n ih =>
    simp only [checkMasks, Bool.and_eq_true] at ht
    obtain ⟨h0,h1⟩ := ht
    simp only [sumFin] at hw
    cases hb : col (Fin.last n) with
    | false =>
      rw [hb] at hw
      change w + (sumFin n (fun i : Fin n => b2n (col i.castSucc)) + 0) = 6 at hw
      simpa [encodeCol, hb] using ih (fun i => col i.castSucc) s w h0 hw
    | true =>
      rw [hb] at hw
      change w + (sumFin n (fun i : Fin n => b2n (col i.castSucc)) + 1) = 6 at hw
      simpa [encodeCol, hb, Nat.add_assoc] using
        ih (fun i => col i.castSucc) (s + 2^n) (w+1) h1 (by omega)

private theorem column_block (col : Fin 12 → Bool) (hc : sumFin 12 (fun i => b2n (col i)) = 6) :
    ∃ t ∈ blocks, col t.a = true ∧ col t.b = true ∧ col t.c = true := by
  have hh := checkMasks_sound col 0 0 mask_table (by omega)
  rw [Nat.zero_add] at hh
  obtain ⟨t, ht, hits⟩ := List.any_eq_true.mp hh
  exact ⟨t, ht, by simpa [Block.hit, encode_bit, Bool.and_eq_true, and_assoc] using hits⟩

theorem M12x17_no_deg6_ext (col : Fin 12 → Bool)
    (hc : sumFin 12 (fun i => b2n (col i)) = 6) : HasK33 (appendCol M12x17 col) := by
  obtain ⟨t, ht, ha, hb, hc'⟩ := column_block col hc
  have hv := List.all_eq_true.mp valid_blocks t ht
  simp only [Block.valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
  obtain ⟨hab, hbc, hxy, hax, hbx, hcx, hay, hby, hcy⟩ := hv
  refine ⟨t.a, t.b, t.c, t.x.castSucc, t.y.castSucc, Fin.last 17, hab, hbc, hxy,
    Fin.castSucc_lt_last _, ?_⟩
  simpa [appendCol] using And.intro hax ⟨hay, ha, hbx, hby, hb, hcx, hcy, hc'⟩

/-- Row and column permutations carrying the entries of the second matrix to the first. -/
def MatrixIso {m n : Nat} (A B : BinMatrix m n) : Prop :=
  ∃ (r ri : Fin m → Fin m) (c ci : Fin n → Fin n),
    (∀ i, ri (r i) = i) ∧ (∀ i, r (ri i) = i) ∧
    (∀ j, ci (c j) = j) ∧ (∀ j, c (ci j) = j) ∧
    ∀ i j, A (r i) (c j) = B i j

private theorem sum_point {n : Nat} (p : Fin n) (v : Nat) :
    sumFin n (fun i => if i = p then v else 0) = v := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    rw [sumFin_skipFin p]
    simp [skipFin_ne, sumFin_zero]

private theorem sum_perm {n : Nat} (f : Fin n → Nat) (r ri : Fin n → Fin n)
    (hl : ∀ i, ri (r i) = i) (hr : ∀ i, r (ri i) = i) :
    sumFin n (fun i => f (r i)) = sumFin n f := by
  let g (i j : Fin n) := if j = r i then f j else 0
  calc
    _ = sumFin n (fun i => sumFin n (g i)) := by
      apply sumFin_eq_of_eq
      intro i
      rw [← sum_point (r i) (f (r i))] at *
      apply sumFin_eq_of_eq
      intro j
      by_cases h : j = r i <;> simp [g, h]
    _ = _ := sumFin_comm g
    _ = _ := by
      apply sumFin_eq_of_eq
      intro j
      have eq (i : Fin n) : j = r i ↔ i = ri j := by
        constructor
        · intro h; rw [h, hl]
        · intro h; rw [h, hr]
      simpa only [g, eq] using sum_point (ri j) (f j)

private theorem sort_three {n : Nat} (P : Fin n → Prop) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : P a) (hb : P b) (hc : P c) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ P i ∧ P j ∧ P k := by
  by_cases h : a < b
  · by_cases h' : b < c
    · exact ⟨a,b,c,h,h',ha,hb,hc⟩
    · by_cases h'' : a < c
      · exact ⟨a,c,b,h'',by omega,ha,hc,hb⟩
      · exact ⟨c,a,b,by omega,h,hc,ha,hb⟩
  · by_cases h' : a < c
    · exact ⟨b,a,c,by omega,h',hb,ha,hc⟩
    · by_cases h'' : b < c
      · exact ⟨b,c,a,h'',by omega,hb,hc,ha⟩
      · exact ⟨c,b,a,by omega,by omega,hc,hb,ha⟩

private theorem skip_inj {n : Nat} (p : Fin (n+1)) {i j : Fin n}
    (h : skipFin p i = skipFin p j) : i = j := by
  by_cases hij : i < j
  · have := skipFin_strictMono p hij; omega
  · by_cases hji : j < i
    · have := skipFin_strictMono p hji; omega
    · omega

/-- At weight 109, deleting a minimum column forces equality in the 12 × 17 bound.
    Under the stated classification the deleted degree-six column hits a blocking triple. -/
theorem z_12_18_le_108
    (hmax : ∀ A : BinMatrix 12 17, K33Free A → weight A ≤ 103)
    (hiso : ∀ A : BinMatrix 12 17, K33Free A → weight A = 103 → MatrixIso A M12x17)
    (M : BinMatrix 12 18) (hM : K33Free M) : weight M ≤ 108 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨B, hf, hw⟩ := exists_exact_weight_k33Free (T := 109) hM (by omega)
  obtain ⟨p, hp⟩ := exists_le_avg (by decide : 0 < 18) (colDeg B)
  rw [← weight_eq_sum_colDeg, hw] at hp
  have hd := k33Free_delCol hf p
  have hu := hmax _ hd
  have he := weight_delCol B p
  obtain ⟨r, ri, c, ci, rl, rr, cl, _, entries⟩ := hiso _ hd (by omega)
  let col (i : Fin 12) := B (r i) p
  have hwcol : sumFin 12 (fun i => b2n (col i)) = 6 := by
    have heq := sum_perm (fun i => b2n (B i p)) r ri rl rr
    change sumFin 12 (fun i => b2n (col i)) = colDeg B p at heq
    omega
  obtain ⟨t, ht, ha, hb, hc⟩ := column_block col hwcol
  have hv := List.all_eq_true.mp valid_blocks t ht
  simp only [Block.valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
  obtain ⟨hab, hbc, hxy, hax, hbx, hcx, hay, hby, hcy⟩ := hv
  let u := skipFin p (c t.x)
  let v := skipFin p (c t.y)
  have huv : u ≠ v := by
    intro e
    have ce := congrArg ci (skip_inj p e)
    simp only [cl] at ce
    omega
  let P (j : Fin 18) := B (r t.a) j = true ∧ B (r t.b) j = true ∧ B (r t.c) j = true
  obtain ⟨x,y,z,hXY,hYZ,X,Y,Z⟩ := sort_three P huv (skipFin_ne p _) (skipFin_ne p _)
    ⟨(entries _ _).trans hax, (entries _ _).trans hbx, (entries _ _).trans hcx⟩
    ⟨(entries _ _).trans hay, (entries _ _).trans hby, (entries _ _).trans hcy⟩ ⟨ha,hb,hc⟩
  let Q (i : Fin 12) := B i x = true ∧ B i y = true ∧ B i z = true
  have inj {i j : Fin 12} (e : r i = r j) : i = j := by simpa only [rl] using congrArg ri e
  obtain ⟨a,b,c',hab',hbc',A,C,D⟩ := sort_three Q
    (fun e => (by omega : t.a ≠ t.b) (inj e))
    (fun e => (by omega : t.b ≠ t.c) (inj e))
    (fun e => (by omega : t.a ≠ t.c) (inj e))
    ⟨X.1,Y.1,Z.1⟩ ⟨X.2.1,Y.2.1,Z.2.1⟩ ⟨X.2.2,Y.2.2,Z.2.2⟩
  exact hf ⟨a,b,c',x,y,z,hab',hbc',hXY,hYZ,A.1,A.2.1,A.2.2,C.1,C.2.1,C.2.2,D⟩

end Zarankiewicz
