import Zarankiewicz.Basic
import Zarankiewicz.Witnesses
import Zarankiewicz.PruningSoundness

namespace Zarankiewicz

abbrev UpperBound (m n b : Nat) : Prop :=
  ∀ A : BinMatrix m n, K33Free A → weight A ≤ b

theorem z_16_17_exact (h1617 : UpperBound 16 17 132) :
    (∃ M : BinMatrix 16 17, K33Free M ∧ weight M = 132) ∧ UpperBound 16 17 132 :=
  ⟨⟨witness16x17, witness_16_17_k33Free, witness_16_17_weight⟩, h1617⟩

theorem z_16_18_exact (h1618 : UpperBound 16 18 137) :
    (∃ M : BinMatrix 16 18, K33Free M ∧ weight M = 137) ∧ UpperBound 16 18 137 :=
  ⟨⟨witness16x18, witness_16_18_k33Free, witness_16_18_weight⟩, h1618⟩

theorem z_16_19_le_144 (h1618 : UpperBound 16 18 137) : UpperBound 16 19 144 :=
  min_col_deletion_bound h1618 (by decide)

theorem z_16_20_le_151 (h1618 : UpperBound 16 18 137) : UpperBound 16 20 151 :=
  min_col_deletion_bound (z_16_19_le_144 h1618) (by decide)

theorem z_16_21_le_158 (h1618 : UpperBound 16 18 137) : UpperBound 16 21 158 :=
  min_col_deletion_bound (z_16_20_le_151 h1618) (by decide)

theorem z_17_18_le_145 (h1618 : UpperBound 16 18 137) : UpperBound 17 18 145 :=
  min_row_deletion_bound h1618 (by decide)

theorem z_17_19_le_153 (h1618 : UpperBound 16 18 137) : UpperBound 17 19 153 :=
  min_row_deletion_bound (z_16_19_le_144 h1618) (by decide)

theorem z_18_18_le_153 (h1618 : UpperBound 16 18 137) : UpperBound 18 18 153 :=
  min_row_deletion_bound (z_17_18_le_145 h1618) (by decide)

theorem z_18_19_le_161 (h1618 : UpperBound 16 18 137) : UpperBound 18 19 161 :=
  min_col_deletion_bound (z_18_18_le_153 h1618) (by decide)

theorem z_19_19_le_169 (h1618 : UpperBound 16 18 137) : UpperBound 19 19 169 :=
  min_row_deletion_bound (z_18_19_le_161 h1618) (by decide)

private theorem z_19_20_le_177 (h1618 : UpperBound 16 18 137) : UpperBound 19 20 177 :=
  min_col_deletion_bound (z_19_19_le_169 h1618) (by decide)

theorem z_20_20_le_186 (h1618 : UpperBound 16 18 137) : UpperBound 20 20 186 :=
  min_row_deletion_bound (z_19_20_le_177 h1618) (by decide)

theorem z_17_17_le_140 (h1617 : UpperBound 16 17 132) : UpperBound 17 17 140 :=
  min_row_deletion_bound h1617 (by decide)

theorem z_16_20_le_150 (h1619 : UpperBound 16 19 143) : UpperBound 16 20 150 :=
  min_col_deletion_bound h1619 (by decide)

theorem z_16_21_le_157 (h1619 : UpperBound 16 19 143) : UpperBound 16 21 157 :=
  min_col_deletion_bound (z_16_20_le_150 h1619) (by decide)

theorem z_16_22_le_164 (h1619 : UpperBound 16 19 143) : UpperBound 16 22 164 :=
  min_col_deletion_bound (z_16_21_le_157 h1619) (by decide)

theorem z_17_19_le_151 (h1619 : UpperBound 16 19 143) : UpperBound 17 19 151 :=
  min_row_deletion_bound h1619 (by decide)

theorem z_18_19_le_159 (h1619 : UpperBound 16 19 143) : UpperBound 18 19 159 :=
  min_row_deletion_bound (z_17_19_le_151 h1619) (by decide)

theorem z_19_19_le_167 (h1619 : UpperBound 16 19 143) : UpperBound 19 19 167 :=
  min_row_deletion_bound (z_18_19_le_159 h1619) (by decide)

theorem z_19_20_le_175 (h1619 : UpperBound 16 19 143) : UpperBound 19 20 175 :=
  min_col_deletion_bound (z_19_19_le_167 h1619) (by decide)

theorem z_20_20_le_184 (h1619 : UpperBound 16 19 143) : UpperBound 20 20 184 :=
  min_row_deletion_bound (z_19_20_le_175 h1619) (by decide)

theorem z_15_19_le_139 (h1518 : UpperBound 15 18 132) : UpperBound 15 19 139 :=
  min_col_deletion_bound h1518 (by decide)

/-- In the transposed search the columns are the 16 rows of this matrix. -/
theorem t144_transposed_col_floor (h1518 : UpperBound 15 18 132)
    {M : BinMatrix 16 19} (hfree : K33Free M) (hw : 144 ≤ weight M) (i : Fin 16) :
    5 ≤ colDeg (transpose M) i :=
  rowDeg_ge_of_upperBound (z_15_19_le_139 h1518) hfree hw i

theorem ramsey_17_arithmetic : 2 * 74 + 140 < 17 * 17 := by decide

private theorem rectangle_bound (k n : Nat) : UpperBound k n (k * n) := by
  intro M _
  calc
    weight M ≤ sumFin k (fun _ => n) := sumFin_le_sumFin (rowDeg_le M)
    _ = k * n := sumFin_const k n

private theorem convex_bound_at {k n U : Nat} (t : Nat)
    (hstep : 2 * choose3 k + n * (choose2 t * t) <
      choose2 t * (U + 1) + n * choose3 t) : UpperBound k n U := by
  intro M hM
  have h := convex_weight_bound M hM t
  apply Nat.le_of_not_lt
  intro hlt
  have hm : choose2 t * (U + 1) ≤ choose2 t * weight M :=
    Nat.mul_le_mul_left (choose2 t) hlt
  omega

theorem z_1_16_le_16 : UpperBound 1 16 16 :=
  rectangle_bound 1 16

theorem z_2_16_le_32 : UpperBound 2 16 32 :=
  convex_bound_at 2 (by decide)

theorem z_3_16_le_34 : UpperBound 3 16 34 :=
  convex_bound_at 2 (by decide)

theorem z_4_16_le_40 : UpperBound 4 16 40 :=
  convex_bound_at 2 (by decide)

theorem z_5_16_le_49 : UpperBound 5 16 49 :=
  convex_bound_at 3 (by decide)

theorem z_6_16_le_56 : UpperBound 6 16 56 :=
  convex_bound_at 3 (by decide)

theorem z_1_18_le_18 : UpperBound 1 18 18 :=
  rectangle_bound 1 18

theorem z_2_18_le_36 : UpperBound 2 18 36 :=
  convex_bound_at 2 (by decide)

theorem z_3_18_le_38 : UpperBound 3 18 38 :=
  convex_bound_at 2 (by decide)

theorem z_4_18_le_44 : UpperBound 4 18 44 :=
  convex_bound_at 2 (by decide)

theorem z_5_18_le_54 : UpperBound 5 18 54 :=
  convex_bound_at 3 (by decide)

end Zarankiewicz
