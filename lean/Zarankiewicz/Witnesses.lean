import Zarankiewicz.Basic

namespace Zarankiewicz

/-- Column zero is the least significant bit. Bits past the matrix width are ignored. -/
def bitMatrix (n : Nat) (rows : Fin m → Nat) : BinMatrix m n :=
  fun i j => (rows i).testBit j.val

def bitCount (n mask : Nat) : Nat :=
  sumFin n fun j => b2n (mask.testBit j.val)

theorem weight_eq_of_bitmask (n : Nat) (rows : Fin m → Nat) :
    weight (bitMatrix n rows) = sumFin m (fun i => bitCount n (rows i)) := rfl

/-- Recover up to two candidate bit positions from the highest set bit and the
    remainder after removing it. The equality checks that they cover the mask. -/
private def twoBitCover (mask : Nat) : Bool :=
  let high := 2 ^ mask.log2
  let cover := high ||| 2 ^ (mask - high).log2
  decide (mask ||| cover = cover)

private theorem twoBitCover_sound {mask : Nat} (h : twoBitCover mask = true) :
    ∃ u v : Nat, ∀ j, mask.testBit j = true → j = u ∨ j = v := by
  refine ⟨mask.log2, (mask - 2 ^ mask.log2).log2, ?_⟩
  intro j hj
  unfold twoBitCover at h
  have ht := congrArg (fun x : Nat => x.testBit j) (of_decide_eq_true h)
  simp only [Nat.testBit_or, Nat.testBit_two_pow, hj, Bool.true_or, Bool.true_eq,
    Bool.or_eq_true, decide_eq_true_eq] at ht
  omega

/-- Check each increasing row triple using the intersection of its row masks. -/
def bitmaskCheck (n : Nat) (rows : Fin m → Nat) : Bool :=
  (List.finRange m).all fun c => (List.finRange c.val).all fun b =>
    (List.finRange b.val).all fun a =>
      let ra := rows ⟨a.val, by omega⟩
      let rb := rows ⟨b.val, by omega⟩
      twoBitCover ((ra &&& rb &&& rows c) % 2^n)

theorem k33Free_of_bitmask_check {n : Nat} (rows : Fin m → Nat)
    (h : bitmaskCheck n rows = true) : K33Free (bitMatrix n rows) := by
  intro ⟨a, b, c, u, v, w, hab, hbc, huv, hvw, au, av, aw, bu, bv, bw, cu, cv, cw⟩
  simp only [bitmaskCheck, List.all_eq_true, List.mem_finRange, forall_const] at h
  have hcap := h c ⟨b.val, hbc⟩ ⟨a.val, hab⟩
  unfold bitMatrix at au av aw bu bv bw cu cv cw
  obtain ⟨p, q, hbit⟩ := twoBitCover_sound hcap
  have hu := hbit u.val (by simp [Nat.testBit_and, u.isLt, au, bu, cu])
  have hv := hbit v.val (by simp [Nat.testBit_and, v.isLt, av, bv, cv])
  have hw := hbit w.val (by simp [Nat.testBit_and, w.isLt, aw, bw, cw])
  omega

def rows16x18 : Fin 16 → Nat := fun i =>
  #v[222492, 16887, 184536, 6158, 231090, 72601, 87658, 146288,
    205033, 169261, 162947, 44123, 111046, 127025, 60076, 248389][i]

def witness16x18 : BinMatrix 16 18 := bitMatrix 18 rows16x18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_16_18_k33Free : K33Free witness16x18 :=
  k33Free_of_bitmask_check rows16x18 (by decide +kernel)

theorem witness_16_18_weight : weight witness16x18 = 137 := by
  rw [witness16x18, weight_eq_of_bitmask]
  decide +kernel

def rows16x17 : Fin 16 → Nat := fun i =>
  #v[3759, 63529, 90346, 52578, 15300, 109960, 103548, 63122,
    87457, 1008, 49565, 104643, 107303, 93269, 13643, 88858][i]

def witness16x17 : BinMatrix 16 17 := bitMatrix 17 rows16x17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_16_17_k33Free : K33Free witness16x17 :=
  k33Free_of_bitmask_check rows16x17 (by decide +kernel)

theorem witness_16_17_weight : weight witness16x17 = 132 := by
  rw [witness16x17, weight_eq_of_bitmask]
  decide +kernel

end Zarankiewicz
