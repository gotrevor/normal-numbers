/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.RigidRatio
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# Soundness of periodic non-rigidity certificates

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Rigid spectrum").  This file
discharges the open node `RigidRatio.PeriodicCertSound` (`periodicCertSound`).

A certificate `PeriodicCert m p U U'` gives two `p`-bit blocks with `m·U = k M + V` and
`m·U' = k M + V'` for one `k`, where `M = 2^p − 1`.  For any block sequence `B_j ∈ {U, U'}`, the
block real `x = Σ B_j 2^{−p(j+1)}` satisfies `m·x = k + Σ C_j 2^{−p(j+1)}`, where `C_j` is the
matching `V` block (`mul_blockReal`).  Block reals read their blocks digit by digit
(`dg_blockReal`), so the `11`-free checks on the four words make `x` and `m·x` `11`-free
everywhere.  Putting `U'` exactly at the powers of two makes the digits non-periodic, so `x` is
irrational (`digit_period_of_rational`).

Weight: this turns the census `m ≤ 2049` of `rigid_periodic_cert.py` into theorems, one `decide`
per certificate.  It does not prove `RigidSpectrum`, and it does not touch `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PeriodicSound

open NormalNumbers MultiImageRigidity TriplePin RigidRatio

/-! ## Block reals -/

/-- The real `Σ_j B_j / (2^p)^(j+1)` with base-`2^p` digits `B_j`. -/
noncomputable def blockReal (p : ℕ) (B : ℕ → ℕ) : ℝ := ∑' j, (B j : ℝ) / (2 ^ p) ^ (j + 1)

section
variable {p : ℕ} {B : ℕ → ℕ}

theorem two_pow_gt_one (hp : 1 ≤ p) : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)

theorem geom_term (c : ℝ) (j : ℕ) :
    c / (2 ^ p : ℝ) ^ (j + 1) = c / 2 ^ p * (1 / 2 ^ p) ^ j := by
  have : (0 : ℝ) < 2 ^ p := by positivity
  rw [pow_succ, one_div_pow]; field_simp

theorem summable_geom_c (hp : 1 ≤ p) (c : ℝ) : Summable fun j : ℕ => c / (2 ^ p : ℝ) ^ (j + 1) := by
  have h1 := two_pow_gt_one hp
  simp_rw [geom_term c]
  exact (summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by linarith)]; exact h1)).mul_left _

theorem tsum_geom_c (hp : 1 ≤ p) (c : ℝ) : ∑' j : ℕ, c / (2 ^ p : ℝ) ^ (j + 1) = c / (2 ^ p - 1) := by
  have h1 := two_pow_gt_one hp
  simp_rw [geom_term c]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by rw [div_lt_one (by linarith)]; exact h1)]
  field_simp

theorem summable_block (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) :
    Summable fun j => (B j : ℝ) / (2 ^ p) ^ (j + 1) := by
  refine (summable_geom_c hp (2 ^ p)).of_nonneg_of_le (fun j => by positivity) fun j => ?_
  have : (B j : ℝ) ≤ 2 ^ p := by exact_mod_cast (by have := hB j; omega : B j ≤ 2 ^ p)
  gcongr

theorem blockReal_nonneg : 0 ≤ blockReal p B := tsum_nonneg fun j => by positivity

theorem blockReal_lt_one (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) : blockReal p B < 1 := by
  have h1 := two_pow_gt_one hp
  have hle : blockReal p B ≤ ∑' j : ℕ, ((2 : ℝ) ^ p - 2) / (2 ^ p) ^ (j + 1) := by
    refine (summable_block hp hB).tsum_le_tsum (fun j => ?_) (summable_geom_c hp _)
    have : (B j : ℝ) + 2 ≤ 2 ^ p := by exact_mod_cast hB j
    gcongr; linarith
  rw [tsum_geom_c hp] at hle
  have : ((2 : ℝ) ^ p - 2) / (2 ^ p - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-- Peeling the first block. -/
theorem blockReal_shift (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) :
    (2 ^ p : ℝ) * blockReal p B = B 0 + blockReal p (fun j => B (j + 1)) := by
  have hs := (summable_block hp hB).sum_add_tsum_nat_add 1
  unfold blockReal
  rw [← hs, Finset.sum_range_one, mul_add, ← tsum_mul_left]
  have : (0 : ℝ) < 2 ^ p := by positivity
  congr 1
  · rw [zero_add, pow_one, mul_div_cancel₀ _ this.ne']
  · congr 1; funext j; simp only []; rw [pow_succ _ (j + 1)]; field_simp

/-- **Tail form**: `2^(p n) x = F + (block real of the tail from block n)`. -/
theorem blockReal_tail (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) (n : ℕ) :
    ∃ F : ℕ, (2 ^ p : ℝ) ^ n * blockReal p B = F + blockReal p (fun j => B (j + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    have hs := blockReal_shift (B := fun j => B (j + n)) hp (fun j => hB _)
    refine ⟨2 ^ p * F + B n, ?_⟩
    rw [pow_succ, mul_comm _ (2 ^ p : ℝ), mul_assoc, hF, mul_add, hs]
    simp only [zero_add, show ∀ j, j + 1 + n = j + (n + 1) from fun j => by ring]
    push_cast; ring

theorem floor_block (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) :
    ⌊(2 ^ p : ℝ) * blockReal p B⌋₊ = B 0 := by
  rw [blockReal_shift hp hB, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) blockReal_nonneg)]
  have := blockReal_lt_one (B := fun j => B (j + 1)) hp (fun j => hB _)
  have := blockReal_nonneg (p := p) (B := fun j => B (j + 1))
  constructor <;> linarith

/-- **Digits of a block real**: digit `p n + r` is bit `p − 1 − r` of block `n`. -/
theorem dg_blockReal (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) (n r : ℕ) (hr : r < p) :
    dg (blockReal p B) (p * n + r) = B n / 2 ^ (p - 1 - r) % 2 := by
  have h0 := blockReal_nonneg (p := p) (B := B)
  have h1 := blockReal_lt_one hp hB
  obtain ⟨F, hF⟩ := blockReal_tail hp hB n
  set T := blockReal p (fun j => B (j + n)) with hT
  have hT0 : 0 ≤ T := blockReal_nonneg
  have hfl : ⌊(2 ^ p : ℝ) * T⌋₊ = B n := by
    have := floor_block (B := fun j => B (j + n)) hp (fun j => hB _)
    simpa using this
  unfold dg digitOf
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, Int.floor_toNat]
  have hsplit : blockReal p B * (2 : ℕ) ^ (p * n + r + 1) =
      ((F * 2 ^ (r + 1) : ℕ) : ℝ) + ((2 ^ p : ℝ) * T) / ((2 ^ (p - 1 - r) : ℕ) : ℝ) := by
    have e : (2 : ℝ) ^ p = 2 ^ (r + 1) * 2 ^ (p - 1 - r) := by
      rw [← pow_add]; congr 1; omega
    have : (2 : ℝ) ^ (p * n + r + 1) = (2 ^ p) ^ n * 2 ^ (r + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1
    push_cast
    rw [this, ← mul_assoc, mul_comm (blockReal p B), hF, e]
    have : (0 : ℝ) < 2 ^ (p - 1 - r) := by positivity
    field_simp
  rw [hsplit, add_comm, Nat.floor_add_natCast (by positivity), Nat.floor_div_natCast, hfl]
  rw [show F * 2 ^ (r + 1) = 2 * (F * 2 ^ r) by ring, Nat.add_mul_mod_self_left]

/-- **Multiplication**: if `m B_j = k (2^p − 1) + C_j` for every `j`, then `m·x_B = k + x_C`. -/
theorem mul_blockReal (hp : 1 ≤ p) {C : ℕ → ℕ}
    (hC : ∀ j, C j + 2 ≤ 2 ^ p) (m k : ℕ) (h : ∀ j, m * B j = k * (2 ^ p - 1) + C j) :
    (m : ℝ) * blockReal p B = k + blockReal p C := by
  have h1 := two_pow_gt_one hp
  have hcast : ∀ j, (m : ℝ) * B j = k * ((2 : ℝ) ^ p - 1) + C j := fun j => by
    have := h j
    have hle : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    rw [← Nat.cast_mul, this]; push_cast [hle]; ring
  unfold blockReal
  rw [← tsum_mul_left]
  have : ∀ j : ℕ, (m : ℝ) * ((B j : ℝ) / (2 ^ p) ^ (j + 1)) =
      k * (((2 : ℝ) ^ p - 1) / (2 ^ p) ^ (j + 1)) + (C j : ℝ) / (2 ^ p) ^ (j + 1) := fun j => by
    rw [← mul_div_assoc, hcast]; ring
  simp_rw [this]
  rw [((summable_geom_c hp _).mul_left _).tsum_add (summable_block hp hC), tsum_mul_left,
    tsum_geom_c hp, div_self (by linarith), mul_one]

end

/-! ## Bits -/

theorem bit_of_testBit (w q : ℕ) : w.testBit q = decide (w / 2 ^ q % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

/-- A cyclically `11`-free word has no adjacent `1` bits. -/
theorem cycFree_adj {p w : ℕ} (h : cycFree p w = true) (q : ℕ) :
    ¬ (w / 2 ^ q % 2 = 1 ∧ w / 2 ^ (q + 1) % 2 = 1) := by
  unfold cycFree at h
  have h0 := congrArg (·.testBit q) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.zero_testBit] at h0
  rw [bit_of_testBit, bit_of_testBit, add_comm 1 q] at h0
  rintro ⟨a, b⟩
  simp [a, b] at h0

/-- …and no `1` at both ends (the cyclic wrap). -/
theorem cycFree_wrap {p w : ℕ} (h : cycFree p w = true) :
    ¬ (w / 2 ^ (p - 1) % 2 = 1 ∧ w % 2 = 1) := by
  unfold cycFree at h
  have h0 := congrArg (·.testBit (p - 1)) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.zero_testBit, Nat.sub_self, ge_iff_le, le_refl, decide_true, Bool.true_and] at h0
  rw [bit_of_testBit w (p - 1), bit_of_testBit w 0, bit_of_testBit 1 0] at h0
  rintro ⟨a, b⟩
  simp [a, b] at h0

/-- The junction check `U % 2 * (U' >>> (p − 1)) == 0`. -/
theorem junction_ok {p U U' : ℕ} (h : U % 2 * (U' >>> (p - 1)) = 0) :
    ¬ (U % 2 = 1 ∧ U' / 2 ^ (p - 1) % 2 = 1) := by
  rintro ⟨a, b⟩
  rw [a, one_mul, Nat.shiftRight_eq_div_pow] at h
  rw [h] at b; simp at b

/-- **`11`-freeness of a block real** over a two-word alphabet with all junctions checked. -/
theorem blockReal_free {p W W' : ℕ} {B : ℕ → ℕ} (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p)
    (hBw : ∀ j, B j = W ∨ B j = W') (cW : cycFree p W = true) (cW' : cycFree p W' = true)
    (j1 : W % 2 * (W' >>> (p - 1)) = 0) (j2 : W' % 2 * (W >>> (p - 1)) = 0)
    (i : ℕ) : ¬ (dg (blockReal p B) i = 1 ∧ dg (blockReal p B) (i + 1) = 1) := by
  set n := i / p
  set r := i % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hi : i = p * n + r := (Nat.div_add_mod i p).symm
  have cyc : ∀ j, cycFree p (B j) = true := fun j => by rcases hBw j with h | h <;> rw [h] <;> assumption
  rintro ⟨a, b⟩
  rw [hi, dg_blockReal hp hB n r hr] at a
  by_cases hr1 : r + 1 < p
  · rw [hi, add_assoc, dg_blockReal hp hB n (r + 1) hr1] at b
    apply cycFree_adj (cyc n) (p - 1 - (r + 1))
    rw [show p - 1 - (r + 1) + 1 = p - 1 - r by omega]
    exact ⟨b, a⟩
  · have hr' : r = p - 1 := by omega
    rw [hi, hr', show p * n + (p - 1) + 1 = p * (n + 1) + 0 by
      rw [mul_add]; omega, dg_blockReal hp hB (n + 1) 0 (by omega)] at b
    rw [hr', Nat.sub_self, pow_zero, Nat.div_one] at a
    rw [Nat.sub_zero] at b
    rcases hBw n with hn | hn <;> rcases hBw (n + 1) with hn1 | hn1 <;> rw [hn] at a <;>
      rw [hn1] at b
    · exact cycFree_wrap cW ⟨b, a⟩
    · exact junction_ok j1 ⟨a, b⟩
    · exact junction_ok j2 ⟨a, b⟩
    · exact cycFree_wrap cW' ⟨b, a⟩

/-! ## Irrationality -/

/-- **A rational number has eventually periodic binary digits** (pigeonhole on `fract (2^n a/b)`). -/
theorem digit_period_of_rational {x : ℝ} (hx : ¬ Irrational x) :
    ∃ n₀ q, 0 < q ∧ ∀ i, dg x (i + n₀ + q) = dg x (i + n₀) := by
  rw [Irrational, not_not] at hx
  obtain ⟨r, rfl⟩ := hx
  have hb : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hr : (r : ℝ) = (r.num : ℝ) / ((r.den : ℕ) : ℝ) := by rw [Rat.cast_def]
  set f : ℕ → ℝ := fun n => Int.fract (2 ^ n * (r : ℝ)) with hf
  have hmem : ∀ n, f n ∈ (fun z : ℤ => (z : ℝ) / ((r.den : ℕ) : ℝ)) '' Set.Ico 0 (r.den : ℤ) := by
    intro n
    refine ⟨(2 ^ n * r.num) % (r.den : ℤ), ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩, ?_⟩
    simp only [hf]
    rw [hr, ← mul_div_assoc, show (2 : ℝ) ^ n * r.num = ((2 ^ n * r.num : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
  obtain ⟨n1, n2, hlt, heq⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hmem ((Set.finite_Ico _ _).image _)
  refine ⟨n1, n2 - n1, by omega, fun i => ?_⟩
  have e1 := FamilyFloor.dg_two_pow_mul (r : ℝ) n1 i
  have e2 := FamilyFloor.dg_two_pow_mul (r : ℝ) n2 i
  rw [show i + n1 + (n2 - n1) = i + n2 by omega, ← e1, ← e2]
  unfold dg
  simp only [hf] at heq
  rw [heq]

theorem digit_period_iter {x : ℝ} {n₀ q : ℕ} (h : ∀ i, dg x (i + n₀ + q) = dg x (i + n₀)) (t i : ℕ) :
    dg x (i + n₀ + q * t) = dg x (i + n₀) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i + n₀ + q * (t + 1) = (i + q * t) + n₀ + q by ring, h, ← ih]
    congr 1; ring

/-- The powers of two. -/
def IsPow2 (j : ℕ) : Prop := ∃ i, j = 2 ^ i

/-- The powers of two are not eventually periodic. -/
theorem pow2_not_periodic (j₀ q : ℕ) (hq : 0 < q) :
    ∃ j, j₀ ≤ j ∧ IsPow2 j ∧ ¬ IsPow2 (j + q) := by
  set i := j₀ + q
  have hi : i < 2 ^ i := Nat.lt_two_pow_self
  refine ⟨2 ^ i, by omega, ⟨i, rfl⟩, ?_⟩
  rintro ⟨l, hl⟩
  rcases Nat.lt_or_ge l (i + 1) with h | h
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show l ≤ i by omega)
    omega
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    rw [pow_succ] at this
    omega

/-- Two `p`-bit words with the same `p` digits are equal. -/
theorem word_eq_of_bits {p W W' : ℕ} (hW : W < 2 ^ p) (hW' : W' < 2 ^ p)
    (h : ∀ r < p, W / 2 ^ (p - 1 - r) % 2 = W' / 2 ^ (p - 1 - r) % 2) : W = W' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < p
  · rw [bit_of_testBit, bit_of_testBit]
    have := h (p - 1 - i) (by omega)
    rw [show p - 1 - (p - 1 - i) = i by omega] at this
    rw [this]
  · have hpi : 2 ^ p ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-! ## Soundness -/

open Classical in
/-- **`PeriodicCertSound` holds**: a periodic certificate makes `m` non-rigid. -/
theorem periodicCertSound : PeriodicCertSound := by
  intro m p U U' h
  unfold PeriodicCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hU0⟩, hUM⟩, hU'0⟩, hU'M⟩, hk⟩, cU⟩, cU'⟩, cV⟩, cV'⟩, j1⟩, j2⟩, j3⟩, j4⟩ := h
  set M := 2 ^ p - 1 with hM
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0] at hM; simp at hM; omega
    · exact h0
  have hMpos : 0 < M := by omega
  set k := m * U / M
  set V := m * U % M
  set V' := m * U' % M
  let B : ℕ → ℕ := fun j => if IsPow2 j then U' else U
  let C : ℕ → ℕ := fun j => if IsPow2 j then V' else V
  have hB : ∀ j, B j + 2 ≤ 2 ^ p := fun j => by
    simp only [B]; split_ifs <;> omega
  have hC : ∀ j, C j + 2 ≤ 2 ^ p := fun j => by
    have := Nat.mod_lt (m * U) hMpos; have := Nat.mod_lt (m * U') hMpos
    simp only [C]; split_ifs <;> omega
  have hmul : ∀ j, m * B j = k * (2 ^ p - 1) + C j := fun j => by
    simp only [B, C]
    split_ifs
    · rw [hk, ← hM, mul_comm (m * U' / M)]; exact (Nat.div_add_mod (m * U') M).symm
    · rw [← hM, mul_comm k]; exact (Nat.div_add_mod (m * U) M).symm
  set x := blockReal p B
  have hmx := mul_blockReal hp hC m k hmul
  have hfree := blockReal_free hp hB (fun j => by simp only [B]; split_ifs <;> simp) cU cU' j1 j2
  have hfreeC := blockReal_free hp hC (W := V) (W' := V') (fun j => by simp only [C]; split_ifs <;> simp)
    cV cV' j3 j4
  have hirr : Irrational x := by
    by_contra hx
    obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
    obtain ⟨j, hj, hj1, hj2⟩ := pow2_not_periodic n₀ q hq
    have hblk : B (j + q) = B j := by
      apply word_eq_of_bits (p := p) (by have := hB (j + q); omega) (by have := hB j; omega)
      intro r hr
      rw [← dg_blockReal hp hB _ r hr, ← dg_blockReal hp hB _ r hr]
      have := digit_period_iter hper p (p * j + r - n₀)
      have hpj : n₀ ≤ p * j + r := by nlinarith
      rw [show p * j + r - n₀ + n₀ = p * j + r by omega,
        show p * j + r + q * p = p * (j + q) + r by ring] at this
      exact this
    simp only [B, if_pos hj1, if_neg hj2] at hblk
    exact hne hblk
  intro hrig
  refine hrig x hirr ⟨0, fun n _ hocc => hfree n ?_⟩ ⟨0, fun n _ hocc => hfreeC n ?_⟩
  · rw [Nat.cast_one, one_mul] at hocc
    exact (TriplePin.occursAt_pair_iff _ 1 1 n).mp hocc
  · rw [hmx] at hocc
    have hd : ∀ i, dg ((k : ℝ) + blockReal p C) i = dg (blockReal p C) i := fun i => by
      unfold dg; rw [add_comm, Int.fract_add_natCast]
    have := (TriplePin.occursAt_pair_iff _ 1 1 n).mp hocc
    rwa [hd, hd] at this

/-- `m = 7` is not rigid (kernel-checked certificate + soundness). -/
theorem not_rigid_seven : ¬ Rigid 1 7 := periodicCertSound 7 5 9 10 cert_seven

end NormalNumbers.SqrtTwoRoutes.PeriodicSound
