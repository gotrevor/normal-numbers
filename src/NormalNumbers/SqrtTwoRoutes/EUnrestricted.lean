/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverNecessary
import NormalNumbers.EConvergents.DyadicLower

/-!
# Unrestricted labels at `e`: `m + O(log m)` bits, and no constant overhead

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The argument runs on the leaping
convergents `P k / Q k` of `e` (`EConvergents.Leaping`, `DyadicLower`).

* `two_pow_le_Q`: `2^(j-1) ≤ Q j` for `j ≥ 1`.
* `cover_e_sharp`: `Cover e ((4m+27) 2^(m+6)) m`.  Take the first `k` with `Q k ≥ 2^(m+6)`;
  the labels `F < Q k` put `F P_k / Q_k` on every point of the grid `(1/Q_k) ℤ` mod 1
  (`coprime_P_Q`), within `1/(2 Q_k)` of any window's midpoint, and `F e` differs from
  `F P_k / Q_k` by less than `1/((2k+1) Q_k)` (`error_lt`).  `k ≤ m + 7` and
  `Q k ≤ (4k-1) Q (k-1)`.
* `no_constant_overhead`: for every `C` and `N` there is `m ≥ N` with `¬ Cover e (C 2^m) m`:
  at `m = ⌊log₂ Q k⌋`, `CoverNecessary.separation` and `error_lt` force `4B > (2k+1) Q k`.
* `prefix_floor`: one binary prefix suffices.  At `m = ⌊log₂ Q k⌋`, a label `F`
  with `F e mod 1` in the cylinder of the `(m+3)`-bit word `0^(m+2) 1`, i.e. in
  `[2^-(m+3), 2^-(m+2))`, has `(2k+1) 2^m < 8F`: `Q_k x ∈ [1/8, 1/2)` is `1/8` from every integer,
  so `F |Q_k e - P_k| ≥ 1/8`.  `no_constant_prefix`: for every `C`, at arbitrarily large `m` no
  `F < C 2^m` puts `F e mod 1` in that cylinder.

**POSITIVE and NEGATIVE (kernel), unrestricted labels.**  A worst-target comparison: `e` needs
more than `m + O(1)` bits at arbitrarily fine scales, unlike a bounded-partial-quotient phase,
and `m + log₂(4m+27) + 6` suffice.  Scope: nothing about fibbinary labels (`fibCover_e` is the
restricted result) and nothing about which multiplier works for a particular target.
-/

namespace NormalNumbers.SqrtTwoRoutes.EUnrestricted

open CoverNecessary EConvergents

theorem two_pow_le_Q : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ Q j
  | 0, h => absurd h (by norm_num)
  | 1, _ => by decide
  | (j + 2), _ => by
    have ih := two_pow_le_Q (j + 1) (by omega)
    have h6 := Q_add_two_ge j
    rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ]
    nlinarith

/-- **Upper bound**: `Cover e ((4m+27) 2^(m+6)) m`, unrestricted labels. -/
theorem cover_e_sharp (m : ℕ) : Cover (Real.exp 1) ((4 * m + 27) * 2 ^ (m + 6)) m := by
  classical
  set T : ℕ := 2 ^ (m + 6) with hT
  have hex : ∃ k, T ≤ Q k := ⟨m + 7, by
    have := two_pow_le_Q (m + 7) (by omega); simpa [hT] using this⟩
  set k := Nat.find hex with hk
  have hkT : T ≤ Q k := Nat.find_spec hex
  have hT64 : 64 ≤ T := by rw [hT, pow_add]; have := Nat.one_le_two_pow (n := m); omega
  -- `k ≥ 2`, `k ≤ m + 7`, and `Q (k - 1) < T`
  have hk2 : 2 ≤ k := by
    by_contra h
    interval_cases hkv : k
    · have : Q 0 = 1 := rfl; omega
    · have : Q 1 = 1 := rfl; omega
  have hkm : k ≤ m + 7 := Nat.find_min' hex (by
    have := two_pow_le_Q (m + 7) (by omega); simpa [hT] using this)
  have hprev : Q (k - 1) < T := by
    have := Nat.find_min hex (show k - 1 < k by omega); omega
  have hQk : Q k ≤ (4 * k - 1) * Q (k - 1) := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [hj, Q_add_two, show j + 2 - 1 = j + 1 by omega]
    have := Q_le_succ j
    have e : 4 * (j + 2) - 1 = (4 * j + 6) + 1 := by omega
    rw [e]; nlinarith
  have hB : Q k ≤ (4 * m + 27) * 2 ^ (m + 6) := by
    calc Q k ≤ (4 * k - 1) * Q (k - 1) := hQk
      _ ≤ (4 * m + 27) * T := Nat.mul_le_mul (by omega) hprev.le
  -- the construction
  intro y
  set w : ℝ := 1 / 2 ^ (m + 5) with hw
  set q : ℕ := Q k
  have hq0 : 0 < q := Q_pos k
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqT : (2 : ℝ) ^ (m + 6) ≤ q := by
    have : ((T : ℕ) : ℝ) ≤ q := by exact_mod_cast hkT
    simpa [hT] using this
  have hinvq : 1 / (q : ℝ) ≤ w / 2 := by
    rw [hw, div_div, ← pow_succ, div_le_div_iff₀ hqr (by positivity)]; linarith
  set c : ℝ := y + w / 2
  set j0 : ℤ := ⌊c * q + 1 / 2⌋
  have hj0a : (j0 : ℝ) ≤ c * q + 1 / 2 := Int.floor_le _
  have hj0b : c * q + 1 / 2 < j0 + 1 := Int.lt_floor_add_one _
  -- a label `F < q` with `F P_k ≡ j0 (mod q)`
  have : NeZero q := ⟨hq0.ne'⟩
  have hunit : IsUnit ((P k : ℕ) : ZMod q) := (ZMod.unitOfCoprime _ (coprime_P_Q k)).isUnit
  obtain ⟨u, hu⟩ := hunit
  set F : ℕ := (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (j0 : ZMod q)).val
  have hFq : F < q := ZMod.val_lt _
  have hFmod : ((F * P k : ℕ) : ZMod q) = (j0 : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have hdvd : (q : ℤ) ∣ (F * P k : ℕ) - j0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hFmod ⊢; rw [hFmod]; ring
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨F, lt_of_lt_of_le hFq hB, -s, ?_, ?_⟩ <;>
  · have hFP : (F : ℝ) * P k = j0 + q * s := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hs; push_cast at this; linarith
    have herr := error_lt k (by omega)
    have hk3 : (3 : ℝ) ≤ 2 * k + 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hFr : (F : ℝ) ≤ q := by exact_mod_cast hFq.le
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
    -- `F e - s = j0/q + F (q e - P)/q`
    have hid : (F : ℝ) * Real.exp 1 + ((-s : ℤ) : ℝ) =
        j0 / q + F * ((q : ℝ) * Real.exp 1 - P k) / q := by
      push_cast; field_simp; linear_combination hFP
    rw [hid]
    have hpert : |F * ((q : ℝ) * Real.exp 1 - P k) / q| ≤ 1 / (3 * q) := by
      rw [abs_div, abs_mul, abs_of_nonneg hF0, abs_of_pos hqr, div_le_div_iff₀ hqr (by positivity)]
      have h1 : |(q : ℝ) * Real.exp 1 - P k| ≤ 1 / (3 * q) := by
        refine herr.le.trans ?_
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right hk3 hqr.le
      have h2 : (F : ℝ) * |(q : ℝ) * Real.exp 1 - P k| ≤ 1 / 3 := by
        calc (F : ℝ) * |(q : ℝ) * Real.exp 1 - P k| ≤ q * (1 / (3 * q)) := by gcongr
          _ = 1 / 3 := by field_simp
      nlinarith
    have hround : |(j0 : ℝ) / q - c| ≤ 1 / (2 * q) := by
      rw [abs_le]; constructor
      · rw [show -(1 / (2 * (q : ℝ))) = (-1 / 2) / q by field_simp, le_sub_iff_add_le,
          div_add' _ _ _ hqr.ne', div_le_div_iff_of_pos_right hqr]; linarith
      · rw [sub_le_iff_le_add, show 1 / (2 * (q : ℝ)) + c = (1 / 2 + c * q) / q by field_simp,
          div_le_div_iff_of_pos_right hqr]; linarith
    have hsmall : 1 / (2 * (q : ℝ)) + 1 / (3 * q) ≤ 1 / q := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hqr]
      nlinarith
    obtain ⟨hp1, hp2⟩ := abs_le.mp hpert
    obtain ⟨hr1, hr2⟩ := abs_le.mp hround
    simp only [c] at hr1 hr2
    linarith

theorem log_le_Q (k : ℕ) : 2 ^ Nat.log 2 (Q k) ≤ Q k := Nat.pow_log_le_self 2 (Q_pos k).ne'

/-- **No constant overhead**: for every `C`, `Cover e (C 2^m) m` fails at arbitrarily large `m`. -/
theorem no_constant_overhead (C N : ℕ) :
    ∃ m, N ≤ m ∧ ¬ Cover (Real.exp 1) (C * 2 ^ m) m := by
  set k := 2 * C + N + 1 with hk
  have hk1 : 1 ≤ k := by omega
  set m := Nat.log 2 (Q k) with hm
  refine ⟨m, ?_, fun hC => ?_⟩
  · have h1 := two_pow_le_Q k hk1
    have : N ≤ k - 1 := by omega
    exact le_trans this (Nat.le_log_of_pow_le (by norm_num) h1)
  · have hlo : 2 ^ m ≤ Q k := log_le_Q k
    have hhi : Q k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hs := separation hC (Q k) hlo hhi (P k)
    have herr := error_lt k hk1
    have hqr : (0 : ℝ) < Q k := by exact_mod_cast Q_pos k
    have hm2 : (2 : ℝ) ^ m ≤ Q k := by exact_mod_cast hlo
    have hlt : 1 / (4 * ((C * 2 ^ m : ℕ) : ℝ)) < 1 / ((2 * k + 1) * Q k) := lt_of_le_of_lt hs herr
    have hC0 : (0 : ℝ) < ((C * 2 ^ m : ℕ) : ℝ) := by
      obtain ⟨F, hF, -⟩ := hC 0
      have : 0 < C * 2 ^ m := by omega
      exact_mod_cast this
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hlt
    push_cast at hlt
    have hkC : (4 * C : ℝ) ≤ 2 * k + 1 := by
      have : (4 * C : ℕ) ≤ 2 * k + 1 := by omega
      exact_mod_cast this
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ 2 * k + 1)]

/-- **One prefix forces a large label.** -/
theorem prefix_floor (k : ℕ) (hk : 1 ≤ k) (F : ℕ) (j : ℤ)
    (h1 : 1 / 2 ^ (Nat.log 2 (Q k) + 3) ≤ F * Real.exp 1 + j)
    (h2 : F * Real.exp 1 + j < 1 / 2 ^ (Nat.log 2 (Q k) + 2)) :
    (2 * k + 1) * 2 ^ Nat.log 2 (Q k) < 8 * F := by
  set m := Nat.log 2 (Q k)
  have hlo : (2 : ℝ) ^ m ≤ Q k := by exact_mod_cast log_le_Q k
  have hhi : (Q k : ℝ) < 2 ^ (m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
  have hqr : (0 : ℝ) < Q k := by exact_mod_cast Q_pos k
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  set x : ℝ := F * Real.exp 1 + j
  -- `Q x ∈ [1/8, 1/2)`
  have hx1 : 1 / 8 ≤ (Q k : ℝ) * x := by
    have : (1 : ℝ) / 2 ^ (m + 3) = 1 / (8 * 2 ^ m) := by rw [pow_add]; norm_num; ring
    rw [this, div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hx2 : (Q k : ℝ) * x < 1 / 2 := by
    have : (1 : ℝ) / 2 ^ (m + 2) = 1 / (4 * 2 ^ m) := by rw [pow_add]; norm_num; ring
    rw [this, lt_div_iff₀ (by positivity)] at h2
    have : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hx0 : 0 < x := by
      have : (0 : ℝ) < 1 / (8 * 2 ^ m) := by positivity
      have h1' : 1 / (8 * 2 ^ m) ≤ x := by
        have e : (1 : ℝ) / 2 ^ (m + 3) = 1 / (8 * 2 ^ m) := by rw [pow_add]; norm_num; ring
        rw [← e]; exact h1
      linarith
    nlinarith
  -- `Q x = n + F (Q e - P)` with `n` an integer
  set n : ℤ := (F * P k : ℕ) + Q k * j
  have hid : (Q k : ℝ) * x = n + F * ((Q k : ℝ) * Real.exp 1 - P k) := by
    simp only [x, n]; push_cast; ring
  have hfar : 1 / 8 ≤ |(F : ℝ) * ((Q k : ℝ) * Real.exp 1 - P k)| := by
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_of_neg (by linarith)]; linarith
  have herr := error_lt k hk
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg F)] at hfar
  have hF : 1 / 8 < (F : ℝ) * (1 / ((2 * k + 1) * Q k)) := by
    have hF0 : (0 : ℝ) < F := by
      by_contra h0; push Not at h0
      have : (F : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg F)
      rw [this, zero_mul] at hfar; linarith
    exact lt_of_le_of_lt hfar (mul_lt_mul_of_pos_left herr hF0)
  rw [mul_one_div, lt_div_iff₀ (by positivity)] at hF
  have : ((2 * k + 1) * 2 ^ m : ℝ) < 8 * F := by nlinarith
  exact_mod_cast this

/-- **No constant overhead, even for one prefix family.** -/
theorem no_constant_prefix (C N : ℕ) : ∃ m, N ≤ m ∧ ∀ F : ℕ, F < C * 2 ^ m → ∀ j : ℤ,
    ¬ (1 / 2 ^ (m + 3) ≤ F * Real.exp 1 + j ∧ F * Real.exp 1 + j < 1 / 2 ^ (m + 2)) := by
  set k := 4 * C + N + 1 with hk
  have hk1 : 1 ≤ k := by omega
  refine ⟨Nat.log 2 (Q k), ?_, fun F hF j ⟨h1, h2⟩ => ?_⟩
  · have h1 := two_pow_le_Q k hk1
    exact le_trans (show N ≤ k - 1 by omega) (Nat.le_log_of_pow_le (by norm_num) h1)
  · have := prefix_floor k hk1 F j h1 h2
    have h8 : 8 * F < 8 * C * 2 ^ Nat.log 2 (Q k) := by rw [mul_assoc]; omega
    have : 8 * C ≤ 2 * k + 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ Nat.log 2 (Q k)) this
    omega

end NormalNumbers.SqrtTwoRoutes.EUnrestricted
