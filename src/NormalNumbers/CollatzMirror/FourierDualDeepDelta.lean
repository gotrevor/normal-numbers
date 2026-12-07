/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualAsymp

/-!
# The deep-run decay below any threshold

Lane G, lap 17.  `cosF_deep_all` (lap 4) brings a walk
started in the `n`-th black shell below `1/8` after `n` steps.  That constant closes the dual
Proposition 7.8 induction only for the exponent `A = 2`: the deep case loses
`(t/(t - n))^A ≤ (13/5)^A`.  Tao's general `A` needs the deep-run walk below `(5/13)^A`.

`cosF_deep_delta`: for every `δ > 0`, the same walk is below `δ` once `n` is large.  The proof is
`cosF_deep_all` with the three accuracy parameters made `δ`-dependent: rounds `R` with
`(1 - γ/4)^R < δ/5`, Chebyshev margin `y = Y(⌊√n⌋ + 1)` with `Y ≥ 200/δ`, separation exponent
`c = R + Y + L + 6` with `2^L ≥ 10/δ`.  The five terms of `cosF_le_params` are then below
`δ/5`, `δ/10`, `δ/10`, `δ/10`, `δ/5`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset Filter

set_option maxHeartbeats 4000000 in
/-- **The deep-run decay below any threshold** (Tao's (7.56) for the dual walk, every `A`). -/
theorem cosF_deep_delta {δ : ℝ} (hδ : 0 < δ) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ x : ℝ,
    36 ^ n * |x - round x| ≤ epsW → epsW < 36 ^ (n + 1) * |x - round x| → cosF n x ≤ δ := by
  classical
  have hγ := gamW_pos
  have hγ1 := gamW_le_one
  have hε := epsW_pos
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (1 - gamW / 4) ^ R < δ / 5 :=
    exists_pow_lt_of_lt_one (div_pos hδ (by norm_num)) (by linarith)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈10 / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌈200 / δ⌉₊ + 64 := ⟨_, rfl⟩
  -- the three accuracy parameters, then their definitions are forgotten
  have h2L : 10 / δ ≤ (2 : ℝ) ^ L := by
    have h1 : 10 / δ ≤ (L : ℝ) := by rw [hLdef]; exact Nat.le_ceil _
    have h2 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    linarith
  have hY64 : (64 : ℝ) ≤ Y := by
    have : 64 ≤ Y := by omega
    exact_mod_cast this
  have hYδ : 200 ≤ δ * Y := by
    have h1 : 200 / δ ≤ (Y : ℝ) := by
      have h3 : 200 / δ ≤ ((⌈200 / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h4 : ((⌈200 / δ⌉₊ : ℕ) : ℝ) ≤ Y := by
        exact_mod_cast (show ⌈200 / δ⌉₊ ≤ Y by omega)
      linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hY2 : (Y : ℝ) ≤ 2 ^ Y := by exact_mod_cast (Nat.lt_two_pow_self (n := Y)).le
  have hR2 : (R : ℝ) ≤ 2 ^ R := by exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
  clear hLdef hYdef
  set c := R + Y + L + 6 with hc
  set A : ℕ := 2 ^ (c + 1) with hA
  set K : ℕ := 2 ^ (R + 1) with hK
  set C0 : ℝ := (1 + 5 / δ) * ((R : ℝ) + 1) * ((25 * A : ℕ) : ℝ) ^ K with hC0
  obtain ⟨m0, hm0⟩ := eventually_poly_le C0 K
  refine ⟨2 ^ m0 + 2 ^ L + (4 * Y + 20) ^ 2, fun n hn x hrun hexit => ?_⟩
  rw [← cosF_sub_round]
  set θ := x - round x with hθdef
  have hθ0 : θ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hexit
    linarith
  have hθpos : 0 < |θ| := abs_pos.mpr hθ0
  -- the scale `m = log₂ n` and `√n`
  have hYn : (4 * Y + 20) ^ 2 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ (4 * Y + 20) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  set m := Nat.log 2 n with hm
  have h2m : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
  have hn2m : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hmm0 : m0 ≤ m := Nat.le_log_of_pow_le (by norm_num)
    (le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hn)
  have hmL : L ≤ m := Nat.le_log_of_pow_le (by norm_num)
    (le_trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hn)
  have hYR : (4 * (Y : ℝ) + 20) ^ 2 ≤ n := by exact_mod_cast hYn
  set sn := √(n : ℝ) with hsn
  have hsn2 : sn ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsnsq : sn * sn = n := by rw [← sq]; exact hsn2
  have hsnY : 4 * (Y : ℝ) + 20 ≤ sn :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).2 hYR
  have hsn141 : (141 : ℝ) ≤ sn := by linarith
  have hYsn : 0 ≤ (Y : ℝ) * sn := mul_nonneg (by positivity) (by linarith)
  have hsnpos : 0 < sn := by linarith
  have hsn0 : sn ≠ 0 := hsnpos.ne'
  have hsnm : √2 ^ m ≤ sn := by
    rw [hsn, Real.le_sqrt (by positivity) (Nat.cast_nonneg n), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
    exact_mod_cast h2m
  -- parameters
  set G := 4 * m + 20 with hG
  set y := Y * (Nat.sqrt n + 1) with hy
  set ℓ := ellSeq G c with hℓ
  set D := depSeq G c with hD
  set Q : ℕ := (25 * A) ^ 2 ^ R * (m + 1) ^ 2 ^ R with hQ
  have hyR : (Y : ℝ) * sn ≤ y := by
    have := Real.real_sqrt_le_nat_sqrt_succ (a := n)
    rw [← hsn] at this
    rw [hy]; push_cast
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hyR' : (y : ℝ) ≤ 2 * ((Y : ℝ) * sn) := by
    have := Real.nat_sqrt_le_real_sqrt (a := n)
    rw [← hsn] at this
    rw [hy]; push_cast
    have h1 : (Nat.sqrt n : ℝ) + 1 ≤ 2 * sn := by linarith
    calc (Y : ℝ) * ((Nat.sqrt n : ℝ) + 1) ≤ (Y : ℝ) * (2 * sn) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = 2 * ((Y : ℝ) * sn) := by ring
  -- the top level is polylogarithmic
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have huR : G + ℓ R + 5 ≤ Q := by
    have hb := ellSeq_bound G c R
    have h25 : 2 ^ (c + 1) * (G + 5) ≤ 25 * A * (m + 1) := by
      rw [← hA]
      calc A * (G + 5) ≤ A * (25 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 25 * A * (m + 1) := by ring
    calc G + ℓ R + 5 ≤ 2 ^ (c + 1) * (G + ℓ R + 5) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ (2 ^ (c + 1) * (G + 5)) ^ 2 ^ R := hb
      _ ≤ (25 * A * (m + 1)) ^ 2 ^ R := Nat.pow_le_pow_left h25 _
      _ = Q := by rw [hQ]; exact mul_pow _ _ _
  have hQsq : ((1 + 5 / δ) * ((R : ℝ) + 1)) * ((Q : ℝ) ^ 2) ≤ sn := by
    have h := hm0 m hmm0
    have hQ2 : ((Q : ℕ) : ℝ) ^ 2 = ((25 * A : ℕ) : ℝ) ^ K * ((m : ℝ) + 1) ^ K := by
      rw [hQ, hK]; push_cast; ring
    rw [hQ2]
    calc ((1 + 5 / δ) * ((R : ℝ) + 1)) * (((25 * A : ℕ) : ℝ) ^ K * ((m : ℝ) + 1) ^ K)
        = C0 * ((m : ℝ) + 1) ^ K := by rw [hC0]; ring
      _ ≤ √2 ^ m := h
      _ ≤ sn := hsnm
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have h1850 : (1 : ℝ) ≤ (1 + 5 / δ) * ((R : ℝ) + 1) := by
    have h5 : 0 ≤ 5 / δ := by positivity
    have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    nlinarith
  have hQsn : (Q : ℝ) ≤ sn := by
    have h1 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hQR
    have h2 : (Q : ℝ) ^ 2 ≤ ((1 + 5 / δ) * ((R : ℝ) + 1)) * ((Q : ℝ) ^ 2) :=
      le_mul_of_one_le_left (sq_nonneg _) h1850
    linarith
  have hℓR : (ℓ R : ℝ) ≤ sn := by
    have : (ℓ R : ℝ) ≤ Q := by exact_mod_cast (show ℓ R ≤ Q by omega)
    linarith
  -- the run class
  have hθup : |θ| * 36 ^ n ≤ epsW := by rw [mul_comm]; exact hrun
  have hθlo : epsW < |θ| * 36 ^ (n + 1) := by rw [mul_comm]; exact hexit
  set LR := levL ℓ R with hLR
  have hLRe : LR = 2 ^ ℓ R * epsW := rfl
  -- the margin `y ≤ n`
  have h128 : 2 * ((Y : ℝ) * sn) ≤ sn * sn :=
    calc 2 * ((Y : ℝ) * sn) = (2 * (Y : ℝ)) * sn := by ring
      _ ≤ sn * sn := mul_le_mul_of_nonneg_right (by linarith) hsnpos.le
  have hyn : (y : ℝ) ≤ n := by linarith
  have hyn' : y ≤ n := by exact_mod_cast hyn
  -- `k1`: the first time the walk can have left the run (with margin `y`)
  have hex1 : ∃ k, epsW ≤ |θ| * 144 ^ (k + 1) * 2 ^ y := by
    refine ⟨n, ?_⟩
    have h1 : (36 : ℝ) ^ (n + 1) ≤ 144 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (1 : ℝ) ≤ 2 ^ y := one_le_pow₀ (by norm_num)
    calc epsW ≤ |θ| * 36 ^ (n + 1) := hθlo.le
      _ ≤ |θ| * 144 ^ (n + 1) := mul_le_mul_of_nonneg_left h1 hθpos.le
      _ ≤ |θ| * 144 ^ (n + 1) * 2 ^ y := le_mul_of_one_le_right (by positivity) h2
  set k1 := Nat.find hex1 with hk1def
  have hk1spec : epsW ≤ |θ| * 144 ^ (k1 + 1) * 2 ^ y := Nat.find_spec hex1
  have h1 : |θ| * 144 ^ k1 * 2 ^ y < epsW := by
    rcases Nat.eq_zero_or_pos k1 with h0 | hpos
    · rw [h0, pow_zero, mul_one]
      have h2y : (2 : ℝ) ^ y ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hyn'
      have h2n : (2 : ℝ) ^ n < 36 ^ n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn0
      calc |θ| * 2 ^ y ≤ |θ| * 2 ^ n := mul_le_mul_of_nonneg_left h2y hθpos.le
        _ < |θ| * 36 ^ n := mul_lt_mul_of_pos_left h2n hθpos
        _ ≤ epsW := hθup
    · have := Nat.find_min hex1 (show k1 - 1 < k1 by omega)
      push_neg at this
      rwa [show k1 - 1 + 1 = k1 by omega] at this
  -- `k2`: the first time the walk must have left the run (with margin `y`)
  have hLRle : LR * 2 ^ y ≤ |θ| * 144 ^ n := by
    have hsum : ℓ R + y + 6 ≤ 2 * n := by
      have h130' : 2 * ((Y : ℝ) * sn) + 8 * sn ≤ sn * sn :=
        calc 2 * ((Y : ℝ) * sn) + 8 * sn = (2 * (Y : ℝ) + 8) * sn := by ring
          _ ≤ sn * sn := mul_le_mul_of_nonneg_right (by linarith) hsnpos.le
      have : (ℓ R : ℝ) + y + 6 ≤ 2 * n := by linarith
      exact_mod_cast this
    have hpow : (2 : ℝ) ^ (ℓ R + y) * 64 ≤ 4 ^ n := by
      have : (2 : ℝ) ^ (ℓ R + y + 6) ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hsum
      rw [pow_add, pow_mul] at this; norm_num at this ⊢; linarith
    have e144 : (144 : ℝ) ^ n * 36 = 36 ^ (n + 1) * 4 ^ n := by
      rw [pow_succ, show (144 : ℝ) = 36 * 4 by norm_num, mul_pow]; ring
    have hθ' : epsW * 4 ^ n < |θ| * 144 ^ n * 36 := by
      rw [mul_assoc, e144, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hθlo (by positivity)
    rw [hLRe]
    have : 2 ^ ℓ R * epsW * 2 ^ y * 36 ≤ epsW * 4 ^ n := by
      have e : (2 : ℝ) ^ ℓ R * epsW * 2 ^ y * 36 = epsW * ((2 : ℝ) ^ (ℓ R + y) * 36) := by
        rw [pow_add]; ring
      rw [e]
      have hX0 : (0 : ℝ) ≤ 2 ^ (ℓ R + y) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have hex2 : ∃ k, LR * 2 ^ y ≤ |θ| * 144 ^ k := ⟨n, hLRle⟩
  set k2 := Nat.find hex2 with hk2def
  have h2 : LR * 2 ^ y ≤ |θ| * 144 ^ k2 := Nat.find_spec hex2
  have h2n : k2 ≤ n := Nat.find_min' hex2 hLRle
  have hLRε : epsW ≤ LR := by
    rw [hLRe]; exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have h12 : k1 ≤ k2 := by
    refine Nat.find_min' hex1 ?_
    have h2y : (1 : ℝ) ≤ 2 ^ y := one_le_pow₀ (by norm_num)
    have h144 : (144 : ℝ) ^ k2 ≤ 144 ^ (k2 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc epsW ≤ LR := hLRε
      _ ≤ LR * 2 ^ y := le_mul_of_one_le_right (by linarith) h2y
      _ ≤ |θ| * 144 ^ k2 := h2
      _ ≤ |θ| * 144 ^ (k2 + 1) := mul_le_mul_of_nonneg_left h144 hθpos.le
      _ ≤ |θ| * 144 ^ (k2 + 1) * 2 ^ y := le_mul_of_one_le_right (by positivity) h2y
  -- `n ≤ 2 (k1 + 1)`
  have hk1n : n ≤ 2 * (k1 + 1) := by
    by_contra hlt
    push_neg at hlt
    have hR1 : (36 : ℝ) ^ n ≤ 144 ^ (k1 + 1) * 2 ^ y := by
      have h3 : |θ| * 36 ^ n ≤ |θ| * (144 ^ (k1 + 1) * 2 ^ y) := by
        rw [← mul_assoc]; linarith
      exact le_of_mul_le_mul_left h3 hθpos
    have hN : 36 ^ n ≤ 144 ^ (k1 + 1) * 2 ^ y := by exact_mod_cast hR1
    have h144 : 144 ^ (k1 + 1) ≤ 12 ^ (n - 1) := by
      rw [show (144 : ℕ) = 12 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2y : 2 ^ y ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hyn'
    have hbad : 12 * 36 ^ n ≤ 24 ^ n := by
      calc 12 * 36 ^ n ≤ 12 * (12 ^ (n - 1) * 2 ^ n) :=
            Nat.mul_le_mul_left _ (hN.trans (Nat.mul_le_mul h144 h2y))
        _ = 12 ^ (n - 1 + 1) * 2 ^ n := by rw [pow_succ]; ring
        _ = (12 * 2) ^ n := by rw [show n - 1 + 1 = n by omega, ← mul_pow]
        _ = 24 ^ n := by norm_num
    have : 24 ^ n < 36 ^ n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn0
    have h0 : 0 ≤ 36 ^ n := Nat.zero_le _
    omega
  -- `k2 - k1 ≤ ℓ R + 2y + 2`
  have hk21 : k2 - k1 ≤ ℓ R + 2 * y + 2 := by
    by_contra hlt
    push_neg at hlt
    have hmin := Nat.find_min hex2 (show k2 - 1 < k2 by omega)
    push_neg at hmin
    obtain ⟨d, hdk⟩ : ∃ d, k2 - 1 = (k1 + 1) + d := ⟨k2 - 1 - (k1 + 1), by omega⟩
    rw [hdk, pow_add] at hmin
    have hA' : epsW * 144 ^ d ≤ |θ| * 144 ^ (k1 + 1) * 2 ^ y * 144 ^ d :=
      mul_le_mul_of_nonneg_right hk1spec (by positivity)
    have hB' : |θ| * 144 ^ (k1 + 1) * 2 ^ y * 144 ^ d < LR * 2 ^ y * 2 ^ y := by
      have := mul_lt_mul_of_pos_right hmin (by positivity : (0 : ℝ) < 2 ^ y)
      calc |θ| * 144 ^ (k1 + 1) * 2 ^ y * 144 ^ d
          = |θ| * (144 ^ (k1 + 1) * 144 ^ d) * 2 ^ y := by ring
        _ < LR * 2 ^ y * 2 ^ y := this
    have e : LR * 2 ^ y * 2 ^ y = epsW * 2 ^ (ℓ R + 2 * y) := by
      rw [hLRe, pow_add, two_mul, pow_add]; ring
    have hC' : epsW * (144 : ℝ) ^ d < epsW * 2 ^ (ℓ R + 2 * y) := by linarith
    have hD' : (144 : ℝ) ^ d < 2 ^ (ℓ R + 2 * y) := lt_of_mul_lt_mul_left hC' hε.le
    have hE' : (2 : ℝ) ^ d ≤ 144 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have hF' : (2 : ℝ) ^ d < 2 ^ (ℓ R + 2 * y) := lt_of_le_of_lt hE' hD'
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hF'
    omega
  -- the jump cap and the drift
  have hG6 : 6 ≤ G := by omega
  have hG1n : G + 1 ≤ 2 ^ (m + 5) := by have := four_mul_add_le_two_pow m; omega
  have hnat : 2 * G ^ 2 * k2 ≤ 2 ^ G := by
    have hGn : G ≤ 2 ^ (m + 5) := by omega
    have hG2n : G ^ 2 ≤ 2 ^ (2 * m + 10) := by
      calc G ^ 2 ≤ (2 ^ (m + 5)) ^ 2 := Nat.pow_le_pow_left hGn 2
        _ = 2 ^ (2 * m + 10) := by rw [← pow_mul]; congr 1; ring
    calc 2 * G ^ 2 * k2 ≤ 2 * 2 ^ (2 * m + 10) * 2 ^ (m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hG2n) (h2n.trans hn2m.le)
      _ = 2 ^ (3 * m + 12) := by ring
      _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hμ : 2 * (G : ℝ) ^ 2 * (1 / 2) ^ G * k2 ≤ 1 := by
    have h' : ((2 * G ^ 2 * k2 : ℕ) : ℝ) ≤ ((2 ^ G : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h'
    have hp : (0 : ℝ) < 2 ^ G := by positivity
    rw [one_div_pow, show 2 * (G : ℝ) ^ 2 * (1 / 2 ^ G) * k2 = (2 * G ^ 2 * k2) / 2 ^ G by ring,
      div_le_one hp]
    exact h'
  -- forget the definitions of the parameters (keeps `whnf` away from `Nat.find`)
  clear_value k1 k2 LR Q D ℓ C0 A K c y G m
  -- the bound for these parameters
  have hθε : |θ| < epsW :=
    calc |θ| = |θ| * 1 := (mul_one _).symm
      _ < |θ| * 36 ^ n := mul_lt_mul_of_pos_left (one_lt_pow₀ (by norm_num) hn0) hθpos
      _ ≤ epsW := hθup
  have hy2nat : 2 ≤ y := by
    have h1 : (64 : ℝ) * 141 ≤ (Y : ℝ) * sn :=
      le_trans (mul_le_mul_of_nonneg_right hY64 (by norm_num))
        (mul_le_mul_of_nonneg_left hsn141 (by linarith))
    have h2 : (2 : ℝ) ≤ y := by linarith
    exact_mod_cast h2
  have hbound := cosF_le_params (θ := θ) (n := n) (G := G) (R := R) (y := y) (k1 := k1)
    (k2 := k2) (ℓ := ℓ) (D := D) hθ0 hG6 (by rw [hD]; exact depSeq_pos G c)
    (by rw [hℓ]; exact ellSeq_zero G c) (by rw [hℓ, hD]; exact ellSeq_succ G c)
    hθε h1 (by rw [← hLR]; exact h2) h12 h2n hy2nat hμ
  refine hbound.trans ?_
  -- the five terms
  have hnat2 : n * (G + 1) * 2 ^ L ≤ 2 ^ G := by
    calc n * (G + 1) * 2 ^ L ≤ 2 ^ (m + 1) * 2 ^ (m + 5) * 2 ^ m :=
          Nat.mul_le_mul (Nat.mul_le_mul hn2m.le hG1n) (Nat.pow_le_pow_right (by norm_num) hmL)
      _ = 2 ^ (3 * m + 6) := by ring
      _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT2 : (n : ℝ) * tailP G ≤ 1 / 2 ^ L := by
    unfold tailP
    have h' : ((n * (G + 1) * 2 ^ L : ℕ) : ℝ) ≤ ((2 ^ G : ℕ) : ℝ) := by exact_mod_cast hnat2
    push_cast at h'
    have hp : (0 : ℝ) < 2 ^ G := by positivity
    rw [one_div_pow, le_div_iff₀ (by positivity),
      show (n : ℝ) * (((G : ℝ) + 1) * (1 / 2 ^ G)) * 2 ^ L = (n * (G + 1) * 2 ^ L) / 2 ^ G by
        ring, div_le_one hp]
    linarith
  have hLδ : 1 / (2 : ℝ) ^ L ≤ δ / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hδ] at h2L
    linarith
  have hT2' : (n : ℝ) * tailP G ≤ δ / 10 := hT2.trans hLδ
  have hk1R : (k1 : ℝ) ≤ n := by exact_mod_cast (h12.trans h2n)
  have hk2R : (k2 : ℝ) ≤ n := by exact_mod_cast h2n
  have hYr1 : (Y : ℝ) ≤ ((Y : ℝ) - 1) ^ 2 := by nlinarith
  have hy2 : ((Y : ℝ) - 1) ^ 2 * n ≤ ((y : ℝ) - 1) ^ 2 := by
    have h63 : ((Y : ℝ) - 1) * sn ≤ (y : ℝ) - 1 := by
      have e : ((Y : ℝ) - 1) * sn = (Y : ℝ) * sn - sn := by ring
      rw [e]; linarith
    have h' : (((Y : ℝ) - 1) * sn) ^ 2 ≤ ((y : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hsnpos.le) h63 2
    have e : (((Y : ℝ) - 1) * sn) ^ 2 = ((Y : ℝ) - 1) ^ 2 * n := by rw [mul_pow, hsn2]
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < sn * sn := mul_pos hsnpos hsnpos
    linarith
  have hYsn1 : (64 : ℝ) * 141 ≤ (Y : ℝ) * sn := by
    calc (64 : ℝ) * 141 ≤ (Y : ℝ) * 141 := mul_le_mul_of_nonneg_right hY64 (by norm_num)
      _ ≤ (Y : ℝ) * sn := mul_le_mul_of_nonneg_left hsn141 (by linarith)
  have hy1pos : (0 : ℝ) < (y : ℝ) - 1 := by linarith
  have hy2pos : (0 : ℝ) < ((y : ℝ) - 1) ^ 2 := pow_pos hy1pos 2
  have hyy : ((y : ℝ) - 1) ^ 2 ≤ (y : ℝ) ^ 2 := pow_le_pow_left₀ hy1pos.le (by linarith) 2
  have hkey : ∀ k : ℝ, k ≤ n → 200 * k ≤ δ * ((y : ℝ) - 1) ^ 2 := by
    intro k hk
    calc 200 * k ≤ 200 * (n : ℝ) := by linarith
      _ ≤ (δ * Y) * n := mul_le_mul_of_nonneg_right hYδ hnpos.le
      _ = δ * ((Y : ℝ) * n) := by ring
      _ ≤ δ * (((Y : ℝ) - 1) ^ 2 * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYr1 hnpos.le) hδ.le
      _ ≤ δ * ((y : ℝ) - 1) ^ 2 := mul_le_mul_of_nonneg_left hy2 hδ.le
  have hT3 : 20 * (k1 : ℝ) / (y : ℝ) ^ 2 ≤ δ / 10 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le hy2pos hyy) (by norm_num)]
    have h1 := hkey k1 hk1R
    have h2 := mul_le_mul_of_nonneg_left hyy hδ.le
    linarith
  have hT4 : 20 * (k2 : ℝ) / ((y : ℝ) - 1) ^ 2 ≤ δ / 10 := by
    rw [div_le_div_iff₀ hy2pos (by norm_num)]
    have := hkey k2 hk2R
    linarith
  -- the deep-point terms
  have hsk : sn ≤ √(2 * ((k1 + 1 : ℕ) : ℝ)) := by
    rw [hsn]
    apply Real.sqrt_le_sqrt
    have : (n : ℝ) ≤ ((2 * (k1 + 1) : ℕ) : ℝ) := by exact_mod_cast hk1n
    push_cast at this ⊢; linarith
  have hW : ((12 * (k2 - k1) : ℕ) : ℝ) ≤ 12 * (4 * ((Y : ℝ) * sn) + 2 * sn) := by
    have hk : ((k2 - k1 : ℕ) : ℝ) ≤ (ℓ R : ℝ) + 2 * y + 2 := by exact_mod_cast hk21
    push_cast
    linarith
  have hc0 : (0 : ℝ) < 2 ^ c := by positivity
  have hWdiv : (((12 * (k2 - k1)) / 2 ^ c : ℕ) : ℝ) ≤ 12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c :=
    calc (((12 * (k2 - k1)) / 2 ^ c : ℕ) : ℝ)
        ≤ ((12 * (k2 - k1) : ℕ) : ℝ) / ((2 ^ c : ℕ) : ℝ) :=
          Nat.cast_div_le (α := ℝ) (m := 12 * (k2 - k1)) (n := 2 ^ c)
      _ = ((12 * (k2 - k1) : ℕ) : ℝ) / (2 : ℝ) ^ c := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c := div_le_div_of_nonneg_right hW hc0.le
  have hterm : ∀ i ∈ range R, (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) /
      (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) ≤
      (12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c + (Q : ℝ) ^ 2) / (2 * sn) := by
    intro i hi
    have hiR : i ≤ R := (Finset.mem_range.mp hi).le
    have hmono : ℓ i ≤ ℓ R := by rw [hℓ]; exact ellSeq_mono G c hiR
    have huQ : G + ℓ i + 5 ≤ Q := le_trans (by omega) huR
    have hdiv : (G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i) ≤ 12 * (k2 - k1) / 2 ^ c := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hDi : D i = 2 ^ c * (G + ℓ i + 5) ^ 2 := by subst hD hℓ; rfl
      calc (G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i) * 2 ^ c
          = (12 * (k2 - k1) / D i) * D i := by rw [hDi]; ring
        _ ≤ 12 * (k2 - k1) := Nat.div_mul_le_self _ _
    have hnat3 : (G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) ≤
        12 * (k2 - k1) / 2 ^ c + Q ^ 2 := by
      have : (G + ℓ i + 5) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left huQ 2
      rw [mul_add, mul_one]; linarith
    have h1' : (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) ≤
        (((12 * (k2 - k1) / 2 ^ c : ℕ) : ℝ)) + ((Q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat3
    have hQ2c : ((Q ^ 2 : ℕ) : ℝ) = (Q : ℝ) ^ 2 := by push_cast; ring
    have hreal : (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) ≤
        12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c + (Q : ℝ) ^ 2 := by linarith
    have hden : 2 * sn ≤ 2 * √(2 * ((k1 + 1 : ℕ) : ℝ)) := by linarith
    calc (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) /
          (2 * √(2 * ((k1 + 1 : ℕ) : ℝ)))
        ≤ (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) / (2 * sn) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hden
      _ ≤ (12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c + (Q : ℝ) ^ 2) / (2 * sn) :=
          div_le_div_of_nonneg_right hreal (by linarith)
  have hT5 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hT5
  have h2c : (2 : ℝ) ^ c = 64 * 2 ^ R * 2 ^ Y * 2 ^ L := by
    rw [hc, pow_add, pow_add, pow_add]; norm_num; ring
  have hT5' : (R : ℝ) * ((12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c + (Q : ℝ) ^ 2) / (2 * sn))
      ≤ δ / 5 := by
    have e : (R : ℝ) * ((12 * (4 * ((Y : ℝ) * sn) + 2 * sn) / 2 ^ c + (Q : ℝ) ^ 2) / (2 * sn)) =
        6 * R * (4 * Y + 2) / 2 ^ c + R * (Q : ℝ) ^ 2 / (2 * sn) := by
      field_simp <;> ring
    rw [e]
    have hRR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hA1 : 6 * (R : ℝ) * (4 * Y + 2) / 2 ^ c ≤ δ / 10 := by
      have hnum : 6 * (R : ℝ) * (4 * Y + 2) ≤ 64 * 2 ^ R * 2 ^ Y := by
        have hY1 : (4 * (Y : ℝ) + 2) ≤ 6 * 2 ^ Y := by
          have : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ (by norm_num)
          linarith
        have h6 : 6 * (R : ℝ) * (4 * Y + 2) ≤ 6 * 2 ^ R * (6 * 2 ^ Y) := by
          apply mul_le_mul (by linarith) hY1 (by positivity) (by positivity)
        have hp : (0 : ℝ) < 2 ^ R * 2 ^ Y := by positivity
        nlinarith
      have hpos : (0 : ℝ) < 64 * 2 ^ R * 2 ^ Y := by positivity
      calc 6 * (R : ℝ) * (4 * Y + 2) / 2 ^ c ≤ (64 * 2 ^ R * 2 ^ Y) / 2 ^ c :=
            div_le_div_of_nonneg_right hnum hc0.le
        _ = 1 / 2 ^ L := by rw [h2c, div_mul_cancel_left₀ (by positivity), one_div]
        _ ≤ δ / 10 := hLδ
    have hA2 : (R : ℝ) * (Q : ℝ) ^ 2 / (2 * sn) ≤ δ / 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have hq := sq_nonneg (Q : ℝ)
      have hd : 0 ≤ 5 / δ := by positivity
      have h5' : 5 / δ * ((R : ℝ) * (Q : ℝ) ^ 2) ≤ sn := by
        refine le_trans ?_ hQsq
        nlinarith [mul_nonneg hd hq, mul_nonneg (mul_nonneg hd hq) hRR, mul_nonneg hq hRR]
      have h5 : 5 * ((R : ℝ) * (Q : ℝ) ^ 2) ≤ δ * sn := by
        calc 5 * ((R : ℝ) * (Q : ℝ) ^ 2) = δ * (5 / δ * ((R : ℝ) * (Q : ℝ) ^ 2)) := by
              rw [← mul_assoc δ, mul_div_cancel₀ (5 : ℝ) hδ.ne']
          _ ≤ δ * sn := mul_le_mul_of_nonneg_left h5' hδ.le
      nlinarith
    linarith
  linarith

end NormalNumbers.ConjecturePoolCollatzFourier
