/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairEighthWindow

/-!
# Layer 4 of the generic pair-window checker, for every `d`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

Given chained cells from `1/(d+1)` to `1 − 1/(2d)`, each contradicting `CellRegion d c τ`, and
`2D ≥ (d − 1)τ + d + 1`, `2D ≥ 2d + 1`: `scale_ratio_gen` gives `H^d ≤ 2^D Q K^d`,
`end_scale_gen` gives `V^d < 2^(D+e) Q^(2d+1)` with `45^d ≤ 2^e`, and `window_gen` gives
`PairWindowBound d C` for `C ≥ D + e + 3d`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

open NormalNumbers.SqrtTwoRoutes.PairCert.Eighth

/-- The negated scale bound in natural logs, for general `d` (the `scales` pattern). -/
theorem logs_gen (d D τ u a : ℕ) (K : ℝ) (hd : 2 ≤ d) (hau : a ≤ u + 1) (hK1 : 1 ≤ K)
    (hD1 : (d - 1) * τ + d + 1 ≤ 2 * D) (hD2 : 2 * d + 1 ≤ 2 * D)
    (hlt : (2:ℝ)^D * 2^u * K^d < (2^a)^d) :
    τ ≤ u + a ∧
    (1:ℝ) * ((u + a : ℕ) * Real.log 2) ≤ ((d + 1 : ℕ) : ℝ) * (a * Real.log 2 + Real.log K) ∧
    ((2 * d : ℕ) : ℝ) * (a * Real.log 2 + Real.log K) ≤
      ((2 * d - 1 : ℕ) : ℝ) * ((u + a : ℕ) * Real.log 2) ∧
    (d:ℝ) * (a * Real.log 2 + Real.log K) + (u + a : ℕ) * Real.log 2 ≤
      (2*d+1) * (a * Real.log 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by linarith
  have hk : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  -- hlog : D L + u L + d k < d (a L)
  have hd1 : (1:ℝ) ≤ d - 1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdsub : ((2 * d - 1 : ℕ) : ℝ) = 2 * d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hau' : (a:ℝ) ≤ u + 1 := by exact_mod_cast hau
  have hD2' : (2:ℝ) * d + 1 ≤ 2 * D := by exact_mod_cast hD2
  have hD0 : (0:ℝ) ≤ D := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- τ ≤ u + a
    have h1 : (D:ℝ) + u < d * a := by
      have : ((D:ℝ) + u) * Real.log 2 < (d * a) * Real.log 2 := by nlinarith
      exact lt_of_mul_lt_mul_right this hL.le
    have h1n : D + u < d * a := by exact_mod_cast h1
    by_contra hlt'
    push Not at hlt'
    have hdτ : (d - 1) * (u + a + 1) ≤ (d - 1) * τ := Nat.mul_le_mul_left _ hlt'
    zify [show 1 ≤ d by omega] at hdτ hD1 h1n
    nlinarith
  · push_cast; nlinarith
  · rw [hdsub]; push_cast
    have e1 := mul_le_mul_of_nonneg_right hau' (by positivity : (0:ℝ) ≤ (2 * d + 1) * Real.log 2)
    have e2 := mul_le_mul_of_nonneg_right hD2' hL.le
    nlinarith
  · push_cast; nlinarith

/-- **Generic scale ratio**: chained cells from `1/(d+1)` to `(2d−1)/(2d)` that each contradict
`CellRegion d c τ` give `H^d ≤ 2^D Q K^d`. -/
theorem scale_ratio_gen (d D τ : ℕ) (c0 : CellData) (cs : List CellData)
    (hcells : ∀ c ∈ c0 :: cs, ∀ (j X B T : ℤ) (t h : ℕ) (U0 : ℤ),
      CellRegion d c τ j X B T t h U0 → False)
    (hch : chainOK c0 cs = true)
    (hends : c0.pl = 1 ∧ c0.ql = d + 1 ∧ (lastOf c0 cs).pr = 2 * d - 1 ∧ (lastOf c0 cs).qr = 2 * d)
    (hd : 2 ≤ d) (hD1 : (d - 1) * τ + d + 1 ≤ 2 * D) (hD2 : 2 * d + 1 ≤ 2 * D)
    (u a : ℕ) (A j K : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K) :
    ((2:ℤ)^a)^d ≤ 2^D * (2:ℤ)^u * K^d := by
  by_contra hlt
  push Not at hlt
  have hH1 : (1:ℤ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have hQ1 : (1:ℤ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have hKd : 1 ≤ K^d := one_le_pow₀ hK1
  have hP1 : (1:ℤ) ≤ 2^D := one_le_pow₀ (by norm_num)
  rcases (show j = 0 ∨ 1 ≤ j by omega) with rfl | hj1
  · have hHK : (2:ℤ)^a ≤ K := by nlinarith only [hK, hD, hH1]
    have h8 := pow_le_pow_left₀ (by omega) hHK d
    have : (1:ℤ) ≤ 2^D * 2^u := one_le_mul_of_one_le_of_one_le hP1 hQ1
    nlinarith only [h8, this, hKd, hlt]
  have hKr : (0:ℝ) < K := by linarith [show (1:ℝ) ≤ K by exact_mod_cast hK1]
  have hltr : (2:ℝ)^D * 2^u * (K:ℝ)^d < (2^a)^d := by
    have := (Int.cast_lt (R := ℝ)).mpr hlt
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
  obtain ⟨hτ, h9, h16, h17⟩ := logs_gen d D τ u a (K:ℝ) hd hau (by exact_mod_cast hK1) hD1 hD2 hltr
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 2^a * K := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 3 * 2^a * A + j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = 2^(u + a) := ⟨_, rfl⟩
  have hXr : Real.log (X:ℝ) = a * Real.log 2 + Real.log K := by
    rw [hX]; push_cast
    rw [Real.log_mul (by positivity) hKr.ne', Real.log_pow]
  have hTr : Real.log (T:ℝ) = (u + a : ℕ) * Real.log 2 := by
    rw [hT]; push_cast; rw [Real.log_pow]; push_cast; ring
  obtain ⟨hp1, hq1, hp2, hq2⟩ := hends
  obtain ⟨c, hc, hin⟩ := chain_cover cs c0 hch (Real.log X) (Real.log T)
    (by rw [hp1, hq1, hXr, hTr]; push_cast at h9 ⊢; linarith)
    (by
      rw [hp2, hq2, hXr, hTr]
      have e1 : (((2 * d - 1 : ℕ) : ℤ) : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := rfl
      have e2 : ((2 * (d:ℤ) - 1 : ℤ) : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e2]; push_cast at h16 ⊢; linarith)
  refine hcells c hc j X B T (u + a) a (3 * A)
    ⟨hj1, hj2, ?_, ?_, ?_, hT, ?_, ?_, hin.1, hin.2, hτ⟩
  · rw [hX]; nlinarith only [hH1, hK1]
  · rw [hB]; nlinarith only [hH1, hA0, hj1]
  · rw [hB, hX, hT, hK, pow_add]; ring
  · rw [hB]; ring
  · rw [hXr, hTr]; push_cast at h17 ⊢; linarith

/-- **Generic end scale**: with `K · V < 45 Q² H`, `V ≥ QH` and `45^d ≤ 2^e`,
`V^d < 2^(D+e) Q^(2d+1)`. -/
theorem end_scale_gen (d D e u a : ℕ) (K V : ℤ) (h45 : (45:ℤ)^d ≤ 2^e) (hd : 1 ≤ d)
    (hr : ((2:ℤ)^a)^d ≤ 2^D * (2:ℤ)^u * K^d) (hK1 : 1 ≤ K)
    (hVge : (2:ℤ)^u * 2^a ≤ V) (hKV : K * V < 45 * ((2:ℤ)^u)^2 * 2^a) :
    V^d < 2^(D + e) * ((2:ℤ)^u)^(2*d+1) := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = 2^D := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 2^e := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  rw [← hQd, ← hHd] at hVge hKV
  rw [← hQd, ← hHd, ← hP] at hr
  rw [← hQd, pow_add, ← hP, ← hE]
  rw [← hE] at h45
  have hV0 : 0 ≤ V := le_trans (by positivity) hVge
  have h8 : (K*V)^d < (45*Q^2*H)^d := pow_lt_pow_left₀ hKV (by positivity) (by omega)
  have h6 : (45*Q^2*H)^d ≤ 45^d*Q^(2*d) * (P*Q*K^d) := by
    have : (45*Q^2*H)^d = 45^d*Q^(2*d)*H^d := by rw [mul_pow, mul_pow, ← pow_mul]
    rw [this]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hKd : 0 < K^d := by positivity
  have h9 : K^d * V^d < K^d * (P * E * Q^(2*d+1)) := by
    have e : (45:ℤ)^d*Q^(2*d)*(P*Q*K^d) ≤ K^d*(P * E * Q^(2*d+1)) := by
      have := mul_le_mul_of_nonneg_right h45 (show 0 ≤ P*Q^(2*d+1)*K^d by positivity)
      have e1 : (45:ℤ)^d*Q^(2*d)*(P*Q*K^d) = 45^d * (P*Q^(2*d+1)*K^d) := by
        rw [pow_succ]; ring
      rw [e1]; nlinarith only [this]
    have : (K*V)^d = K^d * V^d := by rw [mul_pow]
    nlinarith only [h8, h6, e, this]
  exact lt_of_mul_lt_mul_left h9 hKd.le

end NormalNumbers.SqrtTwoRoutes.PairCert

namespace NormalNumbers.SqrtTwoRoutes.PairPadeWindow

open NormalNumbers MultiImageRigidity TriplePin RigidRatio PairWindow TwoFrequency PairWindowNorm

/-- **Generic window**: a scale ratio `H^d ≤ 2^D Q K^d` (for every admissible `u, a, A, j, K`),
`45^d ≤ 2^e`, `C ≥ D + e + 3d` and `C ≥ 5d` give `PairWindowBound d C`. -/
theorem window_gen (d D e C : ℕ) (hd : 2 ≤ d) (h45 : (45:ℤ)^d ≤ 2^e) (hC : D + e + 3 * d ≤ C)
    (hC5 : 5 * d ≤ C)
    (hscale : ∀ (u a : ℕ) (A j K : ℤ), a ≤ u + 1 → 0 ≤ A → 0 ≤ j → j ≤ 2 →
      1 ≤ 2*((2:ℤ)^u)^2 - A^2 → K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j → 1 ≤ K →
      ((2:ℤ)^a)^d ≤ 2^D * (2:ℤ)^u * K^d) :
    PairWindowBound d C := fun N => by
  obtain ⟨v, hv⟩ : ∃ v, v = ((2 * d + 1) * N + C) / d := ⟨_, rfl⟩
  have hdv : (2 * d + 1) * N + C < d * (v + 1) := by
    rw [hv]; exact Nat.lt_mul_div_succ _ (by omega)
  have hv25 : 2 * N + 5 ≤ v := by
    have : d * (2 * N + 5) < d * (v + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  by_contra hno
  push Not at hno
  rw [← hv] at hno
  set S := Real.sqrt 2 with hS
  have hS2 : S * S = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 < S := by positivity
  have hS15 : S < 3 / 2 := by nlinarith
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure (S - 1) N (v - N)
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).1 ((occursAt_pair_iff _ 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).2 ((occursAt_pair_iff _ 1 1 i).2 hh))
  have r2 := zero_run_orb (3 * (S - 1)) i₀ (N + (v - N)) hL hz3
  have hβ0 := orb_pos 3 i₀ (by norm_num)
  have e3 := orb_sqrt 3 i₀
  push_cast at hβ0 e3
  rw [e3] at r2 hβ0
  set b := ⌊3 * (2 : ℝ) ^ i₀ * S⌋ with hb
  set t : ℝ := 2 ^ i₀ with ht
  have hbS : (b : ℝ) ≤ 3 * t * S := Int.floor_le _
  set Δ : ℤ := 18 * (2 ^ i₀) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * t * S - b) * (3 * t * S + b) := by
    rw [hΔ]; push_cast; rw [ht]; nlinarith
  have hb0 : (0 : ℝ) ≤ b := by
    have : (0 : ℤ) ≤ b := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast this
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have ht0 : 0 < t := by positivity
  have hΔbound : (Δ : ℝ) * 2 ^ (N + (v - N) - i₀) < 9 * t := by
    rw [hΔr]
    have hp : (0 : ℝ) < 2 ^ (N + (v - N) - i₀) := by positivity
    have : 3 * t * S + b < 9 * t := by nlinarith
    nlinarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · have hi' : i₀ = N := by omega
    have : (2 : ℝ) ^ (N + (v - N) - i₀) < 9 * t := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith [show (0 : ℝ) < 2 ^ (N + (v - N) - i₀) by positivity]
    rw [hi', show N + (v - N) - N = (v - 2 * N) + N by omega, pow_add, ht, hi'] at this
    have : (2 : ℝ) ^ (v - 2 * N) < 9 := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have : (2 : ℝ) ^ 4 ≤ 2 ^ (v - 2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  · set u := N + 1 with hu
    have r1 := zero_run_orb (S - 1) u i₀ hi (fun p hp1 hp2 => hz p hp1 hp2)
    have hα0 := orb_pos 1 u (by norm_num)
    have e1 := orb_sqrt 1 u
    push_cast at hα0 e1
    simp only [one_mul] at hα0 e1 r1
    rw [e1] at r1 hα0
    set a := ⌊(2 : ℝ) ^ u * S⌋ with ha
    rw [← hS] at r1 r2 hβ0 hα0
    have hTe : (3 : ℝ) * 2 ^ u * 2 ^ (i₀ - u) * S = 3 * t * S := by
      rw [ht, mul_assoc (3 : ℝ), ← pow_add, show u + (i₀ - u) = i₀ by omega]
    obtain ⟨j, K, hau, hj0, hj2, hD, hK, hK1, hVge, hKV⟩ :=
      endgame_reduce S (N + (v - N) - i₀) u (i₀ - u) a b hS2 hS0
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
    have hEnd := PairCert.end_scale_gen d D e u (i₀ - u) K _ h45 (by omega)
      (hscale u (i₀ - u) a j K hau (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
        hj0 hj2 hD hK hK1) hK1 hVge hKV
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul,
      ← pow_mul, ← pow_add] at hEnd
    have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    rw [hu] at hlt
    nlinarith

end NormalNumbers.SqrtTwoRoutes.PairPadeWindow

namespace NormalNumbers.SqrtTwoRoutes.PairPadeWindow

/-- The `17/8` theorem again, through the generic layer 4 (a check that `scale_ratio_gen` and
`window_gen` reproduce `pairWindowBound_eight` from the same 19 cells). -/
theorem pairWindowBound_eight_gen : PairWindowBound 8 131148 :=
  window_gen 8 131080 44 131148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u a A j K hau hA0 hj0 hj2 hD hK hK1 =>
      PairCert.scale_ratio_gen 8 131080 32768 PairCert.Eighth.cellData0 PairCert.Eighth.cells8.tail
        (fun c hc => PairCert.Eighth.cells8_false c hc) PairCert.Eighth.cells8_chain
        (by decide) (by norm_num) (by norm_num) (by norm_num) u a A j K hau hA0 hj0 hj2 hD hK hK1)

end NormalNumbers.SqrtTwoRoutes.PairPadeWindow
