/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairEighthCells
import NormalNumbers.SqrtTwoRoutes.PairEighthFive
import NormalNumbers.SqrtTwoRoutes.PairPadeWindow

/-!
# Layer 4 for `δ = 1/8`: the 19 cells cover the region, so `H^8 ≤ 2^131080 Q K^8`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

`chain_cover`: chained closed cells whose union is `[first left, last right]` contain every `s`
in that range.  `scale_ratio_eight`: the negated bound gives, through `scales`,
`T > 2^32768`, `1/9 < s < 15/16` and the region `17 log H > 8 log X + log T`, so one of the 19
kernel-checked cells (`PairEighthCells`, `PairEighthFive`) is contradicted.  `j = 0` is direct.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Eighth

open NormalNumbers.SqrtTwoRoutes.PairCert

/-- `s` lies in the closed cell `c`, in cross-multiplied log form. -/
def InCell (c : CellData) (x ℓ : ℝ) : Prop := (c.pl:ℝ) * ℓ ≤ c.ql * x ∧ (c.qr:ℝ) * x ≤ c.pr * ℓ

/-- Each cell starts where the previous one ends (same integer pair). -/
def chainOK : CellData → List CellData → Bool
  | _, [] => true
  | c0, c1 :: cs => (c1.pl == c0.pr && c1.ql == c0.qr) && chainOK c1 cs

def lastOf : CellData → List CellData → CellData
  | c0, [] => c0
  | _, c1 :: cs => lastOf c1 cs

theorem chain_cover (cs : List CellData) (c0 : CellData) (hch : chainOK c0 cs = true) (x ℓ : ℝ)
    (hlo : (c0.pl:ℝ) * ℓ ≤ c0.ql * x) (hhi : ((lastOf c0 cs).qr:ℝ) * x ≤ (lastOf c0 cs).pr * ℓ) :
    ∃ c ∈ c0 :: cs, InCell c x ℓ := by
  induction cs generalizing c0 with
  | nil => exact ⟨c0, List.mem_cons_self, hlo, hhi⟩
  | cons c1 cs ih =>
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨⟨h1, h2⟩, hch⟩ := hch
    by_cases hc : (c0.qr:ℝ) * x ≤ c0.pr * ℓ
    · exact ⟨c0, List.mem_cons_self, hlo, hc⟩
    · push Not at hc
      obtain ⟨c, hc', hin⟩ := ih c1 hch (by rw [h1, h2]; linarith) hhi
      exact ⟨c, List.mem_cons_of_mem _ hc', hin⟩

/-- The 19 cells, in increasing `s`. -/
def cells8 : List CellData := [cellData0, cellData1, cellData2, cellData3, cellData4, cellData5, cellData6, cellData7, cellData8, cellData9, cellData10, cellData11, cellData12, cellData13, cellData14, cellData15, cellData16, cellData17, cellData18]

theorem cells8_chain : chainOK cellData0 (cells8.tail) = true := by decide

theorem cells8_ends : cellData0.pl = 1 ∧ cellData0.ql = 9 ∧
    (lastOf cellData0 cells8.tail).pr = 15 ∧ (lastOf cellData0 cells8.tail).qr = 16 := by decide

theorem cells8_false (c : CellData) (hc : c ∈ cells8) (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 8 c 32768 j X B T t h U0) : False := by
  simp only [cells8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell0 j X B T t h U0 hR
  · exact cell1 j X B T t h U0 hR
  · exact cell2 j X B T t h U0 hR
  · exact cell3 j X B T t h U0 hR
  · exact cell4 j X B T t h U0 hR
  · exact cell5 j X B T t h U0 hR
  · exact cell6 j X B T t h U0 hR
  · exact cell7 j X B T t h U0 hR
  · exact cell8 j X B T t h U0 hR
  · exact cell9 j X B T t h U0 hR
  · exact cell10 j X B T t h U0 hR
  · exact cell11 j X B T t h U0 hR
  · exact cell12 j X B T t h U0 hR
  · exact cell13 j X B T t h U0 hR
  · exact cell14 j X B T t h U0 hR
  · exact cell15 j X B T t h U0 hR
  · exact cell16 j X B T t h U0 hR
  · exact cell17 j X B T t h U0 hR
  · exact cell18 j X B T t h U0 hR

-- v4.36 port: the `constructorNameAsVariable` linter recurses through `(2:ℝ)^131080`.
set_option linter.constructorNameAsVariable false in
/-- The log form of the negated bound, through `scales`. -/
theorem eighth_logs (u a : ℕ) (K : ℝ) (hau : a ≤ u + 1) (hK1 : 1 ≤ K)
    (hlt : (2:ℝ)^131080 * 2^u * K^8 < (2^a)^8) :
    32768 < u + a ∧
    (1:ℝ) * ((u + a : ℕ) * Real.log 2) ≤ 9 * (a * Real.log 2 + Real.log K) ∧
    (16:ℝ) * (a * Real.log 2 + Real.log K) ≤ 15 * ((u + a : ℕ) * Real.log 2) ∧
    (8:ℝ) * (a * Real.log 2 + Real.log K) + (u + a : ℕ) * Real.log 2 ≤
      (2*8+1) * (a * Real.log 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  -- v4.36 port: take logs with the exponent `131080` generalized; any defeq check involving
  -- `(2:ℝ) ^ 131080` now unrolls the power (`Real` arithmetic is no longer irreducible here).
  generalize hE : (131080 : ℕ) = E at hlt
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  clear hlt
  subst hE
  push_cast at hlog
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a + Real.log K / Real.log 2 := ⟨_, rfl⟩
  have hxL : x * Real.log 2 = a * Real.log 2 + Real.log K := by rw [hx]; field_simp
  have hlKx : 0 ≤ Real.log K / Real.log 2 := div_nonneg hlK hL.le
  have hlarge : 131080 + ((u:ℝ) + a) + 8 * x < 17 * a := by
    have : 131080 * Real.log 2 + u * Real.log 2 + 8 * Real.log K < 8 * (a * Real.log 2) := by
      linarith
    have h2 : (131080 + (u:ℝ) + 8 * (Real.log K / Real.log 2)) * Real.log 2 <
        (8 * a) * Real.log 2 := by
      have e : (131080 + (u:ℝ) + 8 * (Real.log K / Real.log 2)) * Real.log 2 =
          131080 * Real.log 2 + u * Real.log 2 + 8 * Real.log K := by field_simp
      rw [e]; linarith
    have := lt_of_mul_lt_mul_right h2 hL.le
    rw [hx]; linarith
  have hau' : 2 * (a:ℝ) ≤ ((u:ℝ) + a) + 1 := by
    have : (a:ℝ) ≤ u + 1 := by exact_mod_cast hau
    linarith
  obtain ⟨ht, h9, h16, h17, -, -, -⟩ :=
    scales (a:ℝ) x ((u:ℝ) + a) hau' (by rw [hx]; linarith) hlarge
  refine ⟨by exact_mod_cast ht, ?_, ?_, ?_⟩ <;> push_cast <;> rw [← hxL]
  · nlinarith
  · nlinarith
  · nlinarith

-- v4.36 port: the `constructorNameAsVariable` linter recurses through `2^131080`.
set_option linter.constructorNameAsVariable false in
/-- **The `δ = 1/8` scale ratio**: `H^8 ≤ 2^131080 Q K^8`, from the 19 kernel-checked cells. -/
theorem scale_ratio_eight (u a : ℕ) (A j K : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K) :
    ((2:ℤ)^a)^8 ≤ 2^131080 * (2:ℤ)^u * K^8 := by
  by_contra hlt
  push Not at hlt
  have hH1 : (1:ℤ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have hQ1 : (1:ℤ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have hK8 : 1 ≤ K^8 := one_le_pow₀ hK1
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = 2^131080 := ⟨_, rfl⟩
  rw [← hP] at hlt
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  rcases (show j = 0 ∨ 1 ≤ j by omega) with rfl | hj1
  · have hHK : (2:ℤ)^a ≤ K := by nlinarith only [hK, hD, hH1]
    have h8 := pow_le_pow_left₀ (by omega) hHK 8
    have : (1:ℤ) ≤ P * 2^u := one_le_mul_of_one_le_of_one_le hP1 hQ1
    nlinarith only [h8, this, hK8, hlt]
  -- the real instance
  -- v4.36 port: the exponent is annotated `ℕ`; elaborating the bare literal `131080` with its
  -- type still unknown sends instance search into a `Nat.AtLeastTwo` descent of that depth.
  have hPr : (P:ℝ) = (2:ℝ)^(131080:ℕ) := by rw [hP, Int.cast_pow, Int.cast_ofNat]
  have hltr : (2:ℝ)^(131080:ℕ) * 2^u * (K:ℝ)^8 < (2^a)^8 := by
    have := (Int.cast_lt (R := ℝ)).mpr hlt
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this
    rwa [hPr] at this
  obtain ⟨hτ', h9, h16, h17⟩ := eighth_logs u a (K:ℝ) hau (by exact_mod_cast hK1)
    -- v4.36 port: `assumption`, not the term `hltr`: elaborating the term against the identical
    -- type recurses through `(2:ℝ)^131080`, while `assumption`'s defeq check does not.
    (by assumption)
  have hτ : 32768 ≤ u + a := by omega
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 2^a * K := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 3 * 2^a * A + j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = 2^(u + a) := ⟨_, rfl⟩
  have hKr : (0:ℝ) < K := by linarith [show (1:ℝ) ≤ K by exact_mod_cast hK1]
  have hXr : Real.log (X:ℝ) = a * Real.log 2 + Real.log K := by
    rw [hX]; push_cast
    rw [Real.log_mul (by positivity) hKr.ne', Real.log_pow]
  have hTr : Real.log (T:ℝ) = (u + a : ℕ) * Real.log 2 := by
    rw [hT]; push_cast; rw [Real.log_pow]; push_cast; ring
  obtain ⟨c, hc, hin⟩ := chain_cover cells8.tail cellData0 cells8_chain (Real.log X) (Real.log T)
    (by rw [cells8_ends.1, cells8_ends.2.1, hXr, hTr]; push_cast at h9 ⊢; linarith)
    (by rw [cells8_ends.2.2.1, cells8_ends.2.2.2, hXr, hTr]; push_cast at h16 ⊢; linarith)
  refine cells8_false c hc j X B T (u + a) a (3 * A) ⟨hj1, hj2, ?_, ?_, ?_, hT, ?_, ?_, hin.1, hin.2, hτ⟩
  · rw [hX]; nlinarith only [hH1, hK1]
  · rw [hB]; nlinarith only [hH1, hA0, hj1]
  · rw [hB, hX, hT, hK, pow_add]; ring
  · rw [hB]; ring
  · rw [hXr, hTr]; push_cast at h17 ⊢; linarith

/-- **The `17/8` end scale**: with `K · V < 45 Q² H` and `V ≥ QH`, `V^8 < 2^131124 Q^17`. -/
theorem end_scale_eight (u a : ℕ) (A j K V : ℤ) (hau : a ≤ u + 1) (hA0 : 0 ≤ A) (hj0 : 0 ≤ j)
    (hj2 : j ≤ 2) (hD : 1 ≤ 2*((2:ℤ)^u)^2 - A^2)
    (hK : K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j) (hK1 : 1 ≤ K)
    (hVge : (2:ℤ)^u * 2^a ≤ V) (hKV : K * V < 45 * ((2:ℤ)^u)^2 * 2^a) :
    V^8 < 2^131124 * ((2:ℤ)^u)^17 := by
  have hr := scale_ratio_eight u a A j K hau hA0 hj0 hj2 hD hK hK1
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = 2^131080 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ (by norm_num)
  have hH1 : 1 ≤ H := by rw [hHd]; exact one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  rw [← hQd, ← hHd] at hVge hKV
  rw [← hQd, ← hHd, ← hP] at hr
  rw [← hQd, show (2:ℤ)^131124 = 2^44 * 2^131080 by rw [← pow_add], ← hP]
  have hV0 : 0 ≤ V := le_trans (by positivity) hVge
  have h8 : (K*V)^8 < (45*Q^2*H)^8 := pow_lt_pow_left₀ hKV (by positivity) (by norm_num)
  have h6 : (45*Q^2*H)^8 ≤ 45^8*Q^16 * (P*Q*K^8) := by
    have : (45*Q^2*H)^8 = 45^8*Q^16*H^8 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hK8 : 0 < K^8 := by positivity
  have h9 : K^8 * V^8 < K^8 * (2^44 * P * Q^17) := by
    have e : (45:ℤ)^8*Q^16*(P*Q*K^8) ≤ K^8*(2^44*P*Q^17) := by
      have h45 : (45:ℤ)^8 ≤ 2^44 := by norm_num
      have := mul_le_mul_of_nonneg_right h45 (show 0 ≤ P*Q^17*K^8 by positivity)
      nlinarith only [this]
    have : (K*V)^8 = K^8 * V^8 := by ring
    nlinarith only [h8, h6, e, this]
  exact lt_of_mul_lt_mul_left h9 hK8.le

end NormalNumbers.SqrtTwoRoutes.PairCert.Eighth

namespace NormalNumbers.SqrtTwoRoutes.PairPadeWindow

open NormalNumbers MultiImageRigidity TriplePin RigidRatio PairWindow TwoFrequency PairWindowNorm

theorem endgame_seventeen (S : ℝ) (m u a : ℕ) (A B : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hα0 : 0 < (((2:ℤ)^u : ℤ) : ℝ) * S - A) (hα1 : ((((2:ℤ)^u : ℤ) : ℝ) * S - A) * ((2:ℤ)^a : ℤ) < 1)
    (hβ0 : 0 < 3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B)
    (hβP : (3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B) * (2 : ℝ) ^ m < 1) :
    ((2 : ℤ) ^ m * 2^u * 2^a) ^ 8 < 2 ^ 131124 * ((2:ℤ)^u) ^ 17 := by
  obtain ⟨j, K, hau, hj0, hj2, hD, hK, hK1, hVge, hKV⟩ :=
    endgame_reduce S m u a A B hS2 hS0 ha0 hb0 hα0 hα1 hβ0 hβP
  exact PairCert.Eighth.end_scale_eight u a A j K _ hau ha0 hj0 hj2 hD hK hK1 hVge hKV

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (17N + 131148)/8)`**: the eleven
`δ = 1/8` forms of `experiments/pair_uniform_cert_1_8.json`, checked cell by cell by the generic
checker (`PairCertCell`, `PairEighthCells`, `PairEighthFive`). -/
theorem sqrtTwo_pair_window_seventeen_eighths (N : ℕ) : ∃ i, N ≤ i ∧ i < (17 * N + 131148) / 8 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (17 * N + 131148) / 8 := ⟨_, rfl⟩
  have h2v : 17 * N + 131141 ≤ 8 * v := by omega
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
    have hEnd := endgame_seventeen S (N + (v - N) - i₀) u (i₀ - u) a b hS2 hS0
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul, ← pow_mul,
      ← pow_add] at hEnd
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    omega

/-- The `17/8` theorem in the `PairWindowBound` packaging: `d = 8`, `C = 131148`. -/
theorem pairWindowBound_eight : PairWindowBound 8 131148 := fun N => by
  simpa using sqrtTwo_pair_window_seventeen_eighths N

end NormalNumbers.SqrtTwoRoutes.PairPadeWindow
