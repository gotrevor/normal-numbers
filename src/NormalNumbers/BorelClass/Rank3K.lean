/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LatticeLine

/-!
# The rank-three count decides the ruler down to `3 log₂ φ` (lane E, lap 37)

Lane E, lap 37.

`LatticeLine.lineCapMark` stops at `≈ 2.1682` because a rank-three cell is bounded line by line
(`LatticeLine.rank3_exc_le`: `≲ h H³ 2^-n J^(λ−1)`, a `K`-saving only along the lines of a short
vector).  This file isolates what the full saving would give.

`Rank3KCount` (open node): every rank-three cell holds `≲ H^ε (1 + (H³ 2^-n)^λ)` exceptions,
i.e. its members (at most `768 H³ 2^-n`, `LatticeMark.rank3_card_le`) meet the golden-mean set
`K` like a well-spaced set of the same size (`LatticeK.kcover_rpow`).

`rank3KCount_mark` (proved): the node gives every exponent above `3λ ≈ 2.083`, the limit of any
free-cell count (`CubicCell.CubicCellCount`'s exponent).  The depth is `2^n ≈ 16 H²`; there the
plane term of the layer cake is `H^(1 + λ)`, far below `3λ`, so **no input about the plane
cells** (the lap-23 crux, counts of the normals `p₂/q` near `K`) is needed down to `3λ`.
-/

namespace NormalNumbers.BorelClass.Rank3K
open NormalNumbers NormalNumbers.SqrtTwoRoutes NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.LatticeAssembly NormalNumbers.BorelClass.LatticeCap
open NormalNumbers.BorelClass.LatticeK NormalNumbers.BorelClass.LatticeLine
open Real

/-- **The rank-three count (open node).**  For every `ε > 0` there is `C` such that every cell of
depth `n` (`16 H² ≤ 2^n`) whose members span `ℤ³` holds at most `C H^ε (1 + (H³/2^n)^λ)` members
with an exception root, `λ = log₂ φ`.

Status: open (lap 37).  Probe `experiments/ruler_zero/probe37_scan.py` (all free cells at the
least `n` with `16 H² ≤ 2^n`, `H = 64, 128, 256, 512`, members up to `84`; `K` tested to depth
`n + ⌈log₂ N⌉ + t`): the maximum over rank-three cells of `#exc / N^λ` is flat at `≈ 1.4–1.55`
for `t = 6` and `≈ 1` for `t = 10`; control (digits beyond the cell XOR a random mask, max of 5)
`1.15–1.53` and `≈ 1`: no alignment of the roots with `K`.  Weak in `N`.  Relation: refined to
depth `3h` every sub-cell has rank `≤ 2` (`CubicCell.coplanar_of_same_cell`), so the node is a
per-cell form of `CubicCell.SharedCellCount` (crowded depth-`3h` sub-cells in `K`).  Evidence: the line case is a theorem
(`LatticeLine.line_exc_le`: members on one lattice line hold `≲ h N^λ` exceptions, `N` the
line's window), and a well-spaced set of `N` points meets `K` in `O(N^λ)` points
(`LatticeK.kcover_rpow`).  Missing: cells whose members have no short lattice vector (round
successive minima), where the roots form a 3D near-GAP.  The node is conjectural.
Implies every exponent above `3λ` (`rank3KCount_mark`). -/
def Rank3KCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ H n k : ℕ, 16 * H ^ 2 ≤ 2 ^ n →
    (∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0) →
    ((excPolys H n k).card : ℝ) ≤ C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ lg)

set_option maxHeartbeats 4000000 in
/-- The count of `rank3KCount_mark` at one height: depth the least `n` with `16 H² ≤ 2^n`, level
`E₀ = c₀ H^(1 + ε/λ)` above the rank-three bound, layer cake `exceptions_le_R`. -/
theorem rank3K_count {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ H n k : ℕ, 16 * H ^ 2 ≤ 2 ^ n →
      (∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0) →
      ((excPolys H n k).card : ℝ) ≤ C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ lg))
    {H : ℕ} (hH : 0 < H) {e δ : ℝ} {k Ck : ℕ} (hδ0 : 0 < δ) (hεe : 3 * lg + ε ≤ e)
    (hδe : 2 * lg + 2 * δ ≤ e) (hk0 : (0 : ℝ) < k) (hk1 : 1 ≤ k) (hke : 4 / (k : ℝ) + 1 + lg ≤ e)
    (hCk : ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ k ≤ Ck * m) :
    ((exceptions H).ncard : ℝ) ≤
      2 * (28 * ((32 : ℝ) ^ (lg + δ) / (δ * Real.log 2)) + 5184 +
        6553600 * (2 * |C| + 1) + 2 ^ 26 * (((Ck + 1) * 577 : ℕ) : ℝ)) * (H : ℝ) ^ e := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hl0 : 0 < lg := lg_pos
  have hlh : 1 / 2 ≤ lg := half_le_lg
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (32 : ℝ) ^ (lg + δ) / (δ * Real.log 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * |C| := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 64 * (K₁ + 1) ^ (1 / lg) := ⟨_, rfl⟩
  have hc₀l : c₀ ^ lg = 64 ^ lg * (K₁ + 1) := by
    rw [hc₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hl0.ne', Real.rpow_one]
  have hc₀1 : 64 ≤ c₀ := by
    rw [hc₀]
    have : 1 ≤ (K₁ + 1) ^ (1 / lg) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * C₁ + 5184 + 6553600 * (K₁ + 1) + 2 ^ 26 * D) :=
    ⟨_, rfl⟩
  rw [← hC₁, ← hK₁, ← hD, ← hC₂]
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℝ, Ae = (H : ℝ) ^ e := ⟨_, rfl⟩
  rw [← hAe]
  have hAe0 : 0 ≤ Ae := by rw [hAe]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (H : ℝ) ^ (2 : ℝ) := ⟨_, rfl⟩
  have hB2 : B = (H : ℝ) ^ 2 := by rw [hB]; norm_cast
  have hB1 : 1 ≤ B := by rw [hB2]; exact one_le_pow₀ hH1
  have hB0 : 0 < B := by linarith
  -- the depth
  have hexn : ∃ n : ℕ, 16 * B ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * B) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.find hexn := ⟨_, rfl⟩
  have hx1 : 16 * B ≤ (2 : ℝ) ^ n := by rw [hn]; exact Nat.find_spec hexn
  have hx2 : (2 : ℝ) ^ n ≤ 32 * B := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · have hmin := Nat.find_min hexn (show n - 1 < Nat.find hexn by omega)
      have hlt : (2 : ℝ) ^ (n - 1) < 16 * B := not_le.mp hmin
      have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  have hnH : 16 * H ^ 2 ≤ 2 ^ n := by
    have : (16 : ℝ) * (H : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by rw [← hB2]; linarith
    exact_mod_cast this
  have hHn : H ≤ 2 ^ n := by
    have := Nat.le_self_pow (two_ne_zero) H
    omega
  obtain ⟨T, hT1, hTb, hTk⟩ := divisor_T (H := H) hH hCk
  -- the rank-three bound
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, R₃ = C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ lg) :=
    ⟨_, rfl⟩
  have hR : ExcTri H n R₃ := by
    intro k'
    rcases cell_trichotomy' (k := k') hnH with h1 | h3 | hP
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hR₃ ▸ hC H n k' hnH h3))
    · exact Or.inr (Or.inr hP)
  have hR3le : R₃ ≤ K₁ * (H : ℝ) ^ (lg + ε) := by
    have hq : ((H : ℝ) ^ 3 / 2 ^ n) ^ lg ≤ (H : ℝ) ^ lg := by
      apply Real.rpow_le_rpow (by positivity) _ hl0.le
      rw [div_le_iff₀ (by positivity)]
      have : (H : ℝ) ^ 3 = (H : ℝ) * B := by rw [hB2]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hH0.le
    have hHl : 1 ≤ (H : ℝ) ^ lg := Real.one_le_rpow hH1 hl0.le
    have hHε : 0 ≤ (H : ℝ) ^ ε := by positivity
    have h1 : 1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ lg ≤ 2 * (H : ℝ) ^ lg := by linarith
    have h2 : R₃ ≤ |C| * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ lg) := by
      rw [hR₃]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hHε
    calc R₃ ≤ |C| * (H : ℝ) ^ ε * (2 * (H : ℝ) ^ lg) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = K₁ * ((H : ℝ) ^ lg * (H : ℝ) ^ ε) := by rw [hK₁]; ring
      _ = K₁ * (H : ℝ) ^ (lg + ε) := by rw [Real.rpow_add hH0]
  -- the level
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (lg + ε) / lg := ⟨_, rfl⟩
  have ha : a * lg = lg + ε := by rw [hadef]; field_simp
  have ha1 : 1 ≤ a := by rw [hadef, le_div_iff₀ hl0]; linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = c₀ * (H : ℝ) ^ a := ⟨_, rfl⟩
  have hHa : 1 ≤ (H : ℝ) ^ a := Real.one_le_rpow hH1 ha0
  have hE₀64 : 64 ≤ E₀ := by
    rw [hE₀]; exact hc₀1.trans (le_mul_of_one_le_right (by linarith) hHa)
  have hE₀0 : 0 < E₀ := by linarith
  have h64l1 : (1 : ℝ) ≤ 64 ^ lg := Real.one_le_rpow (by norm_num) hl0.le
  have h64l : (64 : ℝ) ^ lg ≤ 64 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hl1
  have hE₀l : E₀ ^ lg = 64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (lg + ε) := by
    rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le, ha, hc₀l]
  have hHσ0 : 0 ≤ (H : ℝ) ^ (lg + ε) := by positivity
  have hV : Vexc n E₀ = 14 * n + 81 + 1600 * E₀ ^ lg := rfl
  have h3 : R₃ < Vexc n E₀ := by
    rw [hV, hE₀l]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : K₁ * (H : ℝ) ^ (lg + ε) ≤ 1600 * (64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (lg + ε)) := by
      have h2 : K₁ + 1 ≤ 64 ^ lg * (K₁ + 1) := le_mul_of_one_le_left (by linarith) h64l1
      have : K₁ ≤ 1600 * (64 ^ lg * (K₁ + 1)) := by linarith
      exact (mul_le_mul_of_nonneg_right this hHσ0).trans_eq (by ring)
    linarith
  have hcount := exceptions_le_R hnH hHn hTb hR hE₀64 h3
  rw [hV] at hcount
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2 hcount
  have hx0 : 0 < x := by linarith
  -- the Fibonacci count
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF] at hcount
  have hFR : (F : ℝ) ≤ 2 * x ^ lg := by
    rw [hF, hxd, ← golden_pow_eq n]; exact fib_le_two_golden n
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hxl : x ^ lg ≤ 32 * (H : ℝ) ^ (2 * lg) := by
    calc x ^ lg ≤ (32 * B) ^ lg := Real.rpow_le_rpow hx0.le hx2 hl0.le
      _ = (32 : ℝ) ^ lg * B ^ lg := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 32 * (H : ℝ) ^ (2 * lg) := by
        rw [hB, ← Real.rpow_mul hH0.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hl1
  have hμlA : (H : ℝ) ^ (2 * lg) ≤ Ae := by
    rw [hAe]; exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hP3 : (H : ℝ) ^ (lg + ε) * (H : ℝ) ^ (2 * lg) ≤ Ae := by
    rw [← Real.rpow_add hH0, hAe]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hxl0 : 0 ≤ x ^ lg := by positivity
  -- the depth term `n x^λ`
  have hnx : (n : ℝ) * x ^ lg ≤ C₁ * Ae := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    rw [hxd, Real.log_pow, ← hxd] at hlog
    have hn1 : (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hδ0] at hlog
      linarith
    have hxlδ : x ^ δ * x ^ lg = x ^ (lg + δ) := by rw [← Real.rpow_add hx0]; ring_nf
    have hxB : x ^ (lg + δ) ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
      calc x ^ (lg + δ) ≤ (32 * B) ^ (lg + δ) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
        _ = (32 : ℝ) ^ (lg + δ) * B ^ (lg + δ) := Real.mul_rpow (by norm_num) hB0.le
        _ ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
          rw [hB, ← Real.rpow_mul hH0.le, hAe]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    calc (n : ℝ) * x ^ lg ≤ x ^ δ / (δ * Real.log 2) * x ^ lg :=
          mul_le_mul_of_nonneg_right hn1 hxl0
      _ = x ^ (lg + δ) / (δ * Real.log 2) := by rw [← hxlδ]; ring
      _ ≤ (32 : ℝ) ^ (lg + δ) * Ae / (δ * Real.log 2) :=
          div_le_div_of_nonneg_right hxB (by positivity)
      _ = C₁ * Ae := by rw [hC₁]; ring
  -- the free-cell term
  have term1 : (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
      (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by
    have hE : E₀ ^ lg ≤ 64 * (K₁ + 1) * (H : ℝ) ^ (lg + ε) := by
      rw [hE₀l]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64l (by linarith)) hHσ0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
          (14 * n + 81 + 1600 * (64 * (K₁ + 1) * (H : ℝ) ^ (lg + ε))) * (2 * x ^ lg) := by
          apply mul_le_mul _ hFR hF0 (by positivity)
          linarith
      _ = 28 * ((n : ℝ) * x ^ lg) + 162 * x ^ lg +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (lg + ε) * x ^ lg) := by ring
      _ ≤ 28 * (C₁ * Ae) + 162 * (32 * (H : ℝ) ^ (2 * lg)) +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (lg + ε) * (32 * (H : ℝ) ^ (2 * lg))) := by gcongr
      _ = 28 * (C₁ * Ae) + 5184 * (H : ℝ) ^ (2 * lg) +
          6553600 * (K₁ + 1) * ((H : ℝ) ^ (lg + ε) * (H : ℝ) ^ (2 * lg)) := by ring
      _ ≤ 28 * (C₁ * Ae) + 5184 * Ae + 6553600 * (K₁ + 1) * Ae := by gcongr
      _ = (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by ring
  -- the plane term
  have hTR : (T : ℝ) ≤ D * (H : ℝ) ^ ((4 : ℝ) / k) := by
    have hTkR : (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := by
      have : T ^ k ≤ ((Ck + 1) * 577) * H ^ 4 := by rw [mul_assoc]; exact hTk
      rw [hD]; exact_mod_cast this
    have hpow : (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k = D ^ k * (H : ℝ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ ((4 : ℝ) / k)) k, ← Real.rpow_mul hH0.le,
        div_mul_cancel₀ _ hk0.ne']
      norm_num
    have hDk : D ≤ D ^ k := le_self_pow₀ hD1 (by omega)
    have h : (T : ℝ) ^ k ≤ (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k := by
      rw [hpow]
      calc (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := hTkR
        _ ≤ D ^ k * (H : ℝ) ^ 4 := by gcongr
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h
  have hE3 : E₀ ^ lg / (x * E₀ ^ 3) ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) := by
    have e1 : E₀ ^ lg / (x * E₀ ^ 3) = E₀ ^ (lg - 3) / x := by
      rw [Real.rpow_sub hE₀0, show (E₀ ^ (3 : ℝ)) = E₀ ^ 3 by norm_cast]
      field_simp
    have e2 : E₀ ^ (lg - 3) ≤ (H : ℝ) ^ (a * (lg - 3)) := by
      rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le]
      have : c₀ ^ (lg - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have h0 : 0 ≤ (H : ℝ) ^ (a * (lg - 3)) := by positivity
      calc c₀ ^ (lg - 3) * (H : ℝ) ^ (a * (lg - 3)) ≤ 1 * (H : ℝ) ^ (a * (lg - 3)) :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := one_mul _
    rw [e1]
    calc E₀ ^ (lg - 3) / x ≤ (H : ℝ) ^ (a * (lg - 3)) / x :=
          div_le_div_of_nonneg_right e2 hx0.le
      _ ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx1
  have hexpH : (H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3)) ≤ Ae * B := by
    rw [hAe, hB, ← Real.rpow_natCast (H : ℝ) 6, ← Real.rpow_add hH0, ← Real.rpow_add hH0,
      ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    have : (a - 1) * (lg - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    push_cast
    nlinarith
  have term2 : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) ≤
      2 ^ 26 * D * Ae := by
    have hT10 : 9 * (T : ℝ) + 1 ≤ 10 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have e : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) =
        2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) := by ring
    rw [e]
    have hH6 : 0 ≤ (H : ℝ) ^ 6 := by positivity
    calc 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) ≤
          2 ^ 26 * (10 * (D * (H : ℝ) ^ ((4 : ℝ) / k))) * (H : ℝ) ^ 6 *
            ((H : ℝ) ^ (a * (lg - 3)) / (16 * B)) := by
          gcongr
          linarith
      _ = 2 ^ 26 * (10 / 16) * D *
          ((H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3))) / B := by
          field_simp
      _ ≤ 2 ^ 26 * (10 / 16) * D * (Ae * B) / B := by gcongr
      _ = 2 ^ 26 * (10 / 16) * D * Ae := by field_simp
      _ ≤ 2 ^ 26 * D * Ae := by
          have : 0 ≤ D * Ae := mul_nonneg (by linarith) hAe0
          linarith
  rw [hC₂]
  linarith [hcount, term1, term2]

/-- **The rank-three count gives every exponent above `3 log₂ φ ≈ 2.083`.** -/
@[blueprint (title := "Rank3KCount implies every exponent above 3 log2 phi ~ 2.083 is a mark")]
theorem rank3KCount_mark (hK : Rank3KCount) {p q : ℕ} (hq : 0 < q)
    (hpq : 3 * (q : ℝ) * lg < p) : ExceptionExponent p q := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hlh : 1 / 2 ≤ lg := half_le_lg
  have hl0 : 0 < lg := lg_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p : ℝ) / q := ⟨_, rfl⟩
  have hep : e * q = p := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hS : 3 * lg < e := by
    have h1 : e * q = p := hep
    have h : 3 * lg * q < e * q := by rw [h1]; linarith
    exact lt_of_mul_lt_mul_right h hq'.le
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = e - 3 * lg := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; linarith
  obtain ⟨C, hC⟩ := hK (s / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / s)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hks : 4 / (k : ℝ) ≤ s / 2 := by
    rw [div_lt_iff₀ hs0] at hk
    rw [div_le_iff₀ hk0]; linarith
  obtain ⟨Ck, hCk⟩ := card_divisors_pow_le k
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * ((32 : ℝ) ^ (lg + s / 4) / (s / 4 * Real.log 2)) +
      5184 + 6553600 * (2 * |C| + 1) + 2 ^ 26 * (((Ck + 1) * 577 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hC₂]; positivity
  refine ⟨⌈C₂ ^ q⌉₊, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero, Set.ncard_empty, zero_pow hq.ne']; exact Nat.zero_le _
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have htot : ((exceptions H).ncard : ℝ) ≤ C₂ * (H : ℝ) ^ e := by
    rw [hC₂]
    exact rank3K_count (by positivity) hC hH (by positivity) (by linarith) (by linarith) hk0 hk1
      (by linarith) hCk
  have hAq : ((H : ℝ) ^ e) ^ q = (H : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ e) q, ← Real.rpow_mul hH0.le, hep, Real.rpow_natCast]
  have hfin : ((exceptions H).ncard : ℝ) ^ q ≤ C₂ ^ q * (H : ℝ) ^ p := by
    rw [← hAq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htot q
  have hceil : C₂ ^ q * (H : ℝ) ^ p ≤ (⌈C₂ ^ q⌉₊ : ℝ) * (H : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hfin.trans hceil

set_option maxHeartbeats 4000000 in
/-- The count of `thetaCapMark` at one height: depth `2^n ∈ [16 H^μ, 32 H^μ]`, level
`E₀ = c₀ H^a` with `aλ = θ(3 − μ) + ε` above the rank-three bound. -/
theorem theta_count {θ ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ H n k : ℕ, 16 * H ^ 2 ≤ 2 ^ n →
      (∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0) →
      ((excPolys H n k).card : ℝ) ≤ C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ θ))
    {H : ℕ} (hH : 0 < H) {e δ μ σ a : ℝ} {k Ck : ℕ} (hθ0 : 0 ≤ θ) (hμ2 : 2 ≤ μ) (hμ3 : μ ≤ 3)
    (hσ : σ = θ * (3 - μ)) (hδ0 : 0 < δ) (hεe : σ + μ * lg + ε ≤ e)
    (hδe : μ * (lg + δ) ≤ e) (ha : a * lg = σ + ε) (hk0 : (0 : ℝ) < k) (hk1 : 1 ≤ k)
    (hexp : 6 + 4 / k + a * (lg - 3) - μ ≤ e)
    (hCk : ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ k ≤ Ck * m) :
    ((exceptions H).ncard : ℝ) ≤
      2 * (28 * ((32 : ℝ) ^ (lg + δ) / (δ * Real.log 2)) + 5184 +
        6553600 * (2 * |C| + 1) + 2 ^ 26 * (((Ck + 1) * 577 : ℕ) : ℝ)) * (H : ℝ) ^ e := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hl0 : 0 < lg := lg_pos
  have hlh : 1 / 2 ≤ lg := half_le_lg
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (32 : ℝ) ^ (lg + δ) / (δ * Real.log 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * |C| := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 64 * (K₁ + 1) ^ (1 / lg) := ⟨_, rfl⟩
  have hc₀l : c₀ ^ lg = 64 ^ lg * (K₁ + 1) := by
    rw [hc₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hl0.ne', Real.rpow_one]
  have hc₀1 : 64 ≤ c₀ := by
    rw [hc₀]
    have : 1 ≤ (K₁ + 1) ^ (1 / lg) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * C₁ + 5184 + 6553600 * (K₁ + 1) + 2 ^ 26 * D) :=
    ⟨_, rfl⟩
  rw [← hC₁, ← hK₁, ← hD, ← hC₂]
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℝ, Ae = (H : ℝ) ^ e := ⟨_, rfl⟩
  rw [← hAe]
  have hAe0 : 0 ≤ Ae := by rw [hAe]; positivity
  have hμ0 : 0 < μ := by linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact mul_nonneg hθ0 (by linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (H : ℝ) ^ μ := ⟨_, rfl⟩
  have hH2B : (H : ℝ) ^ 2 ≤ B := by
    rw [hB, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by push_cast; linarith)
  have hB1 : 1 ≤ B := by rw [hB]; exact Real.one_le_rpow hH1 hμ0.le
  have hB0 : 0 < B := by linarith
  -- the depth
  have hexn : ∃ n : ℕ, 16 * B ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * B) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.find hexn := ⟨_, rfl⟩
  have hx1 : 16 * B ≤ (2 : ℝ) ^ n := by rw [hn]; exact Nat.find_spec hexn
  have hx2 : (2 : ℝ) ^ n ≤ 32 * B := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · have hmin := Nat.find_min hexn (show n - 1 < Nat.find hexn by omega)
      have hlt : (2 : ℝ) ^ (n - 1) < 16 * B := not_le.mp hmin
      have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  have hnH : 16 * H ^ 2 ≤ 2 ^ n := by
    have : (16 : ℝ) * (H : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by linarith
    exact_mod_cast this
  have hHn : H ≤ 2 ^ n := by
    have := Nat.le_self_pow (two_ne_zero) H
    omega
  obtain ⟨T, hT1, hTb, hTk⟩ := divisor_T (H := H) hH hCk
  -- the rank-three bound
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, R₃ = C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ θ) :=
    ⟨_, rfl⟩
  have hR : ExcTri H n R₃ := by
    intro k'
    rcases cell_trichotomy' (k := k') hnH with h1 | h3 | hP
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hR₃ ▸ hC H n k' hnH h3))
    · exact Or.inr (Or.inr hP)
  have hR3le : R₃ ≤ K₁ * (H : ℝ) ^ (σ + ε) := by
    have hH3 : (H : ℝ) ^ 3 = (H : ℝ) ^ (3 - μ) * B := by
      rw [hB, ← Real.rpow_add hH0, sub_add_cancel]; norm_cast
    have hq : ((H : ℝ) ^ 3 / 2 ^ n) ^ θ ≤ (H : ℝ) ^ σ := by
      have h1 : (H : ℝ) ^ 3 / 2 ^ n ≤ (H : ℝ) ^ (3 - μ) := by
        rw [div_le_iff₀ (by positivity), hH3]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc ((H : ℝ) ^ 3 / 2 ^ n) ^ θ ≤ ((H : ℝ) ^ (3 - μ)) ^ θ :=
            Real.rpow_le_rpow (by positivity) h1 hθ0
        _ = (H : ℝ) ^ σ := by rw [← Real.rpow_mul hH0.le, hσ]; ring_nf
    have hHl : 1 ≤ (H : ℝ) ^ σ := Real.one_le_rpow hH1 hσ0
    have hHε : 0 ≤ (H : ℝ) ^ ε := by positivity
    have h1 : 1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ θ ≤ 2 * (H : ℝ) ^ σ := by linarith
    have h2 : R₃ ≤ |C| * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ θ) := by
      rw [hR₃]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hHε
    calc R₃ ≤ |C| * (H : ℝ) ^ ε * (2 * (H : ℝ) ^ σ) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = K₁ * ((H : ℝ) ^ σ * (H : ℝ) ^ ε) := by rw [hK₁]; ring
      _ = K₁ * (H : ℝ) ^ (σ + ε) := by rw [Real.rpow_add hH0]
  -- the level
  have ha0 : 0 ≤ a := by
    have : 0 ≤ a * lg := by rw [ha]; linarith
    exact (mul_nonneg_iff_of_pos_right hl0).mp this
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = c₀ * (H : ℝ) ^ a := ⟨_, rfl⟩
  have hHa : 1 ≤ (H : ℝ) ^ a := Real.one_le_rpow hH1 ha0
  have hE₀64 : 64 ≤ E₀ := by
    rw [hE₀]; exact hc₀1.trans (le_mul_of_one_le_right (by linarith) hHa)
  have hE₀0 : 0 < E₀ := by linarith
  have h64l1 : (1 : ℝ) ≤ 64 ^ lg := Real.one_le_rpow (by norm_num) hl0.le
  have h64l : (64 : ℝ) ^ lg ≤ 64 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hl1
  have hE₀l : E₀ ^ lg = 64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (σ + ε) := by
    rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le, ha, hc₀l]
  have hHσ0 : 0 ≤ (H : ℝ) ^ (σ + ε) := by positivity
  have hV : Vexc n E₀ = 14 * n + 81 + 1600 * E₀ ^ lg := rfl
  have h3 : R₃ < Vexc n E₀ := by
    rw [hV, hE₀l]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : K₁ * (H : ℝ) ^ (σ + ε) ≤ 1600 * (64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (σ + ε)) := by
      have h2 : K₁ + 1 ≤ 64 ^ lg * (K₁ + 1) := le_mul_of_one_le_left (by linarith) h64l1
      have : K₁ ≤ 1600 * (64 ^ lg * (K₁ + 1)) := by linarith
      exact (mul_le_mul_of_nonneg_right this hHσ0).trans_eq (by ring)
    linarith
  have hcount := exceptions_le_R hnH hHn hTb hR hE₀64 h3
  rw [hV] at hcount
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2 hcount
  have hx0 : 0 < x := by linarith
  -- the Fibonacci count
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF] at hcount
  have hFR : (F : ℝ) ≤ 2 * x ^ lg := by
    rw [hF, hxd, ← golden_pow_eq n]; exact fib_le_two_golden n
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hxl : x ^ lg ≤ 32 * (H : ℝ) ^ (μ * lg) := by
    calc x ^ lg ≤ (32 * B) ^ lg := Real.rpow_le_rpow hx0.le hx2 hl0.le
      _ = (32 : ℝ) ^ lg * B ^ lg := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 32 * (H : ℝ) ^ (μ * lg) := by
        rw [hB, ← Real.rpow_mul hH0.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hl1
  have hμlA : (H : ℝ) ^ (μ * lg) ≤ Ae := by
    rw [hAe]; exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hP3 : (H : ℝ) ^ (σ + ε) * (H : ℝ) ^ (μ * lg) ≤ Ae := by
    rw [← Real.rpow_add hH0, hAe]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hxl0 : 0 ≤ x ^ lg := by positivity
  -- the depth term `n x^λ`
  have hnx : (n : ℝ) * x ^ lg ≤ C₁ * Ae := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    rw [hxd, Real.log_pow, ← hxd] at hlog
    have hn1 : (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hδ0] at hlog
      linarith
    have hxlδ : x ^ δ * x ^ lg = x ^ (lg + δ) := by rw [← Real.rpow_add hx0]; ring_nf
    have hxB : x ^ (lg + δ) ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
      calc x ^ (lg + δ) ≤ (32 * B) ^ (lg + δ) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
        _ = (32 : ℝ) ^ (lg + δ) * B ^ (lg + δ) := Real.mul_rpow (by norm_num) hB0.le
        _ ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
          rw [hB, ← Real.rpow_mul hH0.le, hAe]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    calc (n : ℝ) * x ^ lg ≤ x ^ δ / (δ * Real.log 2) * x ^ lg :=
          mul_le_mul_of_nonneg_right hn1 hxl0
      _ = x ^ (lg + δ) / (δ * Real.log 2) := by rw [← hxlδ]; ring
      _ ≤ (32 : ℝ) ^ (lg + δ) * Ae / (δ * Real.log 2) :=
          div_le_div_of_nonneg_right hxB (by positivity)
      _ = C₁ * Ae := by rw [hC₁]; ring
  -- the free-cell term
  have term1 : (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
      (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by
    have hE : E₀ ^ lg ≤ 64 * (K₁ + 1) * (H : ℝ) ^ (σ + ε) := by
      rw [hE₀l]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64l (by linarith)) hHσ0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
          (14 * n + 81 + 1600 * (64 * (K₁ + 1) * (H : ℝ) ^ (σ + ε))) * (2 * x ^ lg) := by
          apply mul_le_mul _ hFR hF0 (by positivity)
          linarith
      _ = 28 * ((n : ℝ) * x ^ lg) + 162 * x ^ lg +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (σ + ε) * x ^ lg) := by ring
      _ ≤ 28 * (C₁ * Ae) + 162 * (32 * (H : ℝ) ^ (μ * lg)) +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (σ + ε) * (32 * (H : ℝ) ^ (μ * lg))) := by gcongr
      _ = 28 * (C₁ * Ae) + 5184 * (H : ℝ) ^ (μ * lg) +
          6553600 * (K₁ + 1) * ((H : ℝ) ^ (σ + ε) * (H : ℝ) ^ (μ * lg)) := by ring
      _ ≤ 28 * (C₁ * Ae) + 5184 * Ae + 6553600 * (K₁ + 1) * Ae := by gcongr
      _ = (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by ring
  -- the plane term
  have hTR : (T : ℝ) ≤ D * (H : ℝ) ^ ((4 : ℝ) / k) := by
    have hTkR : (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := by
      have : T ^ k ≤ ((Ck + 1) * 577) * H ^ 4 := by rw [mul_assoc]; exact hTk
      rw [hD]; exact_mod_cast this
    have hpow : (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k = D ^ k * (H : ℝ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ ((4 : ℝ) / k)) k, ← Real.rpow_mul hH0.le,
        div_mul_cancel₀ _ hk0.ne']
      norm_num
    have hDk : D ≤ D ^ k := le_self_pow₀ hD1 (by omega)
    have h : (T : ℝ) ^ k ≤ (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k := by
      rw [hpow]
      calc (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := hTkR
        _ ≤ D ^ k * (H : ℝ) ^ 4 := by gcongr
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h
  have hE3 : E₀ ^ lg / (x * E₀ ^ 3) ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) := by
    have e1 : E₀ ^ lg / (x * E₀ ^ 3) = E₀ ^ (lg - 3) / x := by
      rw [Real.rpow_sub hE₀0, show (E₀ ^ (3 : ℝ)) = E₀ ^ 3 by norm_cast]
      field_simp
    have e2 : E₀ ^ (lg - 3) ≤ (H : ℝ) ^ (a * (lg - 3)) := by
      rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le]
      have : c₀ ^ (lg - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have h0 : 0 ≤ (H : ℝ) ^ (a * (lg - 3)) := by positivity
      calc c₀ ^ (lg - 3) * (H : ℝ) ^ (a * (lg - 3)) ≤ 1 * (H : ℝ) ^ (a * (lg - 3)) :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := one_mul _
    rw [e1]
    calc E₀ ^ (lg - 3) / x ≤ (H : ℝ) ^ (a * (lg - 3)) / x :=
          div_le_div_of_nonneg_right e2 hx0.le
      _ ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx1
  have hexpH : (H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3)) ≤ Ae * B := by
    rw [hAe, hB, ← Real.rpow_natCast (H : ℝ) 6, ← Real.rpow_add hH0, ← Real.rpow_add hH0,
      ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    push_cast
    linarith
  have term2 : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) ≤
      2 ^ 26 * D * Ae := by
    have hT10 : 9 * (T : ℝ) + 1 ≤ 10 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have e : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) =
        2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) := by ring
    rw [e]
    have hH6 : 0 ≤ (H : ℝ) ^ 6 := by positivity
    calc 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) ≤
          2 ^ 26 * (10 * (D * (H : ℝ) ^ ((4 : ℝ) / k))) * (H : ℝ) ^ 6 *
            ((H : ℝ) ^ (a * (lg - 3)) / (16 * B)) := by
          gcongr
          linarith
      _ = 2 ^ 26 * (10 / 16) * D *
          ((H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3))) / B := by
          field_simp
      _ ≤ 2 ^ 26 * (10 / 16) * D * (Ae * B) / B := by gcongr
      _ = 2 ^ 26 * (10 / 16) * D * Ae := by field_simp
      _ ≤ 2 ^ 26 * D * Ae := by
          have : 0 ≤ D * Ae := mul_nonneg (by linarith) hAe0
          linarith
  rw [hC₂]
  linarith [hcount, term1, term2]

/-! ## The cap as a function of the rank-three exponent -/

/-- **The rank-three count with exponent `θ` (node).**  Every cell of depth `n`
(`16 H² ≤ 2^n`) whose members span `ℤ³` holds at most `C H^ε (1 + (H³/2^n)^θ)` exceptions.
`θ = 1` is a theorem (`rank3ThetaCount_one`, the member count `LatticeMark.rank3_card_le`);
`θ = (2 + λ)/3` is what `LatticeLine.rank3_exc_le` gives at `2^n ≈ H^2.58` (a saving along one
lattice direction); `θ = (1 + 2λ)/3` would be a saving along two directions; `θ = λ` is
`Rank3KCount`. -/
def Rank3ThetaCount (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ H n k : ℕ, 16 * H ^ 2 ≤ 2 ^ n →
    (∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0) →
    ((excPolys H n k).card : ℝ) ≤ C * (H : ℝ) ^ ε * (1 + ((H : ℝ) ^ 3 / 2 ^ n) ^ θ)

/-- The depth exponent balancing the free-cell and plane terms: `2^n ≈ H^μ`. -/
noncomputable def thetaDepth (θ : ℝ) : ℝ := (9 * θ - 6 * lg) / (3 * θ - lg - lg ^ 2)

/-- The cap of the method with rank-three exponent `θ`: `μλ + θ(3 − μ)`, `μ = thetaDepth θ`.
Values (`λ ≈ 0.69424`): `θ = 1` gives `≈ 2.1895` (`kCapMark`), `θ = (2 + λ)/3` gives
`≈ 2.1682` (`lineCapMark`), `θ = (1 + 2λ)/3` gives `≈ 2.1363`, `θ = λ` gives `3λ ≈ 2.0827`. -/
noncomputable def thetaCap (θ : ℝ) : ℝ := thetaDepth θ * lg + θ * (3 - thetaDepth θ)

/-- The exponent arithmetic of `thetaCapMark` (identity
`(6 − μ)λ + θ(3 − μ)(λ − 3) = λ (μλ + θ(3 − μ))` given `μ(3θ − λ − λ²) = 9θ − 6λ`). -/
theorem theta_exponent {l θ μ e s ε a k : ℝ} (hl0 : 0 < l)
    (hμ : μ * (3 * θ - l - l ^ 2) = 9 * θ - 6 * l)
    (hs : s = e - (μ * l + θ * (3 - μ))) (hε : ε = s / 2) (hs0 : 0 ≤ s)
    (ha : a * l = θ * (3 - μ) + ε) (hk : 4 / k ≤ s) (hl3 : l ≤ 3) :
    6 + 4 / k + a * (l - 3) - μ ≤ e := by
  have key : (6 - μ) * l + θ * (3 - μ) * (l - 3) = l * (μ * l + θ * (3 - μ)) := by
    linear_combination hμ
  have e1 : (6 + 4 / k + a * (l - 3) - μ) * l =
      l * e - l * s + ε * (l - 3) + 4 / k * l := by
    have : a * (l - 3) * l = (θ * (3 - μ) + ε) * (l - 3) := by rw [← ha]; ring
    linear_combination this + key + l * hs
  have h1 : ε * (l - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by rw [hε]; linarith) (by linarith)
  have h2 : 4 / k * l ≤ s * l := mul_le_mul_of_nonneg_right hk hl0.le
  have : (6 + 4 / k + a * (l - 3) - μ) * l ≤ e * l := by rw [e1]; nlinarith
  exact le_of_mul_le_mul_right this hl0

/-- **The ruler from a rank-three exponent.**  If rank-three cells hold `≲ H^ε M^θ` exceptions
(`M = H³ 2^-n`, `λ ≤ θ`), every exponent above `thetaCap θ` is a mark. -/
@[blueprint (title := "A rank-three exponent theta gives every exponent above thetaCap theta")]
theorem thetaCapMark {θ : ℝ} (hθ1 : lg ≤ θ) (hθ : Rank3ThetaCount θ) {p q : ℕ} (hq : 0 < q)
    (hpq : (q : ℝ) * thetaCap θ < p) : ExceptionExponent p q := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hlh : 1 / 2 ≤ lg := half_le_lg
  have hl0 : 0 < lg := lg_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p : ℝ) / q := ⟨_, rfl⟩
  have hep : e * q = p := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hS : thetaCap θ < e := by
    have h : thetaCap θ * q < e * q := by rw [hep]; linarith
    exact lt_of_mul_lt_mul_right h hq'.le
  have hden : 0 < 3 * θ - lg - lg ^ 2 := by nlinarith
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = thetaDepth θ := ⟨_, rfl⟩
  have hμ : μ * (3 * θ - lg - lg ^ 2) = 9 * θ - 6 * lg := by
    rw [hμdef, thetaDepth, div_mul_cancel₀ _ hden.ne']
  have hμ2 : 2 ≤ μ := by
    rw [hμdef, thetaDepth, le_div_iff₀ hden]; nlinarith
  have hμ3 : μ ≤ 3 := by
    rw [hμdef, thetaDepth, div_le_iff₀ hden]; nlinarith
  have hμ0 : 0 < μ := by linarith
  have hcap : thetaCap θ = μ * lg + θ * (3 - μ) := by rw [thetaCap, hμdef]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = θ * (3 - μ) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact mul_nonneg hθ0 (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = e - (μ * lg + θ * (3 - μ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef, ← hcap]; linarith
  obtain ⟨C, hC⟩ := hθ (s / 2) (by positivity)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s / μ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hμδ : μ * δ = s := by rw [hδdef]; field_simp
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (σ + s / 2) / lg := ⟨_, rfl⟩
  have ha : a * lg = σ + s / 2 := by rw [hadef]; field_simp
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / s)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hks : 4 / (k : ℝ) ≤ s := by
    rw [div_lt_iff₀ hs0] at hk
    rw [div_le_iff₀ hk0]; linarith
  have hexp := theta_exponent (e := e) hl0 hμ hsdef rfl hs0.le (by rw [ha, hσ]) hks
    (by linarith)
  obtain ⟨Ck, hCk⟩ := card_divisors_pow_le k
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * ((32 : ℝ) ^ (lg + δ) / (δ * Real.log 2)) +
      5184 + 6553600 * (2 * |C| + 1) + 2 ^ 26 * (((Ck + 1) * 577 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hC₂]; positivity
  refine ⟨⌈C₂ ^ q⌉₊, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero, Set.ncard_empty, zero_pow hq.ne']; exact Nat.zero_le _
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have htot : ((exceptions H).ncard : ℝ) ≤ C₂ * (H : ℝ) ^ e := by
    rw [hC₂]
    exact theta_count (by positivity) hC hH hθ0 hμ2 hμ3 hσ hδ0 (by rw [hsdef] at *; linarith)
      (by rw [mul_add, hμδ]; linarith) ha hk0 hk1 hexp hCk
  have hAq : ((H : ℝ) ^ e) ^ q = (H : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ e) q, ← Real.rpow_mul hH0.le, hep, Real.rpow_natCast]
  have hfin : ((exceptions H).ncard : ℝ) ^ q ≤ C₂ ^ q * (H : ℝ) ^ p := by
    rw [← hAq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htot q
  have hceil : C₂ ^ q * (H : ℝ) ^ p ≤ (⌈C₂ ^ q⌉₊ : ℝ) * (H : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hfin.trans hceil

/-- The node at `θ = 1` holds: the member count `768 H³ 2^-n` (`rank3_card_le`). -/
theorem rank3ThetaCount_one : Rank3ThetaCount 1 := by
  intro ε hε
  refine ⟨768, fun H n k _ h3 => ?_⟩
  classical
  obtain ⟨f, hf, g, hg, m, hm, hdet⟩ := h3
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hη : (0 : ℝ) < 3 * H / (2 * 2 ^ n) := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp hf
    have : (1 : ℝ) ≤ H := by exact_mod_cast (show (1 : ℤ) ≤ H by omega)
    positivity
  have hc := rank3_card_le H _ _ hη (cellPolys H n k) (fun f hf => cell_body hf)
    ⟨f, cell_body hf, g, cell_body hg, m, cell_body hm, hdet⟩
  have hsub : ((excPolys H n k).card : ℝ) ≤ (cellPolys H n k).card := by
    exact_mod_cast Finset.card_le_card (excPolys_subset H n k)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) ^ ε := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp hf
    exact Real.one_le_rpow (by exact_mod_cast (show (1 : ℤ) ≤ H by omega)) hε.le
  have e : 512 * (H : ℝ) ^ 2 * (3 * H / (2 * 2 ^ n)) = 768 * ((H : ℝ) ^ 3 / 2 ^ n) := by
    field_simp; ring
  rw [e] at hc
  rw [Real.rpow_one]
  have h0 : 0 ≤ (H : ℝ) ^ 3 / 2 ^ n := by positivity
  calc ((excPolys H n k).card : ℝ) ≤ 768 * ((H : ℝ) ^ 3 / 2 ^ n) := hsub.trans hc
    _ ≤ 768 * 1 * (1 + (H : ℝ) ^ 3 / 2 ^ n) := by nlinarith
    _ ≤ 768 * (H : ℝ) ^ ε * (1 + (H : ℝ) ^ 3 / 2 ^ n) := by gcongr

/-- `Rank3KCount` is the node at `θ = λ`. -/
theorem rank3KCount_iff : Rank3KCount ↔ Rank3ThetaCount lg := Iff.rfl

end NormalNumbers.BorelClass.Rank3K
