/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ForbiddenBridge

/-!
# Three-stream linear drift: exact edge potentials for ten maximal sets

The generic telescoping step and the ten weight vectors are ported from an unpublished draft (not part
of this repository).
The potentials are regenerated in the repo (`experiments/trio_components/
balance_cert.py`, Karp minimum cycle mean, then Bellman-Ford), and agree with an independent
computation of the means and spreads on all ten.

At cell `v` the binary digit of `m x` (`m = 1, 3, 5`) is `dm m v = (m v mod 120) / 60`
(`dg_mul`, from `DepthOneKeys.occurs_code`); `centered m v = 2 dm m v - 1`.  A certificate is a
maximal set `C`, integer weights `w`, a positive mean `num / den` and integer potentials `f ≤ span`
with `f v' - f v ≤ den (w · centered v) - num` on every internal edge (`check`).

* `telescope`: the reusable integer edge-potential telescoping step.
* **`drift`** (every real `x`): if the orbit stays in `C` from `M` on, then for every `T`,
  `num T - span ≤ den Σ_m w_m (2 W_m - T)`, `W_m` the ones of `m x` in `[M, M + T)`.
* **`trapped_drift`**: in the actual counts `S_m N = onesCount (m x) N`,
  `num N - K ≤ den D N` for all `N ≥ M`, `D N = Σ_m w_m (2 S_m N - N)`.
* **`escape_of_margin`**: arbitrarily late `N` with `den D N ≤ (num - δ) N`, fixed `δ > 0`, give
  `Escapes C x`.  **`escape_of_half`**: arbitrarily late `N` at which all three frequencies are
  within `ε` of `1/2`, for every `ε > 0`, give `Escapes C x`.
* `ten_ok` (kernel): the ten certificates, keys `(7,0,0), (0,7,7), (3,2,0), (0,5,7), (7,7,0),
  (0,0,7), (7,2,7), (0,5,0), (7,0,7), (0,7,0)`, each a member of `maxima` (`ten_mem`).
* Named forms: `c700_drift` (`6 (S3 + S5 - S1) ≥ 4T - 10` on a trapped window), `c30_drift`
  (`5 (S3 - S1) ≥ T - 4`), `escape30_of_margin` (`S3 - S1 ≤ (1/5 - δ) N` infinitely often).
* Controls: `c700_sharp` (a 6-cycle inside `c700` has mean exactly `1/3`, so the slope is optimal
  for this `w`); `c700_teeth` (the same potentials fail the check at mean `2/3`).

**Weight.**  New sufficient conditions for escape, in three digit streams at once; distinct from the
one-stream `√N` bridge (`ForbiddenBridge`).  Not known facts about `√2`: no result in the repo gives
any of the relative-frequency subsequences for `√2`, `3√2`, `5√2` (OPEN).
-/

namespace NormalNumbers.SqrtTwoRoutes.BalanceDrift

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents OnesTransfer

/-- The digit of `m x` at the shift of cell `v`. -/
def dm (m v : ℕ) : ℕ := m * v % 120 / 60

/-- The centered digit `±1`. -/
def centered (m v : ℕ) : ℤ := 2 * (dm m v : ℤ) - 1

theorem dg_mul {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (n : ℕ) :
    dg ((m : ℝ) * x) n = dm m (cell x n) := by
  have h := occurs_code hm x n 0 (by simp [word3])
  have e : dg ((m : ℝ) * x) n = digitOf 2 (Int.fract ((m : ℝ) * x)) (n + 0) := rfl
  rw [e, h]
  -- v4.36 port: qualified (`_root_.code` now also resolves).
  simp only [word3, DepthOneKeys.code, dm, List.getElem_cons_zero]
  omega

/-- A balance certificate. -/
structure Cert where
  key : ℕ × ℕ × ℕ
  cells : ℕ
  w1 : ℤ
  w3 : ℤ
  w5 : ℤ
  num : ℕ
  den : ℕ
  span : ℕ
  height : List ℕ

/-- The weighted centered digit at cell `v`. -/
def Cert.score (c : Cert) (v : ℕ) : ℤ :=
  c.w1 * centered 1 v + c.w3 * centered 3 v + c.w5 * centered 5 v

/-- The potential. -/
def Cert.pot (c : Cert) (v : ℕ) : ℤ := (c.height.getD v 0 : ℕ)

/-- One cell step with bit `b`. -/
def nx (v b : ℕ) : ℕ := (2 * v + b) % 120

/-- The finite check. -/
def Cert.check (c : Cert) : Bool :=
  decide (0 < c.num) && decide (0 < c.den) && (List.range 120).all fun v =>
    !(c.cells.testBit v) || (decide (c.pot v ≤ c.span) && (List.range 2).all fun b =>
      !(c.cells.testBit (nx v b)) ||
        decide (c.pot (nx v b) - c.pot v ≤ c.den * c.score v - c.num))

theorem Cert.check_pos {c : Cert} (h : c.check = true) : 0 < c.num ∧ 0 < c.den := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem Cert.check_span {c : Cert} (h : c.check = true) {v : ℕ} (hv : v < 120)
    (hC : c.cells.testBit v = true) : c.pot v ≤ c.span := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hC, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem Cert.check_edge {c : Cert} (h : c.check = true) {v b : ℕ} (hv : v < 120) (hb : b < 2)
    (hC : c.cells.testBit v = true) (hC' : c.cells.testBit (nx v b) = true) :
    c.pot (nx v b) - c.pot v ≤ c.den * c.score v - c.num := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hC, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at this
  have := this.2 b hb
  simpa [hC'] using this

/-- **The telescoping step.** -/
theorem telescope (g f : ℕ → ℤ) (a q : ℤ) (h : ∀ i, f (i + 1) - f i ≤ q * g i - a) (T : ℕ) :
    f T - f 0 ≤ q * (∑ i ∈ Finset.range T, g i) - a * T := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ, mul_add, mul_one]
    linarith [h n]

theorem step_bit (x : ℝ) (n : ℕ) : ∃ b < 2, cell x (n + 1) = nx (cell x n) b := by
  unfold nx
  rcases cell_succ x n with h | h
  · exact ⟨0, by norm_num, by rw [h, add_zero]⟩
  · exact ⟨1, by norm_num, h⟩

/-- Ones of `m x` in `[M, M + T)`. -/
noncomputable def W (m : ℕ) (x : ℝ) (M T : ℕ) : ℤ :=
  ∑ t ∈ Finset.range T, (dg ((m : ℝ) * x) (M + t) : ℤ)

theorem sum_centered {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (x : ℝ) (M T : ℕ) :
    ∑ t ∈ Finset.range T, centered m (cell x (M + t)) = 2 * W m x M T - T := by
  simp only [centered, W, Finset.sum_sub_distrib, ← Finset.mul_sum, dg_mul hm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **The drift on a trapped window.** -/
theorem drift {c : Cert} (hc : c.check = true) {x : ℝ} {M : ℕ}
    (H : ∀ n, M ≤ n → c.cells.testBit (cell x n) = true) (T : ℕ) :
    (c.num : ℤ) * T - c.span ≤ c.den * (c.w1 * (2 * W 1 x M T - T) +
      c.w3 * (2 * W 3 x M T - T) + c.w5 * (2 * W 5 x M T - T)) := by
  have hstep : ∀ i, c.pot (cell x (M + (i + 1))) - c.pot (cell x (M + i)) ≤
      c.den * c.score (cell x (M + i)) - c.num := by
    intro i
    obtain ⟨b, hb, e⟩ := step_bit x (M + i)
    rw [show M + (i + 1) = M + i + 1 by ring, e]
    exact c.check_edge hc (cell_bounds x _).2.2 hb (H _ (by omega))
      (by rw [← e]; exact H _ (by omega))
  have ht := telescope (fun i => c.score (cell x (M + i))) (fun i => c.pot (cell x (M + i)))
    c.num c.den hstep T
  have hsum : ∑ i ∈ Finset.range T, c.score (cell x (M + i)) = c.w1 * (2 * W 1 x M T - T) +
      c.w3 * (2 * W 3 x M T - T) + c.w5 * (2 * W 5 x M T - T) := by
    simp only [Cert.score, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_centered (by norm_num), sum_centered (by norm_num), sum_centered (by norm_num)]
  have h0 : c.pot (cell x (M + 0)) ≤ c.span :=
    c.check_span hc (cell_bounds x _).2.2 (H _ (by omega))
  have h1 : 0 ≤ c.pot (cell x (M + T)) := by unfold Cert.pot; positivity
  rw [hsum] at ht
  linarith

/-- The ones count of `m x`, as a real. -/
noncomputable def S (m : ℕ) (x : ℝ) (N : ℕ) : ℝ := (onesCount ((m : ℝ) * x) N : ℝ)

/-- The weighted centered count. -/
noncomputable def D (c : Cert) (x : ℝ) (N : ℕ) : ℝ :=
  c.w1 * (2 * S 1 x N - N) + c.w3 * (2 * S 3 x N - N) + c.w5 * (2 * S 5 x N - N)

theorem S_add (m : ℕ) (x : ℝ) (M T : ℕ) : S m x (M + T) = S m x M + (W m x M T : ℝ) := by
  simp only [S, W, WindowDeficit.onesCount_eq_sum, Finset.sum_range_add]
  push_cast
  ring

/-- **The drift in the actual counts.** -/
theorem trapped_drift {c : Cert} (hc : c.check = true) {x : ℝ} {M : ℕ}
    (H : ∀ n, M ≤ n → c.cells.testBit (cell x n) = true) :
    ∃ K : ℝ, ∀ N, M ≤ N → (c.num : ℝ) * N - K ≤ c.den * D c x N := by
  refine ⟨c.num * M + c.span - c.den * D c x M, fun N hN => ?_⟩
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hd := drift hc H T
  have hd' : ((c.num : ℤ) : ℝ) * T - c.span ≤ c.den * (c.w1 * (2 * (W 1 x M T : ℝ) - T) +
      c.w3 * (2 * (W 3 x M T : ℝ) - T) + c.w5 * (2 * (W 5 x M T : ℝ) - T)) := by
    exact_mod_cast hd
  simp only [D, S_add]
  push_cast at hd' ⊢
  nlinarith [hd']

theorem trapped_of_not_escapes {C : ℕ} {x : ℝ} (h : ¬ Escapes C x) :
    ∃ M, ∀ n, M ≤ n → C.testBit (cell x n) = true := by
  by_contra h'
  push Not at h'
  exact h fun M => by
    obtain ⟨n, hn, hb⟩ := h' M
    exact ⟨n, hn, by simpa using hb⟩

/-- **Escape from a strict linear margin.** -/
theorem escape_of_margin {c : Cert} (hc : c.check = true) {x : ℝ}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, c.den * D c x N ≤ (c.num - δ) * N) :
    Escapes c.cells x := by
  by_contra hE
  obtain ⟨M, H⟩ := trapped_of_not_escapes hE
  obtain ⟨K, hK⟩ := trapped_drift hc H
  obtain ⟨δ, hδ, hN⟩ := h
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / δ)
  obtain ⟨N, hN, hle⟩ := hN (max N₀ M)
  have h1 := hK N (le_trans (le_max_right _ _) hN)
  have h2 : (K / δ) < N := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  rw [div_lt_iff₀ hδ] at h2
  nlinarith

/-- **Escape when all three frequencies approach `1/2` along a subsequence.** -/
theorem escape_of_half {c : Cert} (hc : c.check = true) {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, |S 1 x N - N / 2| ≤ ε * N ∧
      |S 3 x N - N / 2| ≤ ε * N ∧ |S 5 x N - N / 2| ≤ ε * N) :
    Escapes c.cells x := by
  obtain ⟨hn, hd⟩ := c.check_pos hc
  have hnum : (0 : ℝ) < c.num := by exact_mod_cast hn
  have hden : (0 : ℝ) < c.den := by exact_mod_cast hd
  set A : ℝ := |(c.w1 : ℝ)| + |(c.w3 : ℝ)| + |(c.w5 : ℝ)| + 1 with hA
  have hApos : 0 < A := by positivity
  refine escape_of_margin hc ⟨c.num / 2, by positivity, fun N₀ => ?_⟩
  obtain ⟨N, hN, h1, h3, h5⟩ := h (c.num / (4 * c.den * A)) (by positivity) N₀
  refine ⟨N, hN, ?_⟩
  set ε := (c.num : ℝ) / (4 * c.den * A) with hε
  have hNn : (0 : ℝ) ≤ N := by positivity
  have bnd : ∀ (w : ℤ) (s : ℝ), |s - N / 2| ≤ ε * N →
      (w : ℝ) * (2 * s - N) ≤ |(w : ℝ)| * (2 * ε * N) := by
    intro w s hs
    calc (w : ℝ) * (2 * s - N) ≤ |(w : ℝ) * (2 * s - N)| := le_abs_self _
      _ = |(w : ℝ)| * (2 * |s - N / 2|) := by
          rw [abs_mul, show 2 * s - (N : ℝ) = 2 * (s - N / 2) by ring, abs_mul, abs_two]
      _ ≤ |(w : ℝ)| * (2 * (ε * N)) := by gcongr
      _ = |(w : ℝ)| * (2 * ε * N) := by ring
  have hD : D c x N ≤ A * (2 * ε * N) := by
    have := bnd c.w1 _ h1; have := bnd c.w3 _ h3; have := bnd c.w5 _ h5
    have : 0 ≤ 2 * ε * N := by positivity
    simp only [D]; nlinarith
  have hkey : (c.den : ℝ) * (A * (2 * ε * N)) = c.num / 2 * N := by
    rw [hε]; field_simp; ring
  calc (c.den : ℝ) * D c x N ≤ c.den * (A * (2 * ε * N)) := by gcongr
    _ = c.num / 2 * N := hkey
    _ = (c.num - c.num / 2) * N := by ring

/-! ## The ten certificates -/

/-- The `(7, 0, 0)` certificate. -/
def cert700 : Cert :=
  ⟨(7, 0, 0), 76753457045957775873989905312, -1, 1, 1, 1, 3, 10,
   [0, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 4, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    6, 6, 6, 6, 6, 0, 6, 6, 6, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    6, 6, 6, 6, 0, 6, 6, 6, 0, 6, 0, 0, 0, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(0, 7, 7)` certificate. -/
def cert077 : Cert :=
  ⟨(0, 7, 7), 30219760951451047605244088085905408, 1, -1, -1, 1, 3, 10,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 0, 0, 0, 6, 0, 6, 6, 6, 0, 6, 6, 6, 6,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 6,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 4, 0, 8, 8, 8, 0, 8, 0, 0, 0, 0, 0]⟩

/-- The `(3, 2, 0)` certificate. -/
def cert320 : Cert :=
  ⟨(3, 2, 0), 1172214493065933312983960, -1, 1, 0, 2, 5, 8,
   [0, 0, 0, 6, 6, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
    8, 8, 8, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(0, 5, 7)` certificate. -/
def cert057 : Cert :=
  ⟨(0, 5, 7), 133740942483595780889468563301072896, 1, -1, 0, 2, 5, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 8, 8, 8, 8, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 6, 6, 0, 0, 0]⟩

/-- The `(7, 7, 0)` certificate. -/
def cert770 : Cert :=
  ⟨(7, 7, 0), 78005942566612050327243034040, -1, -1, 1, 1, 3, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 8,
    8, 8, 8, 8, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    4, 4, 4, 4, 0, 4, 4, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 8, 8, 8,
    8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(0, 0, 7)` certificate. -/
def cert007 : Cert :=
  ⟨(0, 0, 7), 154182679914540907106804682289315840, 1, 1, -1, 1, 3, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 0,
    0, 0, 0, 0, 0, 8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0,
    0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(7, 2, 7)` certificate. -/
def cert727 : Cert :=
  ⟨(7, 2, 7), 1188423614061682568345685033887, -1, 1, -1, 1, 3, 8,
   [4, 4, 4, 4, 4, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 4, 6, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8,
    8, 8, 8, 0, 0, 8, 8, 0, 0, 0, 4, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(0, 5, 0)` certificate. -/
def cert050 : Cert :=
  ⟨(0, 5, 0), 1296815478419153375719723313350574080, 1, -1, 1, 1, 3, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 4, 0, 0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 6, 0, 0, 0, 0, 6, 6, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 4, 4, 4, 4, 4]⟩

/-- The `(7, 0, 7)` certificate. -/
def cert707 : Cert :=
  ⟨(7, 0, 7), 1188423614127399094107201573824, -1, 1, -1, 1, 3, 8,
   [0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 4, 0, 0, 4, 4, 4, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 8, 8, 0, 8, 8, 8, 0, 0, 0, 4, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The `(0, 7, 0)` certificate. -/
def cert070 : Cert :=
  ⟨(0, 7, 0), 19672709877444971822123539646906368, 1, -1, 1, 1, 3, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 4, 0, 0, 0, 8, 8, 8, 0, 8, 8, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 6, 6, 4, 4, 4, 0, 0, 4, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0]⟩

/-- The ten certificates (potentials from
`balance_cert.py`). -/
def ten : List Cert :=
  [cert700, cert077, cert320, cert057, cert770, cert007, cert727, cert050, cert707, cert070]

theorem ten_ok : ten.all Cert.check = true := by decide +kernel

theorem ten_mem : ten.all (fun c => decide ((c.key, c.cells) ∈ maxima)) = true := by decide +kernel

theorem ten_check {c : Cert} (hc : c ∈ ten) : c.check = true := List.all_eq_true.1 ten_ok c hc

/-- Short names. -/
abbrev c700cert : Cert := cert700

/-- The thirty-cell `(3, 2, 0)` certificate. -/
abbrev c30cert : Cert := cert320

theorem c700cert_cells : c700cert.cells = ForbiddenEscape.c700 := by decide

theorem c700cert_check : c700cert.check = true := ten_check (by simp [ten])

theorem c30cert_check : c30cert.check = true := ten_check (by simp [ten])

/-- **`(7, 0, 0)`**: a trapped window of length `T` has `6 (W3 + W5 - W1) ≥ 4T - 10`. -/
theorem c700_drift {x : ℝ} {M : ℕ}
    (H : ∀ n, M ≤ n → ForbiddenEscape.c700.testBit (cell x n) = true) (T : ℕ) :
    4 * (T : ℤ) - 10 ≤ 6 * (W 3 x M T + W 5 x M T - W 1 x M T) := by
  have := drift c700cert_check (x := x) (M := M) (by rw [c700cert_cells]; exact H) T
  simp only [c700cert, cert700] at this
  push_cast at this
  linarith

/-- **`(3, 2, 0)`**: a trapped window of length `T` has `5 (W3 - W1) ≥ T - 4`. -/
theorem c30_drift {x : ℝ} {M : ℕ} (H : ∀ n, M ≤ n → c30cert.cells.testBit (cell x n) = true)
    (T : ℕ) : (T : ℤ) - 4 ≤ 5 * (W 3 x M T - W 1 x M T) := by
  have := drift c30cert_check H T
  simp only [c30cert, cert320] at this
  push_cast at this
  linarith

/-- **`(3, 2, 0)` escape** when `S3 - S1 ≤ (1/5 - δ) N` arbitrarily late. -/
theorem escape30_of_margin {x : ℝ}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, S 3 x N - S 1 x N ≤ (1 / 5 - δ) * N) :
    Escapes c30cert.cells x := by
  obtain ⟨δ, hδ, hN⟩ := h
  refine escape_of_margin c30cert_check ⟨10 * δ, by positivity, fun N₀ => ?_⟩
  obtain ⟨N, hN, hle⟩ := hN N₀
  refine ⟨N, hN, ?_⟩
  simp only [D, c30cert, cert320]
  push_cast
  nlinarith

/-- **`(7, 0, 0)` escape** when the three frequencies approach `1/2` along a subsequence. -/
theorem escape700_of_half {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, |S 1 x N - N / 2| ≤ ε * N ∧
      |S 3 x N - N / 2| ≤ ε * N ∧ |S 5 x N - N / 2| ≤ ε * N) :
    Escapes ForbiddenEscape.c700 x := by
  rw [← c700cert_cells]; exact escape_of_half c700cert_check h

/-! ## Controls -/

/-- **Sharpness**: the 6-cycle `5 → 11 → 22 → 45 → 91 → 62 → 5` lies inside `c700` and has score
sum `2`, mean exactly `1/3`; so the slope of `c700_drift` is optimal for this `w`. -/
theorem c700_sharp : [5, 11, 22, 45, 91, 62].all (fun v => ForbiddenEscape.c700.testBit v) = true ∧
    nx 5 1 = 11 ∧ nx 11 0 = 22 ∧ nx 22 1 = 45 ∧ nx 45 1 = 91 ∧ nx 91 0 = 62 ∧ nx 62 1 = 5 ∧
    ([5, 11, 22, 45, 91, 62].map c700cert.score).sum = 2 := by decide +kernel

/-- **Teeth**: the same potentials fail the check at mean `2/3`. -/
theorem c700_teeth : ({ c700cert with num := 2 } : Cert).check = false := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.BalanceDrift
