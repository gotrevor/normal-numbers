/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Band chaining and uniform constants, shape-independent

Read `WalkExponent888.lean` (2026-11-27).  These are the
two shape-independent steps of the `WalkExponent*` closure, with the top level `m` free:

* **`band`**: if each level `μ ∈ [3, m]` turns `H < K X^μ` into `K X^μ ≤ G X^(T μ)` with
  `T μ ≤ 5 μ − 4`, then `K^5 ≤ G H^4` on `[X², K X^m)`.
* **`band_e`**: the same at a rational exponent `n/d` in `pow` form,
  `K^n ≤ G^d H^(n−d)`, with the edge level `μ = 3` replaced by `X^(d T₃) ≤ H^(n−d) X^(3d)`.
* **`uniform_of`**: finitely many levels, each with its own `κ > 0` and `p₀`, share one
  `K ∈ (0, 1]` and one `p₀` when the per-level statement is monotone in both.
-/

namespace NormalNumbers.SqrtTwoRoutes.WalkBand

/-- **Band chaining.**  If every level `μ ∈ [3, m]` turns `H < K X^μ` into `K X^μ ≤ G X^(T μ)`
with `T μ ≤ 5 μ − 4`, then every `H ∈ [X², K X^m)` has `K^5 ≤ G H^4`. -/
theorem band {X H G K : ℝ} (T : ℕ → ℕ) (hX : 1 ≤ X) (hK0 : 0 < K) (hK1 : K ≤ 1)
    (m : ℕ) (h3m : 3 ≤ m) (hT : ∀ μ, 3 ≤ μ → μ ≤ m → T μ + 4 ≤ 5 * μ)
    (hlev : ∀ μ, 3 ≤ μ → μ ≤ m → H < K * X ^ μ → K * X ^ μ ≤ G * X ^ T μ)
    (hlo : X ^ 2 ≤ H) (hhi : H < K * X ^ m) : K ^ 5 ≤ G * H ^ 4 := by
  have hex : ∃ μ, 3 ≤ μ ∧ H < K * X ^ μ := ⟨m, h3m, hhi⟩
  classical
  set μ := Nat.find hex with hμdef
  obtain ⟨h3, hlt⟩ := Nat.find_spec hex
  rw [← hμdef] at h3 hlt
  have hlem : μ ≤ m := Nat.find_min' hex ⟨h3m, hhi⟩
  have X0 : 0 < X := by linarith
  -- the band below: K X^(μ-1) ≤ H
  have hbelow : K * X ^ (μ - 1) ≤ H := by
    by_cases hm : μ = 3
    · rw [hm]
      have : K * X ^ 2 ≤ X ^ 2 := mul_le_of_le_one_left (by positivity) hK1
      simpa using this.trans hlo
    · have := Nat.find_min hex (show μ - 1 < μ by omega)
      exact not_lt.mp fun h => this ⟨by omega, h⟩
  have hc := hlev μ h3 hlem hlt
  have hTμ := hT μ h3 hlem
  have hG : 0 ≤ G := by
    by_contra hneg; rw [not_le] at hneg
    have : G * X ^ T μ < 0 := mul_neg_of_neg_of_pos hneg (pow_pos X0 _)
    have : 0 < K * X ^ μ := by positivity
    linarith
  -- K X^μ ≤ G X^(T μ) ≤ G X^(5μ - 4) = G X^μ (X^(μ-1))^4
  have h1 : K * X ^ μ ≤ G * (X ^ μ * (X ^ (μ - 1)) ^ 4) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hG)
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX (by omega)
  have h2 : K ≤ G * (X ^ (μ - 1)) ^ 4 := by
    have hxm : 0 < X ^ μ := pow_pos X0 _
    have : K * X ^ μ ≤ (G * (X ^ (μ - 1)) ^ 4) * X ^ μ := by linarith [h1]
    exact le_of_mul_le_mul_right this hxm
  have h4 : (K * X ^ (μ - 1)) ^ 4 ≤ H ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbelow 4
  calc K ^ 5 = K * K ^ 4 := by ring
    _ ≤ G * (X ^ (μ - 1)) ^ 4 * K ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = G * (K * X ^ (μ - 1)) ^ 4 := by ring
    _ ≤ G * H ^ 4 := mul_le_mul_of_nonneg_left h4 hG

/-- **Band chaining at exponent `n/d`.**  Levels `μ ∈ [3, m]` turn `H < K X^μ` into
`K X^μ ≤ G X^(T μ)`; above the edge level `d T μ + (n − d) ≤ n μ`; at the edge `μ = 3`,
`X^(d T₃) ≤ H^(n−d) X^(3d)`.  Then `K^n ≤ G^d H^(n−d)` on `H < K X^m`. -/
theorem band_e {X H G K : ℝ} (T : ℕ → ℕ) (n d m : ℕ) (hdn : d ≤ n) (hX : 1 ≤ X) (hK0 : 0 < K)
    (hK1 : K ≤ 1) (h3m : 3 ≤ m) (hT : ∀ μ, 4 ≤ μ → μ ≤ m → d * T μ + (n - d) ≤ n * μ)
    (hlev : ∀ μ, 3 ≤ μ → μ ≤ m → H < K * X ^ μ → K * X ^ μ ≤ G * X ^ T μ)
    (hedge : X ^ (d * T 3) ≤ H ^ (n - d) * X ^ (3 * d)) (hH0 : 0 ≤ H)
    (hhi : H < K * X ^ m) : K ^ n ≤ G ^ d * H ^ (n - d) := by
  have hex : ∃ μ, 3 ≤ μ ∧ H < K * X ^ μ := ⟨m, h3m, hhi⟩
  classical
  set μ := Nat.find hex with hμdef
  obtain ⟨h3, hlt⟩ := Nat.find_spec hex
  rw [← hμdef] at h3 hlt
  have hlem : μ ≤ m := Nat.find_min' hex ⟨h3m, hhi⟩
  have X0 : 0 < X := by linarith
  have hc := hlev μ h3 hlem hlt
  have hG : 0 ≤ G := by
    by_contra hneg; rw [not_le] at hneg
    have : G * X ^ T μ < 0 := mul_neg_of_neg_of_pos hneg (pow_pos X0 _)
    have : 0 < K * X ^ μ := by positivity
    linarith
  -- (K X^μ)^d ≤ (G X^T)^d
  have hd : K ^ d * X ^ (d * μ) ≤ G ^ d * X ^ (d * T μ) := by
    have := pow_le_pow_left₀ (by positivity) hc d
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm μ d, mul_comm (T μ) d] at this
    exact this
  have hXdT : 0 < X ^ (d * T μ) := pow_pos X0 _
  have hKn : K ^ n ≤ K ^ d := pow_le_pow_of_le_one hK0.le hK1 hdn
  by_cases hm : μ = 3
  · -- the edge
    have he : X ^ (d * T μ) ≤ H ^ (n - d) * X ^ (d * μ) := by
      rw [hm, mul_comm d 3]; exact hedge
    have : K ^ d * X ^ (d * T μ) ≤ G ^ d * H ^ (n - d) * X ^ (d * T μ) := by
      calc K ^ d * X ^ (d * T μ) ≤ K ^ d * (H ^ (n - d) * X ^ (d * μ)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = H ^ (n - d) * (K ^ d * X ^ (d * μ)) := by ring
        _ ≤ H ^ (n - d) * (G ^ d * X ^ (d * T μ)) :=
            mul_le_mul_of_nonneg_left hd (pow_nonneg hH0 _)
        _ = G ^ d * H ^ (n - d) * X ^ (d * T μ) := by ring
    exact hKn.trans (le_of_mul_le_mul_right this hXdT)
  · -- above the edge: H ≥ K X^(μ-1)
    have h4 : 4 ≤ μ := by omega
    have hbelow : K * X ^ (μ - 1) ≤ H := by
      have := Nat.find_min hex (show μ - 1 < μ by omega)
      exact not_lt.mp fun h => this ⟨by omega, h⟩
    have hTμ := hT μ h4 hlem
    have hpow : K ^ (n - d) * X ^ ((n - d) * (μ - 1)) ≤ H ^ (n - d) := by
      have := pow_le_pow_left₀ (by positivity) hbelow (n - d)
      rwa [mul_pow, ← pow_mul, mul_comm (μ - 1)] at this
    have hexp : X ^ (d * T μ) ≤ X ^ (d * μ) * X ^ ((n - d) * (μ - 1)) := by
      rw [← pow_add]; apply pow_le_pow_right₀ hX
      have : (n - d) * (μ - 1) + (n - d) = (n - d) * μ := by
        rw [← Nat.mul_succ]; congr 1; omega
      have : d * μ + (n - d) * μ = n * μ := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have : K ^ n * X ^ (d * T μ) ≤ G ^ d * H ^ (n - d) * X ^ (d * T μ) := by
      have hsplit : K ^ n = K ^ d * K ^ (n - d) := by rw [← pow_add]; congr 1; omega
      calc K ^ n * X ^ (d * T μ) ≤ K ^ n * (X ^ (d * μ) * X ^ ((n - d) * (μ - 1))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (K ^ d * X ^ (d * μ)) * (K ^ (n - d) * X ^ ((n - d) * (μ - 1))) := by
            rw [hsplit]; ring
        _ ≤ (G ^ d * X ^ (d * T μ)) * H ^ (n - d) :=
            mul_le_mul hd hpow (by positivity) (by positivity)
        _ = G ^ d * H ^ (n - d) * X ^ (d * T μ) := by ring
    exact le_of_mul_le_mul_right this hXdT

/-- **One constant for finitely many levels.** -/
theorem uniform_of (m : ℕ) (Q : ℕ → ℝ → ℕ → Prop)
    (mono : ∀ μ κ κ' p₀ p₀', κ' ≤ κ → p₀ ≤ p₀' → Q μ κ p₀ → Q μ κ' p₀')
    (h : ∀ μ, 3 ≤ μ → μ ≤ m → ∃ κ > 0, ∃ p₀, Q μ κ p₀) :
    ∃ K > 0, K ≤ 1 ∧ ∃ p₀, ∀ μ, 3 ≤ μ → μ ≤ m → Q μ K p₀ := by
  have key : ∀ S : Finset ℕ, (∀ μ ∈ S, 3 ≤ μ ∧ μ ≤ m) →
      ∃ K > 0, K ≤ 1 ∧ ∃ p₀, ∀ μ ∈ S, Q μ K p₀ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, le_rfl, 0, by simp⟩
    | insert a S ha ih =>
      intro hS
      obtain ⟨K, K0, K1, p₀, hK⟩ := ih fun μ hμ => hS μ (Finset.mem_insert_of_mem hμ)
      obtain ⟨h3, hm⟩ := hS a (Finset.mem_insert_self a S)
      obtain ⟨κ, κ0, pa, hpa⟩ := h a h3 hm
      refine ⟨min K κ, lt_min K0 κ0, (min_le_left _ _).trans K1, max p₀ pa, fun μ hμ => ?_⟩
      rcases Finset.mem_insert.mp hμ with rfl | hμ
      · exact mono _ _ _ _ _ (min_le_right _ _) (le_max_right _ _) hpa
      · exact mono _ _ _ _ _ (min_le_left _ _) (le_max_left _ _) (hK μ hμ)
  obtain ⟨K, K0, K1, p₀, hK⟩ := key (Finset.Icc 3 m) fun μ hμ => Finset.mem_Icc.mp hμ
  exact ⟨K, K0, K1, p₀, fun μ h3 hm => hK μ (Finset.mem_Icc.mpr ⟨h3, hm⟩)⟩

end NormalNumbers.SqrtTwoRoutes.WalkBand
