/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeBudget
import NormalNumbers.CollatzMirror.FourierDualDeepDelta

/-!
# The `3^y` axis at every polynomial rate

Lane G, lap 23.  Lap 6 proved the budget walk decays like `(D+1)^{-21/20}` at dyadic starts
(`budgetDecay`), enough for `Σ_y ‖ν̂(3^y)‖ < ∞` but pointwise only `y^{-1/20}`.  The same strong
induction runs at every exponent once the deep-run bound `cosF ≤ 1/8` (`cosF_deep_all`) is
replaced by `cosF ≤ 7^{-A}/2` (`cosF_deep_delta`, lap 17) and the budget ratio `q` is taken large
enough that `(q/(q-1))^A ≤ 1 + η/4` (`exists_ratio_pow_le`):

* `budgetDecay_pow`: `budG D (u/2^D) ≤ C_A (D+1)^{-A}` for every odd `u`;
* `thD_le_pow`: the three-walk `thD c t 1 ≤ C_A (t+1)^{-A}` (the walk needs budget `D ≥ 2t`);
* **`exists_norm_nuHat_three_pow_le_pow`**: `‖ν̂(3^y)‖ ≤ C_A (y+1)^{-A}` for every two-map `ν`,
  the `3^y`-axis twin of `exists_norm_nuHat_two_pow_le_pow`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-- The ratio of the decay profile, natural exponent: `C/y^A ≤ c^A C/z^A` when `z ≤ c y`. -/
theorem div_pow_le_of_le_mul (A : ℕ) {y z c C : ℝ} (hy : 0 < y) (hz : 0 < z) (hc : 0 < c)
    (hC : 0 ≤ C) (h : z ≤ c * y) : C / y ^ A ≤ c ^ A * C / z ^ A := by
  have h1 : z ^ A ≤ c ^ A * y ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hz.le h A
  have hyA : 0 < y ^ A := pow_pos hy _
  have hzA : 0 < z ^ A := pow_pos hz _
  rw [div_le_div_iff₀ hyA hzA]
  calc C * z ^ A ≤ C * (c ^ A * y ^ A) := mul_le_mul_of_nonneg_left h1 hC
    _ = c ^ A * C * y ^ A := by ring

/-- A budget ratio `q ≥ 3` with `(q/(q-1))^A ≤ 1 + ε`. -/
theorem exists_ratio_pow_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 3 ≤ q ∧ ((q : ℝ) / ((q : ℝ) - 1)) ^ A ≤ 1 + ε := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + (-1))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (-1 : ℝ)
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + (-1))) ^ A) atTop (𝓝 1) := by
    simpa using h1.pow A
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h2).2 (1 + ε) (by linarith))
  refine ⟨max Q 3, le_max_right _ _, ?_⟩
  have := (hQ (max Q 3) (le_max_left _ _)).le
  simpa [sub_eq_add_neg] using this

/-- A geometric sequence in `D/q` beats every power. -/
theorem eventually_geom_small_pow (A : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {q : ℕ}
    (hq : 1 ≤ q) (K' c : ℝ) (hK' : 0 ≤ K') (hc : 0 < c) :
    ∃ D1 : ℕ, ∀ D : ℕ, D1 ≤ D → K' * ((D : ℝ) + 1) * σ ^ (D / q) ≤ c / ((D : ℝ) + 1) ^ A := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one (A + 1)
    (by rw [abs_of_pos hσ0]; exact hσ1)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hε : 0 < c / ((2 * (q : ℝ)) ^ (A + 1) * (K' + 1)) := by positivity
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε)
  refine ⟨q * (J + 1), fun D hD => ?_⟩
  set j := D / q with hjdef
  have hj : J + 1 ≤ j := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hD)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hDq : (D : ℝ) + 1 ≤ 2 * q * j := by
    have h1 : D < q * (j + 1) := Nat.lt_mul_div_succ D (by omega)
    have h2 : (D : ℝ) + 1 ≤ q * ((j : ℝ) + 1) := by exact_mod_cast h1
    nlinarith
  have hsmall := (hJ j (by omega)).le
  have hD0 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hp : (0 : ℝ) ≤ σ ^ j := by positivity
  have hcube : ((D : ℝ) + 1) ^ (A + 1) ≤ (2 * q * j) ^ (A + 1) := pow_le_pow_left₀ hD0.le hDq _
  have hQ : (0 : ℝ) < (2 * (q : ℝ)) ^ (A + 1) := by positivity
  calc K' * ((D : ℝ) + 1) * σ ^ j * ((D : ℝ) + 1) ^ A
      = K' * (((D : ℝ) + 1) ^ (A + 1) * σ ^ j) := by ring
    _ ≤ K' * ((2 * q * j) ^ (A + 1) * σ ^ j) := by gcongr
    _ = K' * (2 * (q : ℝ)) ^ (A + 1) * ((j : ℝ) ^ (A + 1) * σ ^ j) := by ring
    _ ≤ (K' + 1) * (2 * (q : ℝ)) ^ (A + 1) *
          (c / ((2 * (q : ℝ)) ^ (A + 1) * (K' + 1))) := by
        have : (0 : ℝ) ≤ (j : ℝ) ^ (A + 1) * σ ^ j := by positivity
        gcongr
        linarith
    _ = c := by field_simp

set_option maxHeartbeats 2000000 in
/-- **The induction step of the budget decay, every exponent.** -/
theorem budG_step_pow (A : ℕ) : ∃ D1 : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ D : ℕ, D1 ≤ D →
    (∀ D' < D, ∀ u : ℤ, Odd u → budG D' ((u : ℝ) / 2 ^ D') ≤ C / ((D' : ℝ) + 1) ^ A) →
    ∀ u : ℤ, Odd u → budG D ((u : ℝ) / 2 ^ D) ≤ C / ((D : ℝ) + 1) ^ A := by
  classical
  obtain ⟨N0, hdeep⟩ := cosF_deep_delta (δ := 1 / (2 * 7 ^ A)) (by positivity)
  set N1 := N0 + 1 with hN1
  set η : ℝ := gamW / 4 ^ N1 with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos gamW_pos (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    exact gamW_le_one.trans (one_le_pow₀ (by norm_num))
  obtain ⟨q, hq3, hqη⟩ := exists_ratio_pow_le A (by positivity : 0 < η / 4)
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := deep_tail_rate
  obtain ⟨Da, hDa⟩ := eventually_geom_small_pow A hσ0 hσ1 (le_refl 1) 1 (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨Db, hDb⟩ := eventually_geom_small_pow A (σ := 8 / 9) (by norm_num) (by norm_num)
    (by omega : 1 ≤ q) ((((N1 + 1 : ℕ) : ℝ) + 1) * (9 / 7 : ℝ) ^ (2 * (N1 + 1))) (η / 2)
    (by positivity) (by positivity)
  refine ⟨Da + Db + 1, fun C hC D hD hIH u hu => ?_⟩
  set x : ℝ := (u : ℝ) / 2 ^ D with hx
  set y := x - round x with hy
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hf0 : 0 < C / ((D : ℝ) + 1) ^ A := div_pos (by linarith) (pow_pos hDpos _)
  have hflow : 1 / ((D : ℝ) + 1) ^ A ≤ C / ((D : ℝ) + 1) ^ A :=
    div_le_div_of_nonneg_right hC (pow_pos hDpos _).le
  have hy_low : 1 / (2 : ℝ) ^ D ≤ |y| := abs_sub_round_dyadic hD1 hu
  have hy_pos : 0 < |y| := lt_of_lt_of_le (by positivity) hy_low
  -- children: `F a = budG (D - a) (9^K 2^a x) ≤ C/(D-a+1)^A` for `1 ≤ a ≤ D`
  have hchild : ∀ K a : ℕ, 1 ≤ a → a ≤ D →
      budG (D - a) (9 ^ K * 2 ^ a * x) ≤ C / (((D - a : ℕ) : ℝ) + 1) ^ A := by
    intro K a ha1 haD
    rw [hx, child_dyadic K D a haD u]
    exact hIH (D - a) (by omega) _ (Odd.mul (Odd.pow (by decide)) hu)
  -- the generic split
  have hsplit : ∀ K m : ℕ, 1 ≤ K → m ≤ D → ∀ B1 : ℝ, 0 ≤ B1 →
      (∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ K * 2 ^ a * x) ≤ B1) →
      budG D x ≤ ((K : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m) + B1 * cosF K x := by
    intro K m hK hmD B1 hB1 hFm
    have h1 := budG_le_split K D x
    have h2 := sum_budH_mul_le (m := m) (D := D) hK (by omega) x
      (F := fun a => budG (D - a) (9 ^ K * 2 ^ a * x)) hB1
      (fun a => budG_le_one _ _) hFm
    have h3 := split_small_le (K := K) hmD
    linarith
  by_cases hdp : 36 ^ N1 * |y| ≤ epsW
  · -- deep: the shell index `n ≥ N1`
    have hex : ∃ n : ℕ, epsW < 36 ^ (n + 1) * |y| := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (epsW / |y|) (by norm_num : (1 : ℝ) < 36)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hy_pos] at hn
      have : (36 : ℝ) ^ n ≤ 36 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    set n := Nat.find hex with hn
    have hn_exit : epsW < 36 ^ (n + 1) * |y| := Nat.find_spec hex
    have hnN : N1 ≤ n := by
      by_contra hlt
      push_neg at hlt
      have : (36 : ℝ) ^ (n + 1) ≤ 36 ^ N1 := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right this (abs_nonneg y)
      linarith
    have hn_run : 36 ^ n * |y| ≤ epsW := by
      have hpos : 0 < n := by omega
      have := Nat.find_min hex (show n - 1 < n by omega)
      push_neg at this
      rwa [show n - 1 + 1 = n by omega] at this
    have hcos : cosF n x ≤ 1 / (2 * 7 ^ A) := hdeep n (by omega) x hn_run hn_exit
    -- `36^n ≤ 2^D`
    have h36 : (36 : ℝ) ^ n ≤ 2 ^ D := by
      have hε1 : epsW ≤ 1 := by unfold epsW; norm_num
      have : (36 : ℝ) ^ n * (1 / 2 ^ D) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hy_low (by positivity)).trans (hn_run.trans hε1)
      rw [mul_one_div, div_le_one (by positivity)] at this
      exact this
    have h154 := shell_bound h36
    set m := D - D / 7 with hm
    have hmD : m ≤ D := by omega
    have h7m : 6 * D ≤ 7 * m := by omega
    have hB1 : ∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ n * 2 ^ a * x) ≤
        7 ^ A * C / ((D : ℝ) + 1) ^ A := by
      intro a ha1 ham
      refine (hchild n a ha1 (by omega)).trans ?_
      refine div_pow_le_of_le_mul A (by positivity) hDpos (by norm_num) (by linarith) ?_
      have : D + 1 ≤ 7 * (D - a + 1) := by omega
      have : ((D : ℝ) + 1) ≤ 7 * (((D - a : ℕ) : ℝ) + 1) := by exact_mod_cast this
      exact this
    have hmain := hsplit n m (by omega) hmD _ (by positivity) hB1
    have htail : ((n : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * n) * (8 / 9) ^ m) ≤
        1 * ((D : ℝ) + 1) * σ ^ (D / 1) := by
      rw [Nat.div_one, one_mul]
      have hnD : (n : ℝ) + 1 ≤ (D : ℝ) + 1 := by
        have : n ≤ D := by omega
        exact_mod_cast (by omega : n + 1 ≤ D + 1)
      exact mul_le_mul hnD (hσ n m D h154 h7m) (by positivity) hDpos.le
    have hsmall := hDa D (by omega)
    have hCD : 0 ≤ C / ((D : ℝ) + 1) ^ A := hf0.le
    have hprod : 7 ^ A * C / ((D : ℝ) + 1) ^ A * cosF n x ≤
        (1 / 2) * (C / ((D : ℝ) + 1) ^ A) := by
      rw [mul_div_assoc]
      have hc0 := cosF_nonneg n x
      calc 7 ^ A * (C / ((D : ℝ) + 1) ^ A) * cosF n x
          ≤ 7 ^ A * (C / ((D : ℝ) + 1) ^ A) * (1 / (2 * 7 ^ A)) := by gcongr
        _ = (1 / 2) * (C / ((D : ℝ) + 1) ^ A) := by field_simp
    have hsm : 1 / 2 / ((D : ℝ) + 1) ^ A ≤ (1 / 2) * (C / ((D : ℝ) + 1) ^ A) := by
      calc 1 / 2 / ((D : ℝ) + 1) ^ A = (1 / 2) * (1 / ((D : ℝ) + 1) ^ A) := by ring
        _ ≤ (1 / 2) * (C / ((D : ℝ) + 1) ^ A) :=
            mul_le_mul_of_nonneg_left hflow (by norm_num)
    linarith
  · -- not deep: a white point within `N1` steps of the all-`b = 2` path
    push_neg at hdp
    have hwhite : ∃ k : ℕ, k ≤ N1 ∧ epsW < |36 ^ k * y - round (36 ^ k * y)| := by
      have hry : round y = 0 := by
        rw [hy, round_sub_intCast, sub_self]
      by_cases hw : epsW < |y|
      · refine ⟨0, by omega, ?_⟩
        rw [pow_zero, one_mul, hry, Int.cast_zero, sub_zero]
        exact hw
      · push_neg at hw
        have hex : ∃ k : ℕ, epsW < 36 ^ k * |y| := ⟨N1, hdp⟩
        set k := Nat.find hex with hk
        have hk_spec : epsW < 36 ^ k * |y| := Nat.find_spec hex
        have hkN : k ≤ N1 := Nat.find_min' hex hdp
        have hk1 : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          rw [this, pow_zero, one_mul] at hk_spec
          linarith
        have hprev : 36 ^ (k - 1) * |y| ≤ epsW := by
          have := Nat.find_min hex (show k - 1 < k by omega)
          push_neg at this
          exact this
        have hup : 36 ^ k * |y| ≤ 36 * epsW := by
          have : (36 : ℝ) ^ k = 36 * 36 ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk1]
          rw [this, mul_assoc]
          linarith
        have hεs : 36 * epsW < 1 / 2 := by unfold epsW; norm_num
        refine ⟨k, hkN, ?_⟩
        have habs : |36 ^ k * y| = 36 ^ k * |y| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 36 ^ k)]
        have hr0 : round (36 ^ k * y) = 0 := by
          rw [round_eq_zero_iff, Set.mem_Ico]
          obtain ⟨h1, h2⟩ := abs_lt.mp (show |36 ^ k * y| < 1 / 2 by rw [habs]; linarith)
          constructor <;> linarith
        rw [hr0, Int.cast_zero, sub_zero, habs]
        exact hk_spec
    obtain ⟨k, hkN, hkw⟩ := hwhite
    set K := N1 + 1 with hK
    have hcos : cosF K x ≤ 1 - η := by
      rw [← cosF_sub_round]
      refine (cosF_le_of_white_iter k y hkw K (by omega)).trans ?_
      have : gamW / 4 ^ N1 ≤ gamW / 4 ^ k :=
        div_le_div_of_nonneg_left gamW_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hkN)
      rw [hη]
      linarith
    set m := D / q with hm
    have hmD : m ≤ D := Nat.div_le_self D q
    have hB1 : ∀ a, 1 ≤ a → a < m → budG (D - a) (9 ^ K * 2 ^ a * x) ≤
        (1 + η / 4) * (C / ((D : ℝ) + 1) ^ A) := by
      intro a ha1 ham
      have hqa : q * a ≤ D := by
        have := Nat.div_mul_le_self D q
        nlinarith
      have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hc : (0 : ℝ) < q / (q - 1) := div_pos (by linarith) (by linarith)
      refine (hchild K a ha1 (by omega)).trans ?_
      refine (div_pow_le_of_le_mul A (by positivity) hDpos hc (by linarith) ?_).trans ?_
      · -- `(q-1)(D+1) ≤ q (D - a + 1)`
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        have : ((D - a : ℕ) : ℝ) = (D : ℝ) - a := by rw [Nat.cast_sub (by omega)]
        rw [this]
        have : (q : ℝ) * a ≤ D := by exact_mod_cast hqa
        nlinarith
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hqη hf0.le
    have hmain := hsplit K m (by omega) hmD _ (by positivity) hB1
    have htail : ((K : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * K) * (8 / 9) ^ m) ≤
        (((N1 + 1 : ℕ) : ℝ) + 1) * (9 / 7 : ℝ) ^ (2 * (N1 + 1)) * ((D : ℝ) + 1) *
          (8 / 9) ^ (D / q) := by
      rw [hK, ← hm]
      have hD1' : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith
      have hX : (0 : ℝ) ≤ (((N1 + 1 : ℕ) : ℝ) + 1) *
          ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) := by positivity
      calc (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m)
          = (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) * 1 := by
            ring
        _ ≤ (((N1 + 1 : ℕ) : ℝ) + 1) * ((9 / 7 : ℝ) ^ (2 * (N1 + 1)) * (8 / 9) ^ m) *
              ((D : ℝ) + 1) := mul_le_mul_of_nonneg_left hD1' hX
        _ = _ := by ring
    have hsmall := hDb D (by omega)
    have hprod : (1 + η / 4) * (C / ((D : ℝ) + 1) ^ A) * cosF K x ≤
        (1 - η / 2) * (C / ((D : ℝ) + 1) ^ A) := by
      have hc0 := cosF_nonneg K x
      calc (1 + η / 4) * (C / ((D : ℝ) + 1) ^ A) * cosF K x
          ≤ (1 + η / 4) * (C / ((D : ℝ) + 1) ^ A) * (1 - η) := by gcongr
        _ = (C / ((D : ℝ) + 1) ^ A) * ((1 + η / 4) * (1 - η)) := by ring
        _ ≤ (C / ((D : ℝ) + 1) ^ A) * (1 - η / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hf0.le
            nlinarith
        _ = (1 - η / 2) * (C / ((D : ℝ) + 1) ^ A) := by ring
    have hsm : η / 2 / ((D : ℝ) + 1) ^ A ≤ (η / 2) * (C / ((D : ℝ) + 1) ^ A) := by
      rw [div_eq_mul_one_div (η / 2)]
      exact mul_le_mul_of_nonneg_left hflow (by positivity)
    linarith


/-- **`BudgetDecay` at every exponent**: `budG D (u/2^D) ≤ C_A (D+1)^{-A}` for every odd `u`. -/
theorem budgetDecay_pow (A : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ D : ℕ, ∀ u : ℤ, Odd u →
    budG D ((u : ℝ) / 2 ^ D) ≤ C / ((D : ℝ) + 1) ^ A := by
  obtain ⟨D1, hstep⟩ := budG_step_pow A
  set C : ℝ := ((D1 : ℝ) + 1) ^ A with hC
  have hC1 : 1 ≤ C := one_le_pow₀ (by linarith [(Nat.cast_nonneg D1 : (0 : ℝ) ≤ D1)])
  refine ⟨C, hC1, fun D => ?_⟩
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro u hu
    by_cases hD : D1 ≤ D
    · exact hstep C hC1 D hD (fun D' hD' u' hu' => ih D' hD' u' hu') u hu
    · push_neg at hD
      refine (budG_le_one _ _).trans ?_
      have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (pow_pos hDpos _), one_mul, hC]
      have : (D : ℝ) + 1 ≤ (D1 : ℝ) + 1 := by exact_mod_cast (by omega : D + 1 ≤ D1 + 1)
      exact pow_le_pow_left₀ hDpos.le this A

/-- **The three-walk at every rate**: `thD c t 1 ≤ C_A (t+1)^{-A}`.  The walk needs budget
`D ≥ 2t`, so one more `(D+1)^{-2}` pays for the sum over the budget. -/
theorem thD_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c t : ℕ, thD c t 1 ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C, hC1, hC⟩ := budgetDecay_pow (A + 2)
  have hS : Summable (fun D : ℕ => 1 / ((D : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  set S : ℝ := ∑' D : ℕ, 1 / ((D : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun D => by positivity
  refine ⟨C * S, mul_nonneg (by linarith) hS0, fun c t => ?_⟩
  have hodd : Odd ((3 : ℤ) ^ (c + 1)) := Odd.pow (by decide)
  have hphase : ∀ D : ℕ, (2 : ℝ) * 3 ^ (c + 1) / 2 ^ (1 + D) =
      (((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D := by
    intro D; push_cast; rw [pow_add]; field_simp; ring
  have htp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hterm : ∀ D : ℕ, budH t D (2 * 3 ^ (c + 1) / 2 ^ (1 + D)) ≤
      (C / ((t : ℝ) + 1) ^ A) * (1 / ((D : ℝ) + 1) ^ 2) := by
    intro D
    by_cases hD : D < 2 * t
    · rw [budH_eq_zero_of_lt hD]; positivity
    · push_neg at hD
      rw [hphase]
      have h1 : budH t D ((((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D) ≤
          budG D ((((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D) :=
        (single_le_sum (f := fun s => budH s D ((((3 : ℤ) ^ (c + 1) : ℤ) : ℝ) / 2 ^ D))
          (fun s _ => budH_nonneg _ _ _) (mem_range.2 (Nat.lt_succ_self t))).trans
          (sum_range_budH_le_budG (t + 1) D _)
      refine h1.trans ((hC D _ hodd).trans ?_)
      have ht : (t : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast (by omega : t + 1 ≤ D + 1)
      rw [pow_add, div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htp.le ht A) (by positivity)
  calc thD c t 1 ≤ ∑' D : ℕ, budH t D (2 * 3 ^ (c + 1) / 2 ^ (1 + D)) := thD_le_tsum_budH c t 1
    _ ≤ ∑' D : ℕ, (C / ((t : ℝ) + 1) ^ A) * (1 / ((D : ℝ) + 1) ^ 2) :=
        Summable.tsum_le_tsum hterm (summable_budH t _) (hS.mul_left _)
    _ = C * S / ((t : ℝ) + 1) ^ A := by rw [tsum_mul_left, ← hSdef]; ring

/-- Every rate for `ν̂(3^y/2)`. -/
theorem exists_norm_nuHat_three_pow_half_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ y : ℕ,
      ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ ≤ C / ((y : ℝ) + 1) ^ A := by
  obtain ⟨C, hC0, hC⟩ := thD_le_pow A
  refine ⟨2 * (2 ^ A * C), by positivity, fun {ν} hν y => ?_⟩
  refine (norm_nuHat_three_pow_half_le hν y).trans ?_
  have hyp : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hhalf : C / (((y / 2 : ℕ) : ℝ) + 1) ^ A ≤ 2 ^ A * C / ((y : ℝ) + 1) ^ A := by
    refine div_pow_le_of_le_mul A (by positivity) hyp (by norm_num) hC0 ?_
    have : y + 1 ≤ 2 * (y / 2 + 1) := by omega
    exact_mod_cast this
  have h0 := (hC 0 (y / 2)).trans hhalf
  have h1 := (hC 1 (y / 2)).trans hhalf
  calc thD 0 (y / 2) 1 + thD 1 (y / 2) 1 ≤ 2 ^ A * C / ((y : ℝ) + 1) ^ A +
        2 ^ A * C / ((y : ℝ) + 1) ^ A := add_le_add h0 h1
    _ = 2 * (2 ^ A * C) / ((y : ℝ) + 1) ^ A := by ring

/-- **Every rate on the `3^y` axis**: for every `A` one constant `C_A` with
`‖ν̂(3^y)‖ ≤ C_A (y+1)^{-A}` for every two-map measure `ν` and every `y`.  The `3^y`-axis twin of
`exists_norm_nuHat_two_pow_le_pow`; lap 6 gave only summability. -/
@[blueprint (title := "Collatz mirror: on the 3^y axis the two-map transform decays faster than every power of y")]
theorem exists_norm_nuHat_three_pow_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ y : ℕ,
      ‖nuHat ν ((3 : ℝ) ^ y)‖ ≤ C / ((y : ℝ) + 1) ^ A := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_nuHat_three_pow_half_le_pow A
  refine ⟨1 + 2 ^ A * C, by positivity, fun {ν} hν y => ?_⟩
  rcases y with _ | y
  · simp only [pow_zero, CharP.cast_eq_zero, zero_add, one_pow, div_one]
    have := norm_nuHat_le_one hν (1 : ℝ)
    have : 0 ≤ 2 ^ A * C := by positivity
    linarith
  · rw [nuHat_three_pow_succ hν]
    have hyp : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hyp2 : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) + 1 := by positivity
    have ha := hC hν (y + 1)
    have hb := hC hν y
    have hmono : C / (((y + 1 : ℕ) : ℝ) + 1) ^ A ≤ C / ((y : ℝ) + 1) ^ A :=
      div_le_div_of_nonneg_left hC0 (pow_pos hyp _)
        (pow_le_pow_left₀ hyp.le (by push_cast; linarith) A)
    have hshift : C / ((y : ℝ) + 1) ^ A ≤ 2 ^ A * C / (((y + 1 : ℕ) : ℝ) + 1) ^ A :=
      div_pow_le_of_le_mul A hyp hyp2 (by norm_num) hC0 (by push_cast; linarith)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2 : ℂ) * nuHat ν ((3 : ℝ) ^ (y + 1) / 2) - (1 / 2 : ℂ) * nuHat ν ((3 : ℝ) ^ y / 2)‖
        ≤ 1 / 2 * ‖nuHat ν ((3 : ℝ) ^ (y + 1) / 2)‖ + 1 / 2 * ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, h2]
      _ ≤ C / ((y : ℝ) + 1) ^ A := by linarith
      _ ≤ 2 ^ A * C / (((y + 1 : ℕ) : ℝ) + 1) ^ A := hshift
      _ ≤ (1 + 2 ^ A * C) / (((y + 1 : ℕ) : ℝ) + 1) ^ A :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hyp2 _).le

end NormalNumbers.ConjecturePoolCollatzFourier
