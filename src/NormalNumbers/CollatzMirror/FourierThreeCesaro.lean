/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeAxis

/-!
# The `3^N` cosine walk is null on Cesàro average

Lane G, lap 5.  `ThreeWalkNull` (pointwise decay of `thD`) is open; its Cesàro form is proved
here, by an exact equidistribution that the pointwise question lacks.

The phase at the `j`-th level from the top of `thD c (t + m) 1` is `9^t κ_j / 2^{q_j}` with
`κ_j = 3^{2(m-j)+c+1}` odd and moduli `q_1 < q_2 < ⋯` growing by the gaps `n_j + 2`.  Averaged
over `t` in a period of `9` modulo `2^Q` (`2^{Q-3}`), `9^t` runs exactly once through the residues
`1 + 8v` (`sum_pow_nine_mod_eq`).  Conditionally on the bits below `q_{j-1}`, the bits in
`[q_{j-1}, q_j)` are then uniform, so the level-`j` phase is uniform on a shifted grid of
`2^{n_j+2}` points; pairing grid points half a period apart (`|cos x| + |sin x| ≤ √2`) gives
average weight `≤ (n+1) - 1/2` (`sum_abs_cos_grid_le`).  Per level the Pascal-averaged factor is
`7/8` (`capLam_le`).

* `capG`: the walk with phases above `2^Q` replaced by the trivial count; `thD ≤ capG`
  (`thD_le_capG`), and `capG` is `2^Q`-periodic in the multiplier.
* `avg_capG_le`: the average over the residues `1 + 8v` is `≤ (7/8)^m + m(9 + 4m)/(Q+1)`.
* `tendsto_cesaro_thD`: `(1/T) Σ_{t<T} thD c t 1 → 0`.
* `tendsto_cesaro_nuHat_three_pow_half`: `(1/T) Σ_{y<T} ‖ν̂(3^y/2)‖ → 0` for every two-map measure.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-! ## Powers of `9` modulo `2^Q` -/

/-- `9^{2^k} = 1 + 2^{k+3} u` with `u` odd. -/
theorem nine_pow_two_pow (k : ℕ) : ∃ u, Odd u ∧ 9 ^ (2 ^ k) = 1 + 2 ^ (k + 3) * u := by
  induction k with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 ^ (k + 2) * u ^ 2, ?_, ?_⟩
    · exact hu.add_even (Even.mul_right (Nat.even_pow.mpr ⟨even_two, by omega⟩) _)
    · rw [pow_succ, pow_mul, h]
      ring

theorem pow_nine_period (Q d : ℕ) (hQ : 3 ≤ Q) : 9 ^ (d + 2 ^ (Q - 3)) % 2 ^ Q = 9 ^ d % 2 ^ Q := by
  obtain ⟨u, -, h⟩ := nine_pow_two_pow (Q - 3)
  rw [show Q - 3 + 3 = Q by omega] at h
  rw [pow_add, h, mul_add, mul_one, show 9 ^ d * (2 ^ Q * u) = 2 ^ Q * (9 ^ d * u) by ring,
    Nat.add_mul_mod_self_left]

/-- Powers of `9` in a period are distinct modulo `2^Q`. -/
theorem pow_nine_inj (Q : ℕ) (hQ : 3 ≤ Q) {d1 d2 : ℕ} (h1 : d1 < 2 ^ (Q - 3)) (h2 : d2 < 2 ^ (Q - 3))
    (h : 9 ^ d1 % 2 ^ Q = 9 ^ d2 % 2 ^ Q) : d1 = d2 := by
  have hz : ((9 : ZMod (2 ^ Q)) ^ d1) = (9 : ZMod (2 ^ Q)) ^ d2 := by
    have := (ZMod.natCast_eq_natCast_iff' (9 ^ d1) (9 ^ d2) (2 ^ Q)).mpr h
    push_cast at this
    exact this
  have hcop : Nat.Coprime 9 (2 ^ Q) := Nat.Coprime.pow_right _ (by norm_num)
  have hu : IsUnit (9 : ZMod (2 ^ Q)) := by
    have := (ZMod.unitOfCoprime 9 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  -- `9^e = 1` with `0 < e < 2^{Q-3}` is impossible
  have key : ∀ e : ℕ, 0 < e → e < 2 ^ (Q - 3) → (9 : ZMod (2 ^ Q)) ^ e ≠ 1 := by
    intro e he0 he1 he
    have hP : (9 : ZMod (2 ^ Q)) ^ (2 ^ (Q - 3)) = 1 := by
      obtain ⟨u, -, hh⟩ := nine_pow_two_pow (Q - 3)
      rw [show Q - 3 + 3 = Q by omega] at hh
      have hm : 9 ^ 2 ^ (Q - 3) % 2 ^ Q = 1 % 2 ^ Q := by rw [hh, Nat.add_mul_mod_self_left]
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
      push_cast at this
      exact this
    have hg := pow_gcd_eq_one.mpr ⟨he, hP⟩
    obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right e (2 ^ (Q - 3)))
    have hgle : e.gcd (2 ^ (Q - 3)) ≤ e := Nat.gcd_le_left _ he0
    have hjlt : j < Q - 3 := by
      by_contra hcon
      have : 2 ^ (Q - 3) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hQ4 : 4 ≤ Q := by
      have : 0 < Q - 3 := lt_of_le_of_lt (Nat.zero_le j) hjlt
      omega
    have hpow : (9 : ZMod (2 ^ Q)) ^ (2 ^ (Q - 4)) = 1 := by
      rw [hgj] at hg
      rw [show Q - 4 = j + (Q - 4 - j) by omega, pow_add, pow_mul, hg, one_pow]
    obtain ⟨u, hu, hh⟩ := nine_pow_two_pow (Q - 4)
    rw [show Q - 4 + 3 = Q - 1 by omega] at hh
    have := congrArg (Nat.cast (R := ZMod (2 ^ Q))) hh
    push_cast at this
    rw [this, add_eq_left] at hpow
    have hdvd := (ZMod.natCast_eq_zero_iff (2 ^ (Q - 1) * u) (2 ^ Q)).mp (by exact_mod_cast hpow)
    rw [show Q = (Q - 1) + 1 by omega, pow_succ] at hdvd
    have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (Q - 1))).mp hdvd
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)
  rcases lt_trichotomy d1 d2 with hlt | heq | hgt
  · exfalso
    apply key (d2 - d1) (by omega) (by omega)
    have : (9 : ZMod (2 ^ Q)) ^ d1 * 9 ^ (d2 - d1) = 9 ^ d1 * 1 := by
      rw [← pow_add, show d1 + (d2 - d1) = d2 by omega, mul_one, hz]
    exact (hu.pow d1).mul_left_cancel this
  · exact heq
  · exfalso
    apply key (d1 - d2) (by omega) (by omega)
    have : (9 : ZMod (2 ^ Q)) ^ d2 * 9 ^ (d1 - d2) = 9 ^ d2 * 1 := by
      rw [← pow_add, show d2 + (d1 - d2) = d1 by omega, mul_one, hz]
    exact (hu.pow d2).mul_left_cancel this

/-- **`9` has order `2^{Q-3}` modulo `2^Q` and its powers are the residues `1 + 8v`.**  Sums over
a period of `9^d mod 2^Q` are sums over `1 + 8v`. -/
theorem sum_pow_nine_mod_eq (Q : ℕ) (hQ : 3 ≤ Q) (F : ℕ → ℝ) :
    ∑ d ∈ range (2 ^ (Q - 3)), F (9 ^ d % 2 ^ Q) = ∑ v ∈ range (2 ^ (Q - 3)), F (1 + 8 * v) := by
  have hQ8 : 2 ^ Q = 8 * 2 ^ (Q - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hmod8 : ∀ d, 9 ^ d % 2 ^ Q % 8 = 1 := by
    intro d
    rw [Nat.mod_mod_of_dvd _ (by rw [hQ8]; exact dvd_mul_right 8 _)]
    rw [Nat.pow_mod]; norm_num
  have hlt : ∀ d, 9 ^ d % 2 ^ Q < 2 ^ Q := fun d => Nat.mod_lt _ (by positivity)
  set i : ℕ → ℕ := fun d => (9 ^ d % 2 ^ Q - 1) / 8 with hi
  have hrec : ∀ d, 1 + 8 * i d = 9 ^ d % 2 ^ Q := by
    intro d
    have h1 := hmod8 d
    simp only [hi]
    omega
  have hmaps : ∀ d ∈ range (2 ^ (Q - 3)), i d ∈ range (2 ^ (Q - 3)) := by
    intro d _
    rw [mem_range]
    have := hlt d
    have := hrec d
    omega
  have hinj : Set.InjOn i (range (2 ^ (Q - 3)) : Set ℕ) := by
    intro d1 h1 d2 h2 heq
    simp only [coe_range, Set.mem_Iio] at h1 h2
    apply pow_nine_inj Q hQ h1 h2
    rw [← hrec d1, ← hrec d2, heq]
  refine Finset.sum_nbij i hmaps hinj ?_ (fun d _ => by rw [hrec d])
  exact Finset.surjOn_of_injOn_of_card_le i (fun d hd => hmaps d hd) hinj (by simp)

/-! ## The capped walk -/

/-- The level weight with a modulus cap `Q`. -/
noncomputable def capW (Q : ℕ) (z : ℝ) (M n : ℕ) : ℝ :=
  if M + n + 1 ≤ Q ∧ 1 ≤ n then 2 * |Real.cos (Real.pi * z)| + ((n - 1 : ℕ) : ℝ) else (n : ℝ) + 1

/-- **The capped `3^N` walk** with multiplier `U` (`U = 9^t` recovers `thD`). -/
noncomputable def capG (Q c : ℕ) (U : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, M => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) *
      capW Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n * capG Q c U m (M + n + 2)

theorem capW_nonneg (Q : ℕ) (z : ℝ) (M n : ℕ) : 0 ≤ capW Q z M n := by
  unfold capW; split_ifs <;> positivity

theorem capW_le (Q : ℕ) (z : ℝ) (M n : ℕ) : capW Q z M n ≤ (n : ℝ) + 1 := by
  unfold capW
  split_ifs with h
  · have := Real.abs_cos_le_one (Real.pi * z)
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub h.2]; simp
    rw [h1]; linarith
  · exact le_rfl

theorem capW_eq_of_not (Q : ℕ) (z : ℝ) (M n : ℕ) (h : Q < M + n + 1) :
    capW Q z M n = (n : ℝ) + 1 := by
  unfold capW; rw [if_neg (by omega)]

theorem capW_add_nat (Q : ℕ) (z : ℝ) (M n j : ℕ) : capW Q (z + j) M n = capW Q z M n := by
  unfold capW
  have : |Real.cos (Real.pi * (z + j))| = |Real.cos (Real.pi * z)| := by
    rw [mul_add, mul_comm Real.pi (j : ℝ), Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
  rw [this]

/-- `0 ≤ capG ≤ 1`, and the defining series is summable. -/
theorem capG_bounds (Q c : ℕ) (U : ℝ) : ∀ m M : ℕ, 0 ≤ capG Q c U m M ∧ capG Q c U m M ≤ 1 ∧
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) *
      capW Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n * capG Q c U m (M + n + 2)) := by
  intro m
  induction m with
  | zero =>
    intro M
    refine ⟨by simp [capG], by simp [capG], ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_half_pow_succ
    · simp only [capG, mul_one]; exact mul_nonneg (by positivity) (capW_nonneg _ _ _ _)
    · simp only [capG, mul_one]
      exact mul_le_mul_of_nonneg_left (capW_le _ _ _ _) (by positivity)
  | succ m ih =>
    have hval : ∀ M, 0 ≤ capG Q c U (m + 1) M ∧ capG Q c U (m + 1) M ≤ 1 := by
      intro M
      have hnn : ∀ n, 0 ≤ (1 / 2 : ℝ) ^ (n + 2) *
          capW Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n * capG Q c U m (M + n + 2) :=
        fun n => mul_nonneg (mul_nonneg (by positivity) (capW_nonneg _ _ _ _)) (ih _).1
      have hle : ∀ n, (1 / 2 : ℝ) ^ (n + 2) *
          capW Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n * capG Q c U m (M + n + 2) ≤
          (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
        intro n
        have h1 := capW_le Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n
        have h2 := (ih (M + n + 2)).2.1
        have h3 := (ih (M + n + 2)).1
        have h4 := capW_nonneg Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n
        calc _ ≤ (1 / 2 : ℝ) ^ (n + 2) *
              capW Q (U * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr
      simp only [capG]
      refine ⟨tsum_nonneg hnn, ?_⟩
      calc _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) :=
            (ih M).2.2.tsum_le_tsum hle summable_half_pow_succ
        _ = 1 := tsum_half_pow_succ
    intro M
    refine ⟨(hval M).1, (hval M).2, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (capW_nonneg _ _ _ _)) (hval _).1)
      (fun n => ?_) summable_half_pow_succ
    have h1 := capW_le Q (U * 3 ^ (2 * (m + 1) + c + 1) / 2 ^ (M + n + 1)) M n
    have h2 := (hval (M + n + 2)).2
    have h3 := (hval (M + n + 2)).1
    have h4 := capW_nonneg Q (U * 3 ^ (2 * (m + 1) + c + 1) / 2 ^ (M + n + 1)) M n
    calc _ ≤ (1 / 2 : ℝ) ^ (n + 2) *
          capW Q (U * 3 ^ (2 * (m + 1) + c + 1) / 2 ^ (M + n + 1)) M n * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr

/-- Past the cap the walk is trivial. -/
theorem capG_eq_one (Q c : ℕ) (U : ℝ) : ∀ m M : ℕ, Q < M → capG Q c U m M = 1 := by
  intro m
  induction m with
  | zero => intro M _; simp [capG]
  | succ m ih =>
    intro M hM
    simp only [capG]
    refine (tsum_congr (fun n => ?_)).trans tsum_half_pow_succ
    rw [capW_eq_of_not Q _ M n (by omega), ih (M + n + 2) (by omega), mul_one]

/-- `Σ_{k < A B} f k = Σ_{k₁ < A} Σ_{k₂ < B} f (k₁ + A k₂)`. -/
theorem sum_range_mul_split (f : ℕ → ℝ) (A : ℕ) : ∀ B : ℕ,
    ∑ k ∈ range (A * B), f k = ∑ k1 ∈ range A, ∑ k2 ∈ range B, f (k1 + A * k2) := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show A * (B + 1) = A * B + A by ring, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_comm]

/-- `thD` is dominated by the capped walk. -/
theorem thD_le_capG (Q c t : ℕ) : ∀ m M : ℕ, thD c (t + m) M ≤ capG Q c ((9 : ℝ) ^ t) m M := by
  intro m
  induction m with
  | zero => intro M; simp only [capG, add_zero]; exact (thD_bounds c t M).2.1
  | succ m ih =>
    intro M
    rw [show t + (m + 1) = (t + m) + 1 by ring, thD_succ]
    simp only [capG]
    refine (thD_bounds c (t + m) M).2.2.tsum_le_tsum (fun n => ?_) (capG_bounds Q c _ m M).2.2
    have hz : (3 : ℝ) ^ (2 * (t + m) + c + 1) / 2 ^ (M + n + 1) =
        (9 : ℝ) ^ t * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 2; ring
    have hW : thW (2 * (t + m) + c) M n ≤
        capW Q ((9 : ℝ) ^ t * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n := by
      unfold capW
      split_ifs with h
      · unfold thW
        rw [if_neg (by omega), hz]
      · exact thW_le _ _ _
    have h1 := ih (M + n + 2)
    have h2 := (thD_bounds c (t + m) (M + n + 2)).1
    have h3 := thW_nonneg (2 * (t + m) + c) M n
    have h4 := capW_nonneg Q ((9 : ℝ) ^ t * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
    calc (1 / 2 : ℝ) ^ (n + 2) * thW (2 * (t + m) + c) M n * thD c (t + m) (M + n + 2)
        ≤ (1 / 2 : ℝ) ^ (n + 2) * capW Q ((9 : ℝ) ^ t * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n *
            thD c (t + m) (M + n + 2) := by gcongr
      _ ≤ _ := by gcongr

/-- The capped walk only sees the multiplier modulo `2^Q`. -/
theorem capG_pow_nine_mod (Q c t m M : ℕ) :
    capG Q c ((9 : ℝ) ^ t) m M = capG Q c ((9 ^ t % 2 ^ Q : ℕ) : ℝ) m M := by
  induction m generalizing M with
  | zero => simp [capG]
  | succ m ih =>
    simp only [capG]
    refine tsum_congr (fun n => ?_)
    rw [ih (M + n + 2)]
    -- v4.36 port: `congr 2` unfolds the real arithmetic; name the congruence instead
    refine congrArg₂ (· * ·) (congrArg ((1 / 2 : ℝ) ^ (n + 2) * ·) ?_) rfl
    by_cases hq : M + n + 1 ≤ Q
    · obtain ⟨r, hr⟩ : ∃ r, Q = M + n + 1 + r := ⟨Q - (M + n + 1), by omega⟩
      have h0 : 9 ^ t % 2 ^ Q + 9 ^ t / 2 ^ Q * 2 ^ Q = 9 ^ t := Nat.mod_add_div' _ _
      have key : (9 : ℝ) ^ t = ((9 ^ t % 2 ^ Q : ℕ) : ℝ) + ((9 ^ t / 2 ^ Q : ℕ) : ℝ) * 2 ^ Q := by
        have := congrArg (Nat.cast (R := ℝ)) h0
        push_cast at this
        linarith
      have hphase : (9 : ℝ) ^ t * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1) =
          ((9 ^ t % 2 ^ Q : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1) +
            ((9 ^ t / 2 ^ Q * 2 ^ r * 3 ^ (2 * m + c + 1) : ℕ) : ℝ) := by
        rw [key, hr]
        push_cast
        field_simp
        ring
      rw [hphase]
      exact capW_add_nat Q _ M n _
    · rw [capW_eq_of_not Q _ M n (by omega), capW_eq_of_not Q _ M n (by omega)]

/-- The averaged level weight: the gain `1/2` wherever the cap allows a phase. -/
noncomputable def capRho (Q M n : ℕ) : ℝ :=
  if M + n + 1 ≤ Q ∧ 1 ≤ n then (n : ℝ) + 1 / 2 else (n : ℝ) + 1

theorem capRho_nonneg (Q M n : ℕ) : 0 ≤ capRho Q M n := by
  unfold capRho; split_ifs <;> positivity

theorem capRho_le (Q M n : ℕ) : capRho Q M n ≤ (n : ℝ) + 1 := by
  unfold capRho; split_ifs <;> linarith

/-- The comparison walk. -/
noncomputable def capLam (Q : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, M => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2)

theorem capLam_bounds (Q : ℕ) : ∀ m M : ℕ, 0 ≤ capLam Q m M ∧ capLam Q m M ≤ 1 ∧
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2)) := by
  intro m
  induction m with
  | zero =>
    intro M
    refine ⟨by simp [capLam], by simp [capLam], ?_⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_half_pow_succ
    · simp only [capLam, mul_one]; exact mul_nonneg (by positivity) (capRho_nonneg _ _ _)
    · simp only [capLam, mul_one]
      exact mul_le_mul_of_nonneg_left (capRho_le _ _ _) (by positivity)
  | succ m ih =>
    have hval : ∀ M, 0 ≤ capLam Q (m + 1) M ∧ capLam Q (m + 1) M ≤ 1 := by
      intro M
      have hnn : ∀ n, 0 ≤ (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2) :=
        fun n => mul_nonneg (mul_nonneg (by positivity) (capRho_nonneg _ _ _)) (ih _).1
      have hle : ∀ n, (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2) ≤
          (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
        intro n
        have h1 := capRho_le Q M n
        have h2 := (ih (M + n + 2)).2.1
        have h3 := (ih (M + n + 2)).1
        have h4 := capRho_nonneg Q M n
        calc _ ≤ (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr
      simp only [capLam]
      refine ⟨tsum_nonneg hnn, ?_⟩
      calc _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) :=
            (ih M).2.2.tsum_le_tsum hle summable_half_pow_succ
        _ = 1 := tsum_half_pow_succ
    intro M
    refine ⟨(hval M).1, (hval M).2, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (by positivity) (capRho_nonneg _ _ _)) (hval _).1)
      (fun n => ?_) summable_half_pow_succ
    have h1 := capRho_le Q M n
    have h2 := (hval (M + n + 2)).2
    have h3 := (hval (M + n + 2)).1
    have h4 := capRho_nonneg Q M n
    calc _ ≤ (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr

theorem capLam_eq_one (Q : ℕ) : ∀ m M : ℕ, Q < M → capLam Q m M = 1 := by
  intro m
  induction m with
  | zero => intro M _; simp [capLam]
  | succ m ih =>
    intro M hM
    simp only [capLam]
    refine (tsum_congr (fun n => ?_)).trans tsum_half_pow_succ
    have : capRho Q M n = (n : ℝ) + 1 := by unfold capRho; rw [if_neg (by omega)]
    rw [this, ih (M + n + 2) (by omega), mul_one]

theorem hasSum_of_eq {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ n, f n = g n)
    (ha : a = b) : HasSum g b := by
  have : f = g := funext hf
  subst this; subst ha; exact h

/-- `Σ_n 2^{-(n+2)} (n + 1) n = 2` (the mean gap is `4`). -/
theorem hasSum_half_moment :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * n) 2 := by
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := 1 / 2) (by norm_num)
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 (r := 1 / 2) (by norm_num)
  refine hasSum_of_eq ((h2.mul_left (1 / 2)).sub (h1.mul_left (1 / 2))) (fun n => ?_) (by norm_num)
  rw [Nat.cast_choose_two, Nat.choose_one_right]
  push_cast
  ring

/-- **The per-level gain `7/8`**, up to the levels the cap kills (Markov). -/
theorem capLam_le (Q : ℕ) : ∀ m M : ℕ,
    capLam Q m M ≤ (7 / 8 : ℝ) ^ m + (m : ℝ) * ((M : ℝ) + 4 * m) / ((Q : ℝ) + 1) := by
  intro m
  induction m with
  | zero => intro M; simp [capLam]
  | succ m ih =>
    intro M
    have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    set a : ℝ := (7 / 8 : ℝ) ^ m with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set g : ℕ → ℝ := fun n => a * ((1 / 2 : ℝ) ^ (n + 2) * (((n : ℝ) + 1) -
        (if 1 ≤ n then 1 / 2 else 0))) +
      (1 / ((Q : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * n +
        ((M : ℝ) + 1) * ((1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1))) +
      ((m : ℝ) / ((Q : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * n +
        ((M : ℝ) + 2 + 4 * m) * ((1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1))) with hg
    have hρ : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * (((n : ℝ) + 1) -
        (if 1 ≤ n then 1 / 2 else 0))) (7 / 8) := by
      have h1 := summable_half_pow_succ.hasSum
      rw [tsum_half_pow_succ] at h1
      have h2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) (1 / 2) := by
        refine hasSum_of_eq ((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (1 / 4)) (fun n => by rw [pow_add]; ring) (by norm_num)
      have h3 : HasSum (fun n : ℕ => if n = 0 then (1 / 4 : ℝ) else 0) (1 / 4) := hasSum_ite_eq 0 _
      refine hasSum_of_eq (h1.sub ((h2.sub h3).mul_left (1 / 2))) (fun n => ?_) (by norm_num)
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; norm_num
      · rw [if_pos (show 1 ≤ n by omega), if_neg (show n ≠ 0 by omega)]; ring
    have hG : HasSum g ((7 / 8) * a + (1 / ((Q : ℝ) + 1)) * (2 + ((M : ℝ) + 1)) +
        ((m : ℝ) / ((Q : ℝ) + 1)) * (2 + ((M : ℝ) + 2 + 4 * m))) := by
      have h1 := summable_half_pow_succ.hasSum
      rw [tsum_half_pow_succ] at h1
      have hm := hasSum_half_moment
      refine hasSum_of_eq (((hρ.mul_left a).add (((hm.add (h1.mul_left ((M : ℝ) + 1)))).mul_left
        (1 / ((Q : ℝ) + 1)))).add ((hm.add (h1.mul_left ((M : ℝ) + 2 + 4 * m))).mul_left
        ((m : ℝ) / ((Q : ℝ) + 1)))) (fun n => by simp only [hg]) (by ring)
    simp only [capLam]
    refine ((capLam_bounds Q m M).2.2.tsum_le_tsum (fun n => ?_) hG.summable).trans ?_
    · -- termwise
      have hL := ih (M + n + 2)
      have hL0 := (capLam_bounds Q m (M + n + 2)).1
      have hr0 := capRho_nonneg Q M n
      have hr1 := capRho_le Q M n
      have hrho : capRho Q M n ≤ ((n : ℝ) + 1 - (if 1 ≤ n then 1 / 2 else 0)) +
          ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by
        unfold capRho
        split_ifs with h1 h2 h2
        · have : 0 ≤ ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by positivity
          linarith
        · omega
        · have hge : 1 ≤ ((M : ℝ) + n + 1) / ((Q : ℝ) + 1) := by
            rw [le_div_iff₀ hQ]
            have : Q < M + n + 1 := by omega
            have : (Q : ℝ) + 1 ≤ (M : ℝ) + n + 1 := by exact_mod_cast this
            linarith
          have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by
            nlinarith
          linarith
        · have : 0 ≤ ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by positivity
          linarith
      have hsplit : capRho Q M n * capLam Q m (M + n + 2) ≤
          ((n : ℝ) + 1 - (if 1 ≤ n then 1 / 2 else 0)) * a +
          ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) +
          ((n : ℝ) + 1) * ((m : ℝ) * (((M + n + 2 : ℕ) : ℝ) + 4 * m) / ((Q : ℝ) + 1)) := by
        have e1 : capRho Q M n * capLam Q m (M + n + 2) ≤ capRho Q M n *
            (a + (m : ℝ) * (((M + n + 2 : ℕ) : ℝ) + 4 * m) / ((Q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hL hr0
        have e2 : 0 ≤ (m : ℝ) * (((M + n + 2 : ℕ) : ℝ) + 4 * m) / ((Q : ℝ) + 1) := by positivity
        have e3 : capRho Q M n * a ≤ ((n : ℝ) + 1 - (if 1 ≤ n then 1 / 2 else 0)) * a +
            ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by
          have hb : 0 ≤ ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) := by positivity
          have := mul_le_mul_of_nonneg_right hrho ha0
          nlinarith
        have e4 := mul_le_mul_of_nonneg_right hr1 e2
        nlinarith
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
      calc (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2)
          = (1 / 2 : ℝ) ^ (n + 2) * (capRho Q M n * capLam Q m (M + n + 2)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * (((n : ℝ) + 1 - (if 1 ≤ n then 1 / 2 else 0)) * a +
          ((n : ℝ) + 1) * (((M : ℝ) + n + 1) / ((Q : ℝ) + 1)) +
          ((n : ℝ) + 1) * ((m : ℝ) * (((M + n + 2 : ℕ) : ℝ) + 4 * m) / ((Q : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsplit hp
        _ = g n := by
            simp only [hg]
            push_cast
            ring
    · -- the total
      rw [hG.tsum_eq]
      push_cast
      rw [pow_succ]
      have hnum : (1 : ℝ) * (2 + ((M : ℝ) + 1)) + (m : ℝ) * (2 + ((M : ℝ) + 2 + 4 * m)) ≤
          ((m : ℝ) + 1) * ((M : ℝ) + 4 * ((m : ℝ) + 1)) := by nlinarith
      have : (1 / ((Q : ℝ) + 1)) * (2 + ((M : ℝ) + 1)) +
          ((m : ℝ) / ((Q : ℝ) + 1)) * (2 + ((M : ℝ) + 2 + 4 * m)) ≤
          ((m : ℝ) + 1) * ((M : ℝ) + 4 * ((m : ℝ) + 1)) / ((Q : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right hnum hQ.le
      linarith

/-- **The grid average** (Tao's Lemma 7.2, averaged): over `2^b` grid points of step `κ/2^b`,
`κ` odd, the cosines sum to at most `2^{b-1}√2`. -/
theorem sum_abs_cos_grid_le (θ : ℝ) (κ b : ℕ) (hκ : Odd κ) (hb : 1 ≤ b) :
    ∑ k ∈ range (2 ^ b), |Real.cos (Real.pi * (θ + k * κ / 2 ^ b))| ≤ 2 ^ (b - 1) * Real.sqrt 2 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨j, rfl⟩ := hκ
  rw [show b' + 1 - 1 = b' by omega, show 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' by ring,
    Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpt : ∀ k : ℕ, |Real.cos (Real.pi * (θ + k * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1)))| +
      |Real.cos (Real.pi * (θ + ((2 ^ b' + k : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1)))|
        ≤ Real.sqrt 2 := by
    intro k
    set x : ℝ := Real.pi * (θ + k * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1)) with hx
    have hshift : Real.pi * (θ + ((2 ^ b' + k : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1))
        = x + Real.pi / 2 + (j : ℝ) * Real.pi := by
      rw [hx]; push_cast; field_simp; ring
    rw [hshift, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_neg]
    have hsq : (|Real.cos x| + |Real.sin x|) ^ 2 ≤ 2 := by
      have h1 := Real.sin_sq_add_cos_sq x
      have h2 := sq_abs (Real.cos x)
      have h3 := sq_abs (Real.sin x)
      nlinarith [sq_nonneg (|Real.cos x| - |Real.sin x|)]
    have hnn : 0 ≤ |Real.cos x| + |Real.sin x| := by positivity
    calc |Real.cos x| + |Real.sin x| = Real.sqrt ((|Real.cos x| + |Real.sin x|) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
  calc ∑ k ∈ range (2 ^ b'), (|Real.cos (Real.pi * (θ + k * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1)))| +
        |Real.cos (Real.pi * (θ + ((2 ^ b' + k : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (b' + 1)))|)
      ≤ ∑ k ∈ range (2 ^ b'), Real.sqrt 2 := Finset.sum_le_sum (fun k _ => hpt k)
    _ = 2 ^ b' * Real.sqrt 2 := by simp

/-- **The conditional average.**  With the bits of the multiplier below `M - 1` frozen at `w`,
the average over the bits in `[M - 1, Q)` is at most `capLam`. -/
theorem avg_capG_le_capLam (Q c : ℕ) : ∀ m M w : ℕ, 4 ≤ M → M ≤ Q + 1 →
    (∑ k ∈ range (2 ^ (Q + 1 - M)), capG Q c ((w + 2 ^ (M - 1) * k : ℕ) : ℝ) m M) /
      2 ^ (Q + 1 - M) ≤ capLam Q m M := by
  intro m
  induction m with
  | zero =>
    intro M w _ _
    simp [capG, capLam]
  | succ m ih =>
    intro M w hM4 hMQ
    set L := Q + 1 - M with hL
    set κ : ℕ := 3 ^ (2 * m + c + 1) with hκ
    have hκodd : Odd κ := Odd.pow (by decide)
    set T : ℕ → ℕ → ℝ := fun k n => (1 / 2 : ℝ) ^ (n + 2) *
      capW Q (((w + 2 ^ (M - 1) * k : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n *
      capG Q c ((w + 2 ^ (M - 1) * k : ℕ) : ℝ) m (M + n + 2) with hT
    have hsum : ∑ k ∈ range (2 ^ L), capG Q c ((w + 2 ^ (M - 1) * k : ℕ) : ℝ) (m + 1) M
        = ∑' n : ℕ, ∑ k ∈ range (2 ^ L), T k n := by
      simp only [capG, hT]
      rw [Summable.tsum_finsetSum (fun k _ => (capG_bounds Q c _ m M).2.2)]
    have hsumm : Summable (fun n : ℕ => (∑ k ∈ range (2 ^ L), T k n) / 2 ^ L) :=
      (summable_sum (fun k _ => (capG_bounds Q c _ m M).2.2)).div_const _
    rw [hsum, ← tsum_div_const]
    simp only [capLam]
    refine hsumm.tsum_le_tsum (fun n => ?_) (capLam_bounds Q m M).2.2
    by_cases hn : M + n + 1 ≤ Q
    · -- split the bits: `n + 2` fresh ones at this level, the rest below
      set L' := Q + 1 - (M + n + 2) with hL'
      have hLsplit : 2 ^ L = 2 ^ (n + 2) * 2 ^ L' := by rw [← pow_add]; congr 1; omega
      have hLsplitR : (2 : ℝ) ^ L = 2 ^ (n + 2) * 2 ^ L' := by rw [← pow_add]; congr 1; omega
      have hIH : ∀ k1 : ℕ, ∑ k2 ∈ range (2 ^ L'),
          capG Q c ((w + 2 ^ (M - 1) * k1 + 2 ^ (M + n + 2 - 1) * k2 : ℕ) : ℝ) m (M + n + 2)
            ≤ 2 ^ L' * capLam Q m (M + n + 2) := by
        intro k1
        have := ih (M + n + 2) (w + 2 ^ (M - 1) * k1) (by omega) (by omega)
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      have hphase : ∀ k1 k2 : ℕ,
          (((w + 2 ^ (M - 1) * (k1 + 2 ^ (n + 2) * k2) : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) /
            2 ^ (M + n + 1)) =
          ((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1) +
            ((k2 * κ : ℕ) : ℝ) := by
        intro k1 k2
        obtain ⟨M0, rfl⟩ : ∃ M0, M = M0 + 1 := ⟨M - 1, by omega⟩
        simp only [hκ, Nat.add_sub_cancel]
        push_cast
        field_simp
        ring
      have hU : ∀ k1 k2 : ℕ, w + 2 ^ (M - 1) * (k1 + 2 ^ (n + 2) * k2) =
          w + 2 ^ (M - 1) * k1 + 2 ^ (M + n + 2 - 1) * k2 := by
        intro k1 k2
        obtain ⟨M0, rfl⟩ : ∃ M0, M = M0 + 1 := ⟨M - 1, by omega⟩
        rw [show M0 + 1 + n + 2 - 1 = M0 + (n + 2) by omega, Nat.add_sub_cancel, pow_add]
        ring
      have hrow : ∀ k1 : ℕ, ∑ k2 ∈ range (2 ^ L'), T (k1 + 2 ^ (n + 2) * k2) n
          ≤ (1 / 2 : ℝ) ^ (n + 2) *
            capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n *
              (2 ^ L' * capLam Q m (M + n + 2)) := by
        intro k1
        simp only [hT]
        simp_rw [hphase k1, capW_add_nat, hU k1]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hIH k1)
          (mul_nonneg (by positivity) (capW_nonneg _ _ _ _))
      -- the grid average of the level weight
      have hgrid : ∑ k1 ∈ range (2 ^ (n + 2)),
          capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n
            ≤ 2 ^ (n + 2) * capRho Q M n := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          have : ∀ k1 : ℕ, capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) /
              2 ^ (M + 0 + 1)) M 0 = 1 := by
            intro k1; unfold capW; rw [if_neg (by omega)]; norm_num
          simp only [this, capRho, if_neg (show ¬ (M + 0 + 1 ≤ Q ∧ 1 ≤ 0) by omega)]
          norm_num
        · have hθ : ∀ k1 : ℕ,
              ((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1) =
              (w : ℝ) * κ / 2 ^ (M + n + 1) + k1 * κ / 2 ^ (n + 2) := by
            intro k1
            obtain ⟨M0, rfl⟩ : ∃ M0, M = M0 + 1 := ⟨M - 1, by omega⟩
            simp only [hκ, Nat.add_sub_cancel]
            push_cast
            field_simp
            ring
          have hW : ∀ k1 : ℕ, capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) /
              2 ^ (M + n + 1)) M n = 2 * |Real.cos (Real.pi * ((w : ℝ) * κ / 2 ^ (M + n + 1) +
                k1 * κ / 2 ^ (n + 2)))| + ((n - 1 : ℕ) : ℝ) := by
            intro k1; unfold capW; rw [if_pos ⟨hn, hpos⟩, hθ]
          simp only [hW]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hg := sum_abs_cos_grid_le ((w : ℝ) * κ / 2 ^ (M + n + 1)) κ (n + 2) hκodd (by omega)
          have hrho : capRho Q M n = (n : ℝ) + 1 / 2 := by
            unfold capRho; rw [if_pos ⟨hn, hpos⟩]
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
          rw [show n + 2 - 1 = n + 1 by omega] at hg
          rw [hrho, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1]
          have hp : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
          have hpos2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
          have h3 : (2 : ℝ) ^ (n + 1) * Real.sqrt 2 ≤ 2 ^ (n + 1) * (3 / 2) :=
            mul_le_mul_of_nonneg_left hs2 hpos2.le
          have key : 2 * ∑ k ∈ range (2 ^ (n + 2)), |Real.cos (Real.pi * ((w : ℝ) * κ /
              2 ^ (M + n + 1) + k * κ / 2 ^ (n + 2)))| ≤ 2 ^ (n + 2) * (3 / 2) := by
            have := mul_le_mul_of_nonneg_left hg (zero_le_two (α := ℝ))
            calc _ ≤ 2 * (2 ^ (n + 1) * Real.sqrt 2) := this
              _ ≤ 2 * (2 ^ (n + 1) * (3 / 2)) := by linarith
              _ = 2 ^ (n + 2) * (3 / 2) := by ring
          push_cast
          linarith
      calc (∑ k ∈ range (2 ^ L), T k n) / 2 ^ L
          = (∑ k1 ∈ range (2 ^ (n + 2)), ∑ k2 ∈ range (2 ^ L'), T (k1 + 2 ^ (n + 2) * k2) n) /
              2 ^ L := by rw [hLsplit, sum_range_mul_split]
        _ ≤ (∑ k1 ∈ range (2 ^ (n + 2)), (1 / 2 : ℝ) ^ (n + 2) *
              capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n *
                (2 ^ L' * capLam Q m (M + n + 2))) / 2 ^ L := by
              gcongr with k1 _
              exact hrow k1
        _ = (1 / 2 : ℝ) ^ (n + 2) * (∑ k1 ∈ range (2 ^ (n + 2)),
              capW Q (((w + 2 ^ (M - 1) * k1 : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n)
                * capLam Q m (M + n + 2) / 2 ^ (n + 2) := by
              rw [hLsplitR, ← Finset.sum_mul, ← Finset.mul_sum,
                div_eq_div_iff (by positivity) (by positivity)]
              ring
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * (2 ^ (n + 2) * capRho Q M n) * capLam Q m (M + n + 2) /
              2 ^ (n + 2) := by
              gcongr
              exact (capLam_bounds Q m _).1
        _ = (1 / 2 : ℝ) ^ (n + 2) * capRho Q M n * capLam Q m (M + n + 2) := by
              field_simp
    · -- past the cap: trivial weights
      have hW : ∀ k : ℕ, T k n = (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) := by
        intro k
        simp only [hT]
        rw [capW_eq_of_not Q _ M n (by omega), capG_eq_one Q c _ m (M + n + 2) (by omega), mul_one]
      have hrho : capRho Q M n = (n : ℝ) + 1 := by unfold capRho; rw [if_neg (by omega)]
      simp only [hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrho, capLam_eq_one Q m (M + n + 2) (by omega), mul_one]
      have h2L : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
      refine le_of_eq ?_
      rw [h2L]
      field_simp

/-- The period average of the capped walk. -/
noncomputable def avgG (Q c m M : ℕ) : ℝ :=
  (∑ v ∈ range (2 ^ (Q - 3)), capG Q c ((1 + 8 * v : ℕ) : ℝ) m M) / 2 ^ (Q - 3)

theorem avgG_nonneg (Q c m M : ℕ) : 0 ≤ avgG Q c m M := by
  unfold avgG
  exact div_nonneg (Finset.sum_nonneg fun v _ => (capG_bounds Q c _ m M).1) (by positivity)

theorem avgG_le_one (Q c m M : ℕ) : avgG Q c m M ≤ 1 := by
  unfold avgG
  rw [div_le_one (by positivity)]
  calc ∑ v ∈ range (2 ^ (Q - 3)), capG Q c ((1 + 8 * v : ℕ) : ℝ) m M
      ≤ ∑ v ∈ range (2 ^ (Q - 3)), (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (capG_bounds Q c _ m M).2.1
    _ = 2 ^ (Q - 3) := by simp

/-- One level dropped from the period average (no gain taken). -/
theorem avgG_succ_le (Q c m M : ℕ) :
    avgG Q c (m + 1) M ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * avgG Q c m (M + n + 2) := by
  unfold avgG
  simp only [capG]
  rw [← Summable.tsum_finsetSum (fun v _ => (capG_bounds Q c _ m M).2.2), ← tsum_div_const]
  refine ((summable_sum (fun v _ => (capG_bounds Q c _ m M).2.2)).div_const _).tsum_le_tsum
    (fun n => ?_) ?_
  · rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (by positivity)
    have h1 := capW_le Q (((1 + 8 * v : ℕ) : ℝ) * 3 ^ (2 * m + c + 1) / 2 ^ (M + n + 1)) M n
    have h2 := (capG_bounds Q c ((1 + 8 * v : ℕ) : ℝ) m (M + n + 2)).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (avgG_nonneg _ _ _ _))
      (fun n => ?_) summable_half_pow_succ
    have := avgG_le_one Q c m (M + n + 2)
    unfold avgG at this
    calc (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) *
          ((∑ v ∈ range (2 ^ (Q - 3)), capG Q c ((1 + 8 * v : ℕ) : ℝ) m (M + n + 2)) / 2 ^ (Q - 3))
        ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _

/-- The period average from level `M ≥ 4` on is below `capLam`. -/
theorem avgG_le_capLam (Q c m M : ℕ) (hQ : 3 ≤ Q) (hM : 4 ≤ M) : avgG Q c m M ≤ capLam Q m M := by
  by_cases hMQ : M ≤ Q + 1
  · unfold avgG
    have hsplit : 2 ^ (Q - 3) = 2 ^ (M - 4) * 2 ^ (Q + 1 - M) := by rw [← pow_add]; congr 1; omega
    have hsplitR : (2 : ℝ) ^ (Q - 3) = 2 ^ (M - 4) * 2 ^ (Q + 1 - M) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, sum_range_mul_split, hsplitR]
    have hrow : ∀ v1 : ℕ, ∑ k ∈ range (2 ^ (Q + 1 - M)),
        capG Q c ((1 + 8 * (v1 + 2 ^ (M - 4) * k) : ℕ) : ℝ) m M ≤ 2 ^ (Q + 1 - M) * capLam Q m M := by
      intro v1
      have hU : ∀ k, 1 + 8 * (v1 + 2 ^ (M - 4) * k) = (1 + 8 * v1) + 2 ^ (M - 1) * k := by
        intro k
        obtain ⟨M0, rfl⟩ : ∃ M0, M = M0 + 4 := ⟨M - 4, by omega⟩
        rw [show M0 + 4 - 4 = M0 by omega, show M0 + 4 - 1 = M0 + 3 by omega, pow_add]
        ring
      simp_rw [hU]
      have := avg_capG_le_capLam Q c m M (1 + 8 * v1) hM hMQ
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc (∑ v1 ∈ range (2 ^ (M - 4)), ∑ k ∈ range (2 ^ (Q + 1 - M)),
          capG Q c ((1 + 8 * (v1 + 2 ^ (M - 4) * k) : ℕ) : ℝ) m M) / (2 ^ (M - 4) * 2 ^ (Q + 1 - M))
        ≤ (∑ v1 ∈ range (2 ^ (M - 4)), 2 ^ (Q + 1 - M) * capLam Q m M) /
            (2 ^ (M - 4) * 2 ^ (Q + 1 - M)) := by
          gcongr with v1 _
          exact hrow v1
      _ = capLam Q m M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  · replace hMQ := not_le.mp hMQ
    rw [capLam_eq_one Q m M (by omega)]
    unfold avgG
    simp_rw [capG_eq_one Q c _ m M (by omega)]
    simp

/-- `Σ_n 2^{-(n+2)}(n+1)(α + β n) = α + 2β`. -/
theorem hasSum_half_lin (α β : ℝ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * (α + β * n)) (α + 2 * β) := by
  have h1 := summable_half_pow_succ.hasSum
  rw [tsum_half_pow_succ] at h1
  refine hasSum_of_eq ((h1.mul_left α).add (hasSum_half_moment.mul_left β)) (fun n => by ring)
    (by ring)

/-- **The average over a period.** -/
theorem avg_capG_le (Q c m : ℕ) (hQ : 3 ≤ Q) :
    (∑ v ∈ range (2 ^ (Q - 3)), capG Q c ((1 + 8 * v : ℕ) : ℝ) (m + 2) 1) / 2 ^ (Q - 3) ≤
      (7 / 8 : ℝ) ^ m + (m : ℝ) * (9 + 4 * m) / ((Q : ℝ) + 1) := by
  change avgG Q c (m + 2) 1 ≤ _
  set a : ℝ := (7 / 8 : ℝ) ^ m
  set β : ℝ := (m : ℝ) / ((Q : ℝ) + 1)
  have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  -- level 2
  have hin : ∀ n1 : ℕ, avgG Q c (m + 1) (1 + n1 + 2) ≤ a + β * ((n1 : ℝ) + 7 + 4 * m) := by
    intro n1
    refine (avgG_succ_le Q c m (1 + n1 + 2)).trans ?_
    have hS := hasSum_half_lin (a + β * ((n1 : ℝ) + 5 + 4 * m)) β
    refine (Summable.tsum_le_tsum (fun n2 => ?_) ?_ hS.summable).trans (le_of_eq ?_)
    · have h1 := avgG_le_capLam Q c m (1 + n1 + 2 + n2 + 2) hQ (by omega)
      have h2 := capLam_le Q m (1 + n1 + 2 + n2 + 2)
      have h3 : avgG Q c m (1 + n1 + 2 + n2 + 2) ≤ a + β * ((n1 : ℝ) + 5 + 4 * m + n2) := by
        refine h1.trans (h2.trans (le_of_eq ?_))
        simp only [a, β]
        push_cast
        ring
      have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n2 + 2) * ((n2 : ℝ) + 1) := by positivity
      calc (1 / 2 : ℝ) ^ (n2 + 2) * ((n2 : ℝ) + 1) * avgG Q c m (1 + n1 + 2 + n2 + 2)
          ≤ (1 / 2 : ℝ) ^ (n2 + 2) * ((n2 : ℝ) + 1) * (a + β * ((n1 : ℝ) + 5 + 4 * m + n2)) :=
            mul_le_mul_of_nonneg_left h3 h4
        _ = _ := by ring
    · exact Summable.of_nonneg_of_le
        (fun n => mul_nonneg (by positivity) (avgG_nonneg _ _ _ _))
        (fun n => by
          have := avgG_le_one Q c m (1 + n1 + 2 + n + 2)
          calc (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * avgG Q c m (1 + n1 + 2 + n + 2)
              ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * 1 :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := mul_one _) summable_half_pow_succ
    · rw [hS.tsum_eq]; ring
  -- level 1
  refine (avgG_succ_le Q c (m + 1) 1).trans ?_
  have hS := hasSum_half_lin (a + β * (7 + 4 * m)) β
  refine (Summable.tsum_le_tsum (fun n1 => ?_) ?_ hS.summable).trans (le_of_eq ?_)
  · have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n1 + 2) * ((n1 : ℝ) + 1) := by positivity
    calc (1 / 2 : ℝ) ^ (n1 + 2) * ((n1 : ℝ) + 1) * avgG Q c (m + 1) (1 + n1 + 2)
        ≤ (1 / 2 : ℝ) ^ (n1 + 2) * ((n1 : ℝ) + 1) * (a + β * ((n1 : ℝ) + 7 + 4 * m)) :=
          mul_le_mul_of_nonneg_left (hin n1) h4
      _ = _ := by ring
  · exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (avgG_nonneg _ _ _ _))
      (fun n => by
        have := avgG_le_one Q c (m + 1) (1 + n + 2)
        calc (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * avgG Q c (m + 1) (1 + n + 2)
            ≤ (1 / 2 : ℝ) ^ (n + 2) * ((n : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := mul_one _) summable_half_pow_succ
  · rw [hS.tsum_eq]
    simp only [β]
    field_simp
    ring

/-- **The `3^N` walk is null on Cesàro average.** -/
theorem tendsto_cesaro_thD (c : ℕ) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T, thD c t 1) / T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (show (7 / 8 : ℝ) < 1 by norm_num)
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (4 * ((m : ℝ) * (9 + 4 * m)) / ε)
  set Q := max Q0 3 with hQdef
  have hQ3 : 3 ≤ Q := le_max_right _ _
  set P := 2 ^ (Q - 3) with hP
  set B : ℝ := (7 / 8 : ℝ) ^ m + (m : ℝ) * (9 + 4 * m) / ((Q : ℝ) + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  have hBε : B < ε / 2 := by
    have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) * (9 + 4 * m) / ((Q : ℝ) + 1) < ε / 4 := by
      rw [div_lt_iff₀ hQ1]
      have hQQ : (Q0 : ℝ) ≤ Q := by exact_mod_cast le_max_left Q0 3
      rw [div_lt_iff₀ hε] at hQ0
      nlinarith
    linarith
  set g : ℕ → ℝ := fun s => capG Q c ((9 ^ s % 2 ^ Q : ℕ) : ℝ) (m + 2) 1 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => (capG_bounds Q c _ _ _).1
  have hgper : ∀ d j, g (d + P * j) = g d := by
    intro d j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show d + P * (j + 1) = (d + P * j) + P by ring]
      simp only [hg] at ih ⊢
      rw [pow_nine_period Q _ hQ3, ih]
  have hperiod : ∑ d ∈ range P, g d ≤ P * B := by
    have := avg_capG_le Q c m hQ3
    rw [div_le_iff₀ (by positivity)] at this
    have e := sum_pow_nine_mod_eq Q hQ3 (fun x => capG Q c (x : ℝ) (m + 2) 1)
    simp only [hg]
    rw [e]
    refine this.trans (le_of_eq ?_)
    simp only [hP, hB]
    push_cast
    ring
  have hsumT : ∀ T : ℕ, ∑ t ∈ range T, thD c t 1 ≤ (m + 2 : ℝ) + (T / P + 1 : ℕ) * (P * B) := by
    intro T
    have h1 : ∑ t ∈ range T, thD c t 1 ≤ ∑ t ∈ range (m + 2 + T), thD c t 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun t _ _ => (thD_bounds c t 1).1)
    rw [Finset.sum_range_add] at h1
    have h2 : ∑ t ∈ range (m + 2), thD c t 1 ≤ (m + 2 : ℝ) := by
      calc ∑ t ∈ range (m + 2), thD c t 1 ≤ ∑ t ∈ range (m + 2), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (thD_bounds c t 1).2.1
        _ = (m + 2 : ℝ) := by simp
    have h3 : ∑ s ∈ range T, thD c (m + 2 + s) 1 ≤ ∑ s ∈ range T, g s := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [show m + 2 + s = s + (m + 2) by ring]
      simp only [hg]
      rw [← capG_pow_nine_mod]
      exact thD_le_capG Q c s (m + 2) 1
    have h4 : ∑ s ∈ range T, g s ≤ ∑ s ∈ range (P * (T / P + 1)), g s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by
        have := Nat.lt_div_mul_add (a := T) (show 0 < P by positivity)
        nlinarith [Nat.div_add_mod T P, Nat.mod_lt T (show 0 < P by positivity)]))
        (fun s _ _ => hg0 s)
    have h5 : ∑ s ∈ range (P * (T / P + 1)), g s = (T / P + 1 : ℕ) * ∑ d ∈ range P, g d := by
      rw [sum_range_mul_split]
      simp_rw [hgper]
      rw [Finset.sum_comm]
      simp
    have h6 : ((T / P + 1 : ℕ) : ℝ) * ∑ d ∈ range P, g d ≤ (T / P + 1 : ℕ) * (P * B) :=
      mul_le_mul_of_nonneg_left hperiod (by positivity)
    linarith
  -- the threshold
  obtain ⟨T0, hT0⟩ := exists_nat_gt (4 * ((m : ℝ) + 2 + P) / ε + 2 * P)
  refine ⟨T0 + 1, fun T hT => ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0' : (T0 : ℝ) + 1 ≤ T := by exact_mod_cast hT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun t _ =>
    (thD_bounds c t 1).1) hTpos.le)]
  rw [div_lt_iff₀ hTpos]
  have hdiv : ((T / P + 1 : ℕ) : ℝ) * P ≤ T + P := by
    have : (T / P) * P ≤ T := Nat.div_mul_le_self T P
    have : ((T / P : ℕ) : ℝ) * P ≤ T := by exact_mod_cast this
    push_cast
    linarith
  have hmain := hsumT T
  have hPB : ((T / P + 1 : ℕ) : ℝ) * (P * B) ≤ (T + P) * B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv hB0
  have hTP : 2 * (P : ℝ) < T := by
    have : 0 ≤ 4 * ((m : ℝ) + 2 + P) / ε := by positivity
    linarith
  have hsmall : (m + 2 : ℝ) + P < ε / 4 * T := by
    have h1 : 4 * ((m : ℝ) + 2 + P) / ε < T := by
      have : 0 ≤ 2 * (P : ℝ) := by positivity
      linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hTB : ((T : ℝ) + P) * B ≤ (3 / 2 * T) * B := by
    apply mul_le_mul_of_nonneg_right _ hB0; linarith
  have hTB2 : (3 / 2 * (T : ℝ)) * B ≤ (3 / 2 * T) * (ε / 2) := by
    apply mul_le_mul_of_nonneg_left hBε.le; positivity
  have hP0 : (0 : ℝ) ≤ P := by positivity
  nlinarith

/-- **`ν̂(3^y/2) → 0` on Cesàro average, for every two-map measure.** -/
@[blueprint (title := "Collatz mirror: ν̂(3^y/2) tends to 0 on Cesàro average (exact 2-adic equidistribution of 9^t)")]
theorem tendsto_cesaro_nuHat_three_pow_half {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    Tendsto (fun T : ℕ => (∑ y ∈ range T, ‖nuHat ν ((3 : ℝ) ^ y / 2)‖) / T) atTop (𝓝 0) := by
  set h : ℕ → ℝ := fun t => thD 0 t 1 + thD 1 t 1 with hh
  have hh0 : ∀ t, 0 ≤ h t := fun t => add_nonneg (thD_bounds 0 t 1).1 (thD_bounds 1 t 1).1
  have hC : Tendsto (fun n : ℕ => (∑ t ∈ range n, h t) / n) atTop (𝓝 0) := by
    have := (tendsto_cesaro_thD 0).add (tendsto_cesaro_thD 1)
    rw [add_zero] at this
    refine this.congr (fun n => ?_)
    simp only [hh, Finset.sum_add_distrib, add_div]
  have hd : Tendsto (fun T : ℕ => T / 2 + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun T => Nat.le_succ _) (Nat.tendsto_div_const_atTop (n := 2) (by norm_num))
  have hlim := (hC.comp hd).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun T => div_nonneg
    (Finset.sum_nonneg fun y _ => norm_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have h1 : ∑ y ∈ range T, ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ ≤ ∑ y ∈ range T, h (y / 2) :=
    Finset.sum_le_sum fun y _ => norm_nuHat_three_pow_half_le hν y
  have h2 : ∑ y ∈ range T, h (y / 2) ≤ ∑ y ∈ range (2 * (T / 2 + 1)), h (y / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun y _ _ => hh0 _)
  have h3 : ∀ n : ℕ, ∑ y ∈ range (2 * n), h (y / 2) = 2 * ∑ t ∈ range n, h t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega]
      ring
  rw [h3] at h2
  have hn : ((T / 2 + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (show T / 2 + 1 ≤ T by omega)
  have hnpos : (0 : ℝ) < ((T / 2 + 1 : ℕ) : ℝ) := by positivity
  have hS0 : 0 ≤ ∑ t ∈ range (T / 2 + 1), h t := Finset.sum_nonneg fun t _ => hh0 t
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hTpos]
  calc ∑ y ∈ range T, ‖nuHat ν ((3 : ℝ) ^ y / 2)‖ ≤ 2 * ∑ t ∈ range (T / 2 + 1), h t := by
        linarith
    _ = 2 * ((∑ t ∈ range (T / 2 + 1), h t) / ((T / 2 + 1 : ℕ) : ℝ)) * ((T / 2 + 1 : ℕ) : ℝ) := by
        field_simp
    _ ≤ 2 * ((∑ t ∈ range (T / 2 + 1), h t) / ((T / 2 + 1 : ℕ) : ℝ)) * T := by
        gcongr

end NormalNumbers.ConjecturePoolCollatzFourier
