/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistHistory

/-!
# The share of an exact reset, and Question (e) with both orbits

Companion to `docs/conjecture-pool/strips.md`, E7.4.  `TwistHistory` shows that an exact reset to
an integer `q` has near count `history + strip + copy`, where the history is the backward triangle
of `q` and the copy its forward triangle.  Here the count is turned into a share.

* `theta`, `height_le_theta`, `theta_lt_height`: `height n = ⌊θ n⌋` with `θ = log₃ 2`, and the site
  count `θ N (N+1) / 2 - (N+1) ≤ #sites ≤ θ N (N+1) / 2`.
* `reset_share_le`: **the share of one exact reset.**  A reset at row `k ≤ N` whose history has
  share `≤ β_h` and whose copy has share `≤ β` has near count
  `≤ M #sites + E₁ + E₂ + 4(N+1)` with `M = (1 - β_h β)/(2 - β_h - β)`.  The constant is the maximum
  over `y = k/N` of `β_h y² + 2y(1-y) + β(1-y)²`, by the exact identity
  `M (k+n)² - (β_h k² + 2kn + β n²) = ((1-β_h) k - (1-β) n)² / (2 - β_h - β)`.
  It is `1/(2-β)` when `β_h = 0`, `1/(2-β_h)` when `β = 0`, `(1+β)/2` when `β_h = β`.
* `reset_scale_share_le`: the same along all scales, uniformly in the twist: once the backward and
  forward shares of `q` are eventually `≤ β_h`, `≤ β`, every twist that is an exact reset to `q` at
  scale `N` (any row `1 ≤ k ≤ N`) has near share `≤ M + ε` there.
* `halfAtom_imp`: **`HalfAtom → NatTwistNoAtom ∧ BackwardShareLe 0`** (unconditional).
* `ResetOptimal` (named Prop, open): Question (e) with both orbits,
  `BackwardShareLe β_h → IntTwistShareLe β → TwistShareLe M`.  It follows from
  `AmplificationOptimal`, and it makes `halfAtom_imp` an equivalence
  (`halfAtom_iff_of_resetOptimal`).
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistResetShare

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistQuestionE TwistHistory
  Filter

/-! ### The slope `θ = log₃ 2` -/

/-- `θ = log₃ 2`, the slope of the triangle: row `n` has `⌊θ n⌋` sites. -/
noncomputable def theta : ℝ := Real.log 2 / Real.log 3

theorem theta_pos : 0 < theta :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem theta_lt_one : theta < 1 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold theta
  rw [div_lt_one h3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem height_le_theta (n : ℕ) : (height n : ℝ) ≤ theta * n := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 3^(height n) ≤ 2^n := Nat.pow_log_le_self 3 (by positivity)
  have h2 : (3:ℝ)^(height n) ≤ (2:ℝ)^n := by exact_mod_cast h1
  have h4 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h4
  unfold theta
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  linarith

theorem theta_lt_height (n : ℕ) : theta * n < (height n : ℝ) + 1 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 2^n < 3^(height n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^n)
  have h2 : (2:ℝ)^n < (3:ℝ)^(height n + 1) := by exact_mod_cast h1
  have h4 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  unfold theta
  rw [div_mul_eq_mul_div, div_lt_iff₀ h3]
  linarith

/-- `2 #sites ≤ θ N (N+1)`. -/
theorem two_mul_card_sites_le_theta (N : ℕ) :
    2 * ((sites 2 3 N Set.univ).card : ℝ) ≤ theta * N * (N + 1) := by
  have h1 : 2 * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((N:ℝ) + 1) * height N := by
    exact_mod_cast two_mul_card_sites_le N
  have h2 := height_le_theta N
  have h3 : ((N:ℝ) + 1) * height N ≤ ((N:ℝ) + 1) * (theta * N) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- `(N+1)(θ N - 2) ≤ 2 #sites`. -/
theorem theta_le_two_mul_card_sites (N : ℕ) :
    ((N:ℝ) + 1) * (theta * N - 2) ≤ 2 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 : ((N:ℝ) + 1) * height N ≤ 2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast le_two_mul_card_sites N
  have h2 := theta_lt_height N
  have h3 : ((N:ℝ) + 1) * (theta * N - 1) ≤ ((N:ℝ) + 1) * height N :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem card_sites_mono {a b : ℕ} (h : a ≤ b) :
    (sites 2 3 a Set.univ).card ≤ (sites 2 3 b Set.univ).card := by
  apply Finset.card_le_card
  rintro ⟨n, j⟩ hp
  rw [mem_sites (by decide : 2 ≤ 3)] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans h, hp.2.2⟩

/-- `(N+1)(N-3) ≤ 4 #sites`. -/
private theorem card_sites_lower (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤
      2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-! ### The share of one exact reset -/

/-- The optimization behind `reset_share_le`, in real variables: `k` the reset row, `n₁ = N - k`,
`Sh`, `Sc`, `SN` the site counts of the history, the copy and the whole triangle. -/
private theorem reset_arith {βh β θ k n₁ Sh Sc SN : ℝ} (hβh0 : 0 ≤ βh) (hβh1 : βh ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hD : 0 < 2 - βh - β) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hk : 1 ≤ k) (hn : 0 ≤ n₁)
    (hSh : 2 * Sh ≤ θ * (k - 1) * k) (hSc : 2 * Sc ≤ θ * n₁ * (n₁ + 1))
    (hSN : (k + n₁ + 1) * (θ * (k + n₁) - 2) ≤ 2 * SN) :
    βh * Sh + (n₁ + 1) * (θ * k + 1) + β * Sc ≤
      (1 - βh*β) / (2 - βh - β) * SN + 4 * (k + n₁ + 1) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (1 - βh*β) / (2 - βh - β) := ⟨_, rfl⟩
  rw [← hM]
  have hDne : 2 - βh - β ≠ 0 := ne_of_gt hD
  have hMD : M * (2 - βh - β) = 1 - βh*β := by
    rw [hM]
    exact div_mul_cancel₀ _ hDne
  have hprod : 0 ≤ (1 - βh) * (1 - β) := mul_nonneg (by linarith) (by linarith)
  have hp1 : 0 ≤ βh * (1 - β) := mul_nonneg hβh0 (by linarith)
  have hp2 : 0 ≤ β * (1 - βh) := mul_nonneg hβ0 (by linarith)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (by linarith) hD.le
  have hM1 : M ≤ 1 := by
    rw [hM, div_le_one hD]
    linarith
  -- the quadratic identity
  have hquad : βh*k^2 + 2*k*n₁ + β*n₁^2 ≤ M*(k+n₁)^2 := by
    have h1 : (M*(k+n₁)^2 - (βh*k^2 + 2*k*n₁ + β*n₁^2)) * (2 - βh - β) =
        ((1-βh)*k - (1-β)*n₁)^2 := by
      have h2 : (M*(k+n₁)^2 - (βh*k^2 + 2*k*n₁ + β*n₁^2)) * (2 - βh - β) =
          (M * (2 - βh - β)) * (k+n₁)^2 - (βh*k^2 + 2*k*n₁ + β*n₁^2) * (2 - βh - β) := by
        ring
      rw [h2, hMD]
      ring
    have h3 : 0 ≤ ((1-βh)*k - (1-β)*n₁)^2 := sq_nonneg _
    have h4 : (βh*k^2 + 2*k*n₁ + β*n₁^2) * (2 - βh - β) ≤ (M*(k+n₁)^2) * (2 - βh - β) := by
      linarith
    exact le_of_mul_le_mul_right h4 hD
  have hk0 : 0 ≤ k := by linarith
  have h1 : βh * (2 * Sh) ≤ βh * (θ * (k - 1) * k) := mul_le_mul_of_nonneg_left hSh hβh0
  have h2 : β * (2 * Sc) ≤ β * (θ * n₁ * (n₁ + 1)) := mul_le_mul_of_nonneg_left hSc hβ0
  have h3 : M * ((k + n₁ + 1) * (θ * (k + n₁) - 2)) ≤ M * (2 * SN) :=
    mul_le_mul_of_nonneg_left hSN hM0
  have h4 : θ * (βh*k^2 + 2*k*n₁ + β*n₁^2) ≤ θ * (M*(k+n₁)^2) :=
    mul_le_mul_of_nonneg_left hquad hθ0.le
  have h5 : 0 ≤ θ * βh * k := mul_nonneg (mul_nonneg hθ0.le hβh0) hk0
  have h6 : θ * k ≤ k := mul_le_of_le_one_left hk0 hθ1.le
  have h7 : θ * β * n₁ ≤ n₁ := by
    have h : θ * β ≤ 1 := mul_le_one₀ hθ1.le hβ0 hβ1
    exact mul_le_of_le_one_left hn h
  have h8 : 0 ≤ M * θ * (k + n₁) := mul_nonneg (mul_nonneg hM0 hθ0.le) (by linarith)
  have h9 : M * (k + n₁ + 1) ≤ k + n₁ + 1 := mul_le_of_le_one_left (by linarith) hM1
  linarith

/-- **The share of one exact reset.**  Let `c 2^k ≡ q (mod 3^height N)` with `1 ≤ k ≤ N`.  If the
history (the backward triangle of `q` through `k - 1` rows) has at most `β_h #sites + E₁` near sites
and the copy (the triangle of `q` through row `N - k`) at most `β #sites + E₂`, then the twist has
at most `M #sites + E₁ + E₂ + 4(N+1)` near sites through row `N`,
`M = (1 - β_h β)/(2 - β_h - β)`. -/
@[blueprint (title := "Share of an exact reset: at most (1 - β_h β)/(2 - β_h - β), from backward share β_h and forward share β")]
theorem reset_share_le {c q k N r : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N)
    (hc : c * 2^k ≡ q [MOD 3^height N]) {βh β E₁ E₂ : ℝ} (hβh0 : 0 ≤ βh) (hβh1 : βh ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hD : βh + β < 2)
    (h₁ : ((backSites q (k-1) r).card : ℝ) ≤ βh * (sites 2 3 (k-1) Set.univ).card + E₁)
    (h₂ : ((nearSites q (N-k) r).card : ℝ) ≤ β * (sites 2 3 (N-k) Set.univ).card + E₂) :
    ((nearSites c N r).card : ℝ) ≤
      (1 - βh*β) / (2 - βh - β) * (sites 2 3 N Set.univ).card + E₁ + E₂ + 4 * ((N:ℝ) + 1) := by
  obtain ⟨n₁, rfl⟩ : ∃ n₁, N = k + n₁ := ⟨N - k, by omega⟩
  have e1 : k + n₁ + 1 - k = n₁ + 1 := by omega
  have e2 : k + n₁ - k = n₁ := by omega
  rw [e2] at h₂
  have hreset := nearSites_card_le_reset (r := r) hk hc
  rw [e1, e2] at hreset
  have hhist : nearSites c (k-1) r = backSites q (k-1) r := by
    apply nearSites_eq_backSites
    have e : k - 1 + 1 = k := by omega
    rw [e]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 3 (hmono' (by omega))) hc
  rw [hhist] at hreset
  have hresetr : ((nearSites c (k + n₁) r).card : ℝ) ≤ ((backSites q (k-1) r).card : ℝ) +
      ((n₁:ℝ) + 1) * ((height k : ℝ) + 1) + ((nearSites q n₁ r).card : ℝ) := by
    exact_mod_cast hreset
  have hstrip : ((n₁:ℝ) + 1) * ((height k : ℝ) + 1) ≤ ((n₁:ℝ) + 1) * (theta * k + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [height_le_theta k]) (by positivity)
  have hSh : 2 * ((sites 2 3 (k-1) Set.univ).card : ℝ) ≤ theta * ((k:ℝ) - 1) * k := by
    have h := two_mul_card_sites_le_theta (k-1)
    have e : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [e] at h
    have e' : theta * ((k:ℝ) - 1) * ((k:ℝ) - 1 + 1) = theta * ((k:ℝ) - 1) * k := by ring
    rw [e'] at h
    exact h
  have hSc := two_mul_card_sites_le_theta n₁
  have hSN := theta_le_two_mul_card_sites (k + n₁)
  have ekn : ((k + n₁ : ℕ) : ℝ) = (k:ℝ) + n₁ := Nat.cast_add k n₁
  rw [ekn] at hSN ⊢
  have key := reset_arith hβh0 hβh1 hβ0 hβ1 (by linarith) theta_pos theta_lt_one
    (by exact_mod_cast hk1 : (1:ℝ) ≤ k) (Nat.cast_nonneg n₁) hSh hSc hSN
  linarith

/-- **Exact resets to `q`, at all scales.**  If the backward triangle of `q` has eventual near share
`≤ β_h` at some scale and its forward triangle eventual near share `≤ β` at some scale, then at a
common scale every twist that is an exact reset to `q` through row `N` (at any row `1 ≤ k ≤ N`) has
near share `≤ M + ε`, for all large `N`, uniformly in the twist. -/
theorem reset_scale_share_le {q : ℕ} {βh β : ℝ} (hβh0 : 0 ≤ βh) (hβh1 : βh ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hD : βh + β < 2)
    (hb : ∃ r, 1 ≤ r ∧ ∀ᶠ k in atTop,
      ((backSites q k r).card : ℝ) ≤ βh * (sites 2 3 k Set.univ).card)
    (hf : ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      ((nearSites q N r).card : ℝ) ≤ β * (sites 2 3 N Set.univ).card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop, ∀ c k : ℕ, 1 ≤ k → k ≤ N →
      c * 2^k ≡ q [MOD 3^height N] →
      ((nearSites c N r).card : ℝ) ≤
        ((1 - βh*β) / (2 - βh - β) + ε) * (sites 2 3 N Set.univ).card := by
  obtain ⟨r₁, hr₁, hb'⟩ := hb
  obtain ⟨r₂, hr₂, hf'⟩ := hf
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hb'
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hf'
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = ((sites 2 3 K₀ Set.univ).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = ((sites 2 3 T₀ Set.univ).card : ℝ) := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; exact Nat.cast_nonneg _
  have hE₂0 : 0 ≤ E₂ := by rw [hE₂]; exact Nat.cast_nonneg _
  refine ⟨max r₁ r₂, le_trans hr₁ (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (⌈4 * (E₁ + E₂ + 4) / ε⌉₊ + 3)] with N hN c k hk1 hk hc
  -- the history
  have h₁ : ((backSites q (k-1) (max r₁ r₂)).card : ℝ) ≤
      βh * (sites 2 3 (k-1) Set.univ).card + E₁ := by
    have hanti : ((backSites q (k-1) (max r₁ r₂)).card : ℝ) ≤
        ((backSites q (k-1) r₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (backSites_anti q (k-1) (le_max_left r₁ r₂))
    have hS0 : (0:ℝ) ≤ βh * (sites 2 3 (k-1) Set.univ).card :=
      mul_nonneg hβh0 (Nat.cast_nonneg _)
    rcases le_or_gt K₀ (k-1) with hle | hgt
    · have h1 := hK₀ (k-1) hle
      linarith
    · have h1 : ((backSites q (k-1) r₁).card : ℝ) ≤ ((sites 2 3 (k-1) Set.univ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (backSites_subset q (k-1) r₁)
      have h2 : ((sites 2 3 (k-1) Set.univ).card : ℝ) ≤ E₁ := by
        rw [hE₁]
        exact_mod_cast card_sites_mono hgt.le
      linarith
  -- the copy
  have h₂ : ((nearSites q (N-k) (max r₁ r₂)).card : ℝ) ≤
      β * (sites 2 3 (N-k) Set.univ).card + E₂ := by
    have hanti : ((nearSites q (N-k) (max r₁ r₂)).card : ℝ) ≤
        ((nearSites q (N-k) r₂).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (nearSites_anti q (N-k) (le_max_right r₁ r₂))
    have hS0 : (0:ℝ) ≤ β * (sites 2 3 (N-k) Set.univ).card :=
      mul_nonneg hβ0 (Nat.cast_nonneg _)
    rcases le_or_gt T₀ (N-k) with hle | hgt
    · have h1 := hT₀ (N-k) hle
      linarith
    · have hsub : nearSites q (N-k) r₂ ⊆ sites 2 3 (N-k) Set.univ := by
        rintro ⟨n, j⟩ hp
        rw [mem_nearSites_iff] at hp
        rw [mem_sites (by decide : 2 ≤ 3)]
        exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, Set.mem_univ _⟩
      have h1 : ((nearSites q (N-k) r₂).card : ℝ) ≤ ((sites 2 3 (N-k) Set.univ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((sites 2 3 (N-k) Set.univ).card : ℝ) ≤ E₂ := by
        rw [hE₂]
        exact_mod_cast card_sites_mono hgt.le
      linarith
  have hmain := reset_share_le hk1 hk hc hβh0 hβh1 hβ0 hβ1 hD h₁ h₂
  -- the error terms are below `ε #sites`
  have hS := card_sites_lower N
  have hNe : 4 * (E₁ + E₂ + 4) / ε + 3 ≤ (N:ℝ) := by
    have h5 := Nat.le_ceil (4 * (E₁ + E₂ + 4) / ε)
    have h6 : ((⌈4 * (E₁ + E₂ + 4) / ε⌉₊ + 3 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    push_cast at h6
    linarith
  have h7 : 4 * (E₁ + E₂ + 4) ≤ ε * ((N:ℝ) - 3) := by
    have h := mul_le_mul_of_nonneg_left (by linarith : 4 * (E₁ + E₂ + 4) / ε ≤ (N:ℝ) - 3) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h8 : ((N:ℝ) + 1) * (4 * (E₁ + E₂ + 4)) ≤ ((N:ℝ) + 1) * (ε * ((N:ℝ) - 3)) :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  have h9 : ε * (((N:ℝ) + 1) * ((N:ℝ) - 3)) ≤ ε * (4 * ((sites 2 3 N Set.univ).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hS hε.le
  have h10 : 0 ≤ (N:ℝ) * (E₁ + E₂) := mul_nonneg hN0 (by linarith)
  linarith

/-- The same from the share statements: for `β_h' > β_h` and `β' > β`. -/
theorem reset_scale_share_le_of_shares {βh β : ℝ} (hb : BackwardShareLe βh)
    (hf : IntTwistShareLe β) {q : ℕ} (hq : ¬ 3 ∣ q) {βh' β' : ℝ} (h0 : 0 ≤ βh') (h1 : βh < βh')
    (h1' : βh' ≤ 1) (h0' : 0 ≤ β') (h2 : β < β') (h2' : β' ≤ 1) (hD : βh' + β' < 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop, ∀ c k : ℕ, 1 ≤ k → k ≤ N →
      c * 2^k ≡ q [MOD 3^height N] →
      ((nearSites c N r).card : ℝ) ≤
        ((1 - βh'*β') / (2 - βh' - β') + ε) * (sites 2 3 N Set.univ).card := by
  obtain ⟨r₁, hr₁, hev₁⟩ := hb q hq (βh' - βh) (by linarith)
  obtain ⟨r₂, hr₂, hev₂⟩ := hf q hq (β' - β) (by linarith)
  have e₁ : βh + (βh' - βh) = βh' := by ring
  have e₂ : β + (β' - β) = β' := by ring
  rw [e₁] at hev₁
  rw [e₂] at hev₂
  exact reset_scale_share_le h0 h1' h0' h2' hD ⟨r₁, hr₁, hev₁⟩ ⟨r₂, hr₂, hev₂⟩ hε

/-! ### Question (e) with both orbits -/

theorem twistShareLe_mono {α α' : ℝ} (h : α ≤ α') (hα : TwistShareLe α) : TwistShareLe α' := by
  intro d hd ε hε
  obtain ⟨r, hr, hev⟩ := hα d hd ε hε
  refine ⟨r, hr, hev.mono fun N hN => ?_⟩
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (by linarith : α + ε ≤ α' + ε) hS
  linarith

/-- **Half-Atom needs both orbits of every integer**: it forces the forward triangles
(`NatTwistNoAtom`, equivalently `NoRationalConcentration`) and the backward triangles of the integers
prime to 3 to carry no atom at `0`. -/
@[blueprint (title := "Half-Atom implies no atom for the forward and for the backward orbit of every integer twist")]
theorem halfAtom_imp (h : HalfAtom) : NatTwistNoAtom ∧ BackwardShareLe 0 :=
  ⟨natTwistNoAtom_of_halfAtom h, backwardShareLe_zero_of_halfAtom h⟩

/-- **Question (e) with both orbits** (named Prop, open): no twist beats one exact reset.  If the
backward triangles of the integers have atoms `≤ β_h` and the forward triangles atoms `≤ β`, every
twist has atom `≤ (1 - β_h β)/(2 - β_h - β)`.  `reset_scale_share_le` is the case of the twists that
are an exact reset at the scale considered; the open part is every other twist (several anchors, or
anchors `A ≈ 3^(σN)`).  Weaker than `AmplificationOptimal`
(`resetOptimal_of_amplificationOptimal`). -/
def ResetOptimal : Prop :=
  ∀ βh β : ℝ, 0 ≤ βh → βh ≤ 1 → 0 ≤ β → β ≤ 1 → βh + β < 2 →
    BackwardShareLe βh → IntTwistShareLe β → TwistShareLe ((1 - βh*β) / (2 - βh - β))

theorem resetOptimal_of_amplificationOptimal (h : AmplificationOptimal) : ResetOptimal := by
  intro βh β hβh0 hβh1 hβ0 hβ1 hD _ hf
  refine twistShareLe_mono ?_ (h β hβ0 hβ1 hf)
  have h2b : 0 < 2 - β := by linarith
  have hD' : 0 < 2 - βh - β := by linarith
  rw [div_le_div_iff₀ h2b hD']
  linarith [mul_nonneg hβh0 (sq_nonneg (1 - β))]

/-- Under `ResetOptimal`, Half-Atom is exactly "no atom for either orbit of any integer twist". -/
theorem halfAtom_iff_of_resetOptimal (h : ResetOptimal) :
    HalfAtom ↔ NatTwistNoAtom ∧ BackwardShareLe 0 := by
  refine ⟨halfAtom_imp, fun hNB => ?_⟩
  have h0 := h 0 0 (le_refl 0) (by norm_num) (le_refl 0) (by norm_num) (by norm_num) hNB.2
    (natTwistNoAtom_iff.mp hNB.1)
  have e : ((1:ℝ) - 0*0) / (2 - 0 - 0) = 1/2 := by norm_num
  rw [e] at h0
  exact halfAtom_iff.mpr h0

end NormalNumbers.ConjecturePoolDigits.TwistResetShare
