/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistSpectrum
import NormalNumbers.ConjecturePoolTwistResetShare

/-!
# The lower count: many unit twists with a prescribed near share

`TwistRowCount.card_twists_share_le` bounds from above the number of residues modulo `3^height N`
whose triangle has near share `β`.  This file gives the matching lower counts, from one reset of
partial depth.

A *reset at row `k` to depth `J`* is a residue with `c 2^k ≡ 1 (mod 3^J)`.  In row `k + t` its
residue modulo `3^j` is `2^t` for every column `j ≤ J`, so the columns
`height t + r < j ≤ min J (height (k + t))` are near (`lowSites_card_ge_of_reset`).  The zone is a
trapezoid; in real terms it holds at least `θ k² - (2θk + θ - J)² / (2θ) - (r+1) k` sites through row
`2k` (`reset_low_card_ge`), and it only uses the digits of `c` below `J`, so all `3^(height N - J)`
lifts of the reset residue carry it (`card_units_ge_of_reset`, via
`TwistSpectrum.card_units_ge_of_lowSites`).

* `card_twists_share_ge`: for `0 ≤ u ≤ 1/2`, at least `3^(u height N)` unit residues have near share
  `≥ 1/2 - u² - η` (reset at `k = N/2` to depth `(1 - u) height N`).
* `card_twists_share_ge_low`: for `1/2 ≤ u < 1`, at least `3^(u height N)` unit residues have near
  share `≥ (1 - u)² - η` (reset at `k = (1 - u) N` to depth `height k`).
* `card_twists_share_ge_all`: among *all* residues, at least `3^((1 - v) height N)` have near share
  `≥ 2v - v² - η` (the multiples of `3^(v height N)`; the asymptotic form of
  `TwistSpectrum.card_twists_ge_lowRegion`).
* `setHalfAtom_delta_le`: in `TwistSpectrum.SetHalfAtom` the admissible `δ` is at most `η²`.

In exponent form, at share `s`: units `≥ √(1/2 - s)` for `1/4 ≤ s ≤ 1/2` and `≥ 1 - √s` for
`s ≤ 1/4`; all residues `≥ √(1 - s)`; upper bound `1 - s/2` (`card_twists_share_le`).  These are
counts of twists.  None of them says anything about one twist.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistCountLower

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistStripRigidity
  TwistSpectrum TwistResetShare Filter

/-! ### The partial zero zone of a reset -/

/-- **The partial zero zone.**  If `c 2^k ≡ 1 (mod 3^J)` then in row `k + t` every column `j` with
`height t + r < j ≤ min J (height (k + t))` is near zero at scale `r`: the residue there is `2^t`. -/
theorem lowSites_card_ge_of_reset {c k J : ℕ} (r T : ℕ) (hc : c * 2^k ≡ 1 [MOD 3^J]) :
    ∑ t ∈ Finset.Icc 1 T, (min J (height (k+t)) - (height t + r)) ≤
      (lowSites c (k+T) r J).card := by
  classical
  have hcard : ∑ t ∈ Finset.Icc 1 T, (min J (height (k+t)) - (height t + r)) =
      ((Finset.Icc 1 T).sigma fun t => Finset.Ioc (height t + r) (min J (height (k+t)))).card := by
    rw [Finset.card_sigma]
    simp only [Nat.card_Ioc]
  rw [hcard]
  apply Finset.card_le_card_of_injOn (fun p : (Σ _ : ℕ, ℕ) => (k + p.1, p.2))
  · rintro ⟨t, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
    dsimp only at hp
    obtain ⟨⟨ht1, htT⟩, hj1, hj2⟩ := hp
    have hjJ : j ≤ J := hj2.trans (min_le_left _ _)
    have hjh : j ≤ height (k+t) := hj2.trans (min_le_right _ _)
    have h2t : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
    have hlt : 2^t < 3^j := h2t.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmod : (c * 2^(k+t)) % 3^j = 2^t := by
      have h1 : c * 2^k ≡ 1 [MOD 3^j] := hc.of_dvd (pow_dvd_pow 3 hjJ)
      have h2 : (c * 2^k * 2^t) % 3^j = (1 * 2^t) % 3^j := h1.mul_right _
      rw [pow_add, ← mul_assoc, h2, one_mul, Nat.mod_eq_of_lt hlt]
    show (k+t, j) ∈ ((lowSites c (k+T) r J : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    rw [Finset.mem_coe, lowSites, Finset.mem_filter, mem_nearSites_iff]
    refine ⟨⟨⟨by omega, by omega, by omega, Nat.pow_le_of_le_log (by positivity) hjh⟩,
      Or.inl ?_⟩, hjJ⟩
    rw [hmod]
    calc 3^r * 2^t < 3^r * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2t (by positivity)
      _ = 3^(r + (height t + 1)) := (pow_add ..).symm
      _ ≤ 3^j := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rintro ⟨t, j⟩ _ ⟨t', j'⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have h3 : t = t' := by omega
    subst h3
    subst h2
    rfl

/-- The low near sites grow with the cutoff row. -/
theorem lowSites_mono_row (c r b : ℕ) {N N' : ℕ} (h : N ≤ N') :
    lowSites c N r b ⊆ lowSites c N' r b := by
  rintro ⟨n, j⟩ hp
  rw [lowSites, Finset.mem_filter, mem_nearSites_iff] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.1.trans h, hp.1.1.2.2⟩, hp.1.2⟩, hp.2⟩

/-- `Σ_{t ≤ T} (t - a)⁺ ≤ ((T - a)⁺ + 1)² / 2`. -/
theorem sum_posPart_le (a : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, max 0 ((t:ℝ) - a) ≤ (max 0 ((T:ℝ) - a) + 1)^2 / 2 := by
  induction T with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    positivity
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rcases le_or_gt ((T:ℝ) + 1 - a) 0 with h | h
    · rw [max_eq_left h]
      have h' : (T:ℝ) - a ≤ 0 := by linarith
      rw [max_eq_left h'] at ih
      linarith
    · rw [max_eq_right h.le]
      rcases le_or_gt ((T:ℝ) - a) 0 with h' | h'
      · rw [max_eq_left h'] at ih
        nlinarith
      · rw [max_eq_right h'.le] at ih
        nlinarith

theorem half_lt_theta : 1/2 < theta := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold theta
  rw [lt_div_iff₀ h3]
  have h4 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h5 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  linarith

/-- **The zone of a reset, in real terms.**  A reset at row `k` to depth `J ≤ height (2k)` has at
least `θ k² - (2θk + θ - J)² / (2θ) - (r+1) k` near sites in the columns `j ≤ J` through row `2k`. -/
theorem reset_low_card_ge {c k J : ℕ} (r : ℕ) (hc : c * 2^k ≡ 1 [MOD 3^J])
    (hJ : J ≤ height (2*k)) :
    theta * (k:ℝ)^2 - (2 * theta * k + theta - J)^2 / (2 * theta) - ((r:ℝ) + 1) * k ≤
      ((lowSites c (2*k) r J).card : ℝ) := by
  have hθ := theta_pos
  have h1 := lowSites_card_ge_of_reset r k hc
  rw [← two_mul] at h1
  have h1r : ((∑ t ∈ Finset.Icc 1 k, (min J (height (k+t)) - (height t + r)) : ℕ) : ℝ) ≤
      ((lowSites c (2*k) r J).card : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sum] at h1r
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = (J:ℝ) / theta - k := ⟨_, rfl⟩
  have hθt₀ : theta * t₀ = J - theta * k := by
    rw [ht₀]; field_simp
  have hterm : ∀ t ∈ Finset.Icc 1 k,
      (theta * k - ((r:ℝ) + 1)) + (-theta) * max 0 ((t:ℝ) - t₀) ≤
        ((min J (height (k+t)) - (height t + r) : ℕ) : ℝ) := by
    intro t _
    refine le_trans ?_ (cast_sub_ge _ _)
    have hmax1 : (t:ℝ) - t₀ ≤ max 0 ((t:ℝ) - t₀) := le_max_right _ _
    have hmax0 : (0:ℝ) ≤ max 0 ((t:ℝ) - t₀) := le_max_left _ _
    have hm1 : theta * ((t:ℝ) - t₀) ≤ theta * max 0 ((t:ℝ) - t₀) :=
      mul_le_mul_of_nonneg_left hmax1 hθ.le
    have hm0 : 0 ≤ theta * max 0 ((t:ℝ) - t₀) := mul_nonneg hθ.le hmax0
    have hht := height_le_theta t
    have hhkt := theta_lt_height (k+t)
    push_cast at hhkt ⊢
    rw [le_sub_iff_add_le]
    apply le_min
    · nlinarith
    · nlinarith
  have hle := (Finset.sum_le_sum hterm).trans h1r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    add_tsub_cancel_right] at hle
  have hS := sum_posPart_le t₀ k
  have hJr : (J:ℝ) ≤ theta * (2 * k) := by
    have h2 : (J:ℝ) ≤ height (2*k) := by exact_mod_cast hJ
    have h3 := height_le_theta (2*k)
    push_cast at h3
    linarith
  have hx : 0 ≤ (k:ℝ) - t₀ := by
    have : theta * t₀ ≤ theta * k := by rw [hθt₀]; linarith
    have := le_of_mul_le_mul_left this hθ
    linarith
  rw [max_eq_right hx] at hS
  have hkey : (k:ℝ) - t₀ + 1 = (2 * theta * k + theta - J) / theta := by
    rw [ht₀]; field_simp; ring
  rw [hkey] at hS
  have hθS := mul_le_mul_of_nonneg_left hS hθ.le
  have e2 : theta * (((2 * theta * k + theta - J) / theta)^2 / 2) =
      (2 * theta * k + theta - J)^2 / (2 * theta) := by
    field_simp
  rw [e2] at hθS
  nlinarith

/-- The inverse of `2^k` modulo `3^J` is a unit residue. -/
theorem exists_reset_residue (k : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ c₀, c₀ < 3^J ∧ c₀ % 3 ≠ 0 ∧ c₀ * 2^k ≡ 1 [MOD 3^J] := by
  have hcop : Nat.Coprime (2^k) (3^J) := Nat.Coprime.pow _ _ (by norm_num)
  have h1 : 1 < 3^J := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨m, hm, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
  have hmod' : m * 2^k ≡ 1 [MOD 3^J] := by
    show m * 2^k % 3^J = 1 % 3^J
    rw [mul_comm, hmod, Nat.mod_eq_of_lt h1]
  refine ⟨m, hm, ?_, hmod'⟩
  intro h0
  have h3 : (3:ℕ) ∣ 3^J := dvd_pow_self 3 (by omega)
  have h4 : m * 2^k ≡ 1 [MOD 3] := hmod'.of_dvd h3
  have h5 : m * 2^k % 3 = 0 := by
    rw [Nat.mul_mod, h0]; simp
  have h6 : m * 2^k % 3 = 1 % 3 := h4
  omega

/-- **The lifts of a reset.**  For `1 ≤ J ≤ height (2k)` and `2k ≤ N`, at least `3^(height N - J)`
unit residues modulo `3^height N` have `≥ θ k² - (2θk + θ - J)² / (2θ) - (r+1) k` near sites. -/
theorem card_units_ge_of_reset {k J N : ℕ} (r : ℕ) (hJ1 : 1 ≤ J) (hJ : J ≤ height (2*k))
    (hkN : 2*k ≤ N) {x : ℝ}
    (hx : x ≤ theta * (k:ℝ)^2 - (2 * theta * k + theta - J)^2 / (2 * theta) - ((r:ℝ) + 1) * k) :
    3^(height N - J) ≤ ((Finset.range (3^height N)).filter fun c =>
      c % 3 ≠ 0 ∧ x ≤ ((nearSites c N r).card : ℝ)).card := by
  obtain ⟨c₀, hc₀, hunit, hmod⟩ := exists_reset_residue k hJ1
  have hJN : J ≤ height N := hJ.trans (hmono' hkN)
  refine card_units_ge_of_lowSites hJ1 hJN hc₀ hunit ?_
  calc x ≤ _ := hx
    _ ≤ ((lowSites c₀ (2*k) r J).card : ℝ) := reset_low_card_ge r hmod hJ
    _ ≤ ((lowSites c₀ N r J).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (lowSites_mono_row c₀ r J hkN)

/-! ### Asymptotic counts -/

/-- Raising the share threshold shrinks the set of unit residues. -/
theorem card_share_mono (N r : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ((Finset.range (3^height N)).filter fun c =>
      c % 3 ≠ 0 ∧ b * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((nearSites c N r).card : ℝ)).card ≤
    ((Finset.range (3^height N)).filter fun c =>
      c % 3 ≠ 0 ∧ a * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((nearSites c N r).card : ℝ)).card := by
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, le_trans (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) hc.2.2⟩

/-- The threshold `N ≥ ⌈C / (η θ)⌉ + m` gives `C ≤ η θ N`. -/
private theorem big_of_ge {C η : ℝ} (hη : 0 < η) {N m : ℕ}
    (hN : ⌈C / (η * theta)⌉₊ + m ≤ N) : C ≤ η * theta * N := by
  have hθ := theta_pos
  have h1 : C / (η * theta) ≤ ⌈C / (η * theta)⌉₊ := Nat.le_ceil _
  have h2 : ((⌈C / (η * theta)⌉₊ : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (by omega : ⌈C / (η * theta)⌉₊ ≤ N)
  have h3 : C / (η * theta) ≤ N := h1.trans h2
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

/-- The real arithmetic of `card_twists_share_ge`: reset row `K ≈ n/2`, depth
`J ≈ (1 - u) θ n`. -/
private theorem share_arith_half {θ u η n K Jr h S r : ℝ} (hr : 0 ≤ r) (hθ : 1/2 < θ)
    (hθ1 : θ < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/2) (hη : 0 < η) (hcoef : 0 ≤ 1/2 - u^2 - η)
    (hn : 8 ≤ n) (hK1 : n - 1 ≤ 2*K) (hK2 : 2*K ≤ n) (hh : θ*n - 1 < h)
    (hJlo : (1-u)*(h-1) - 1 < Jr) (hJhi : Jr ≤ 2*θ*K)
    (hS : 2*S ≤ θ*n*(n+1)) (hbig : 40 + r ≤ η*θ*n) :
    (1/2 - u^2 - η) * S ≤ θ*K^2 - (2*θ*K + θ - Jr)^2/(2*θ) - (r+1)*K := by
  have hθ0 : 0 < θ := by linarith
  have hD0 : 0 ≤ 2*θ*K + θ - Jr := by linarith
  have ha1 : (1-u)*(θ*n - 2) ≤ (1-u)*(h - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hθK : θ*(2*K) ≤ θ*n := mul_le_mul_of_nonneg_left hK2 hθ0.le
  have hDle : 2*θ*K + θ - Jr ≤ u*θ*n + 4 := by nlinarith
  have hDsq : (2*θ*K + θ - Jr)^2 ≤ (u*θ*n + 4)^2 := pow_le_pow_left₀ hD0 hDle 2
  have hdiv : (2*θ*K + θ - Jr)^2/(2*θ) ≤ (u*θ*n + 4)^2/(2*θ) :=
    div_le_div_of_nonneg_right hDsq (by linarith)
  have hexp : (u*θ*n + 4)^2/(2*θ) = u^2*θ*n^2/2 + 4*u*n + 8/θ := by
    field_simp; ring
  have hinv : 8/θ ≤ 16 := by rw [div_le_iff₀ hθ0]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hKsq : (n-1)^2/4 ≤ K^2 := by nlinarith
  have hθKsq : θ*((n-1)^2/4) ≤ θ*K^2 := mul_le_mul_of_nonneg_left hKsq hθ0.le
  have hrK : (r+1)*K ≤ (r+1)*(n/2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcS : (1/2 - u^2 - η) * S ≤ (1/2 - u^2 - η) * (θ*n*(n+1)/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have hn0 : 0 ≤ n := by linarith
  have hbig2 : (40 + r)*n ≤ η*θ*n*n := mul_le_mul_of_nonneg_right hbig hn0
  have hθn : θ*n ≤ 1*n := mul_le_mul_of_nonneg_right hθ1.le hn0
  have hun : u*n ≤ 1/2*n := mul_le_mul_of_nonneg_right hu1 hn0
  have hu2 : 0 ≤ u^2*θ*n := by positivity
  have hηθn : 0 ≤ η*θ*n := by positivity
  have hrn : 0 ≤ r*n := mul_nonneg hr hn0
  rw [hexp] at hdiv
  nlinarith

private theorem card_twists_share_ge_aux {u η : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1/2) (hη : 0 < η)
    (hcoef : 0 ≤ 1/2 - u^2 - η) (r : ℕ) :
    ∀ᶠ N in atTop, (3:ℝ)^(u * (height N : ℝ)) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - u^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
  have hθ := theta_pos
  have hθ2 := half_lt_theta
  have hθ1 := theta_lt_one
  filter_upwards [eventually_ge_atTop (⌈(40 + (r:ℝ)) / (η * theta)⌉₊ + 8)] with N hN
  have hN8 : 8 ≤ N := by omega
  have hbig : 40 + (r:ℝ) ≤ η * theta * N := big_of_ge hη hN
  obtain ⟨k, hk⟩ : ∃ k, k = N / 2 := ⟨_, rfl⟩
  have hk2 : 2 * k ≤ N := by omega
  have hk3 : N ≤ 2 * k + 1 := by omega
  have hh4 : 4 ≤ height N := by
    have := half_le_height N
    omega
  have hh2k : height N ≤ height (2*k) + 1 := (hmono' hk3).trans (height_succ_le (2*k))
  obtain ⟨J, hJdef⟩ : ∃ J, J = ⌊(1 - u) * ((height N:ℝ) - 1)⌋₊ := ⟨_, rfl⟩
  have hh4r : (4:ℝ) ≤ height N := by exact_mod_cast hh4
  have ha0 : 1 ≤ (1 - u) * ((height N:ℝ) - 1) := by
    have : (1/2:ℝ) * 3 ≤ (1 - u) * ((height N:ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hJle : (J:ℝ) ≤ (1 - u) * ((height N:ℝ) - 1) := by
    rw [hJdef]; exact Nat.floor_le (by linarith)
  have hJgt : (1 - u) * ((height N:ℝ) - 1) - 1 < J := by
    rw [hJdef]
    have := Nat.lt_floor_add_one ((1 - u) * ((height N:ℝ) - 1))
    linarith
  have hJ1 : 1 ≤ J := by
    rw [hJdef]; exact Nat.le_floor (by exact_mod_cast ha0)
  have huh : 0 ≤ u * ((height N:ℝ) - 1) := mul_nonneg hu0 (by linarith)
  have hJh : J + 1 ≤ height N := by
    have : (J:ℝ) + 1 ≤ height N := by linarith
    exact_mod_cast this
  have hJ2k : J ≤ height (2*k) := by omega
  have hx : (1/2 - u^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
      theta * (k:ℝ)^2 - (2 * theta * k + theta - J)^2 / (2 * theta) - ((r:ℝ) + 1) * k := by
    have hKr1 : (N:ℝ) - 1 ≤ 2 * (k:ℝ) := by
      have : (N:ℝ) ≤ 2 * (k:ℝ) + 1 := by exact_mod_cast hk3
      linarith
    have hKr2 : 2 * (k:ℝ) ≤ N := by exact_mod_cast hk2
    have hhθ : theta * N - 1 < height N := by
      have := theta_lt_height N
      linarith
    have hJhi : (J:ℝ) ≤ 2 * theta * k := by
      have h2 : (J:ℝ) ≤ height (2*k) := by exact_mod_cast hJ2k
      have h3 := height_le_theta (2*k)
      push_cast at h3
      linarith
    exact share_arith_half (Nat.cast_nonneg r) hθ2 hθ1 hu0 hu1 hη hcoef (by exact_mod_cast hN8)
      hKr1 hKr2 hhθ hJgt hJhi (two_mul_card_sites_le_theta N) hbig
  have hcount := card_units_ge_of_reset (N := N) r hJ1 hJ2k hk2 hx
  have hJh' : J ≤ height N := by omega
  have h1 : u * (height N : ℝ) ≤ ((height N - J : ℕ) : ℝ) := by
    rw [Nat.cast_sub hJh']
    linarith
  calc (3:ℝ)^(u * (height N : ℝ)) ≤ (3:ℝ)^(((height N - J : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = ((3^(height N - J) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := by exact_mod_cast hcount

/-- **The lower count, upper range of shares.**  For `0 ≤ u ≤ 1/2`, `η > 0` and every scale `r`,
for all large `N` at least `3^(u height N)` unit residues modulo `3^height N` have near share
`≥ 1/2 - u² - η`: the lifts of a reset at row `N/2` to depth `(1 - u) height N`.  In exponent form:
at share `s ∈ [1/4, 1/2]` the count is at least `3^(√(1/2 - s) height N)`.  Unconditional. -/
@[blueprint (title := "At least 3^(u height N) unit twists mod 3^height N have near share 1/2 - u^2 - eta, for 0 <= u <= 1/2")]
theorem card_twists_share_ge {u η : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1/2) (hη : 0 < η) (r : ℕ) :
    ∀ᶠ N in atTop, (3:ℝ)^(u * (height N : ℝ)) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - u^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
  have hη' : 0 < min η (1/4) := lt_min hη (by norm_num)
  have hmin : min η (1/4) ≤ 1/4 := min_le_right _ _
  have hcoef : 0 ≤ 1/2 - u^2 - min η (1/4) := by nlinarith
  filter_upwards [card_twists_share_ge_aux hu0 hu1 hη' hcoef r] with N hN
  refine hN.trans ?_
  have hab : 1/2 - u^2 - η ≤ 1/2 - u^2 - min η (1/4) := by
    linarith [min_le_left η (1/4)]
  exact_mod_cast card_share_mono N r hab

/-- The real arithmetic of `card_twists_share_ge_low`: reset row `K ≈ w n`, depth `J ≈ θ K`. -/
private theorem share_arith_low {θ w η n K Jr S r : ℝ} (hr : 0 ≤ r) (hθ : 1/2 < θ) (hθ1 : θ < 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1/2) (hη : 0 < η) (hcoef : 0 ≤ w^2 - η)
    (hn : 8 ≤ n) (hwn : 6 ≤ w*n) (hK1 : w*n - 3 ≤ K) (hK2 : K ≤ w*n - 2)
    (hJlo : θ*K - 1 < Jr) (hJhi : Jr ≤ 2*θ*K)
    (hS : 2*S ≤ θ*n*(n+1)) (hbig : 40 + r ≤ η*θ*n) :
    (w^2 - η) * S ≤ θ*K^2 - (2*θ*K + θ - Jr)^2/(2*θ) - (r+1)*K := by
  have hθ0 : 0 < θ := by linarith
  have hD0 : 0 ≤ 2*θ*K + θ - Jr := by linarith
  have hDle : 2*θ*K + θ - Jr ≤ θ*K + 2 := by linarith
  have hDsq : (2*θ*K + θ - Jr)^2 ≤ (θ*K + 2)^2 := pow_le_pow_left₀ hD0 hDle 2
  have hdiv : (2*θ*K + θ - Jr)^2/(2*θ) ≤ (θ*K + 2)^2/(2*θ) :=
    div_le_div_of_nonneg_right hDsq (by linarith)
  have hexp : (θ*K + 2)^2/(2*θ) = θ*K^2/2 + 2*K + 2/θ := by
    field_simp; ring
  have hinv : 2/θ ≤ 4 := by rw [div_le_iff₀ hθ0]; linarith
  have hK0 : 0 ≤ w*n - 3 := by linarith
  have hKsq : (w*n - 3)^2 ≤ K^2 := pow_le_pow_left₀ hK0 hK1 2
  have hθKsq : θ*(w*n-3)^2 ≤ θ*K^2 := mul_le_mul_of_nonneg_left hKsq hθ0.le
  have hn0 : 0 ≤ n := by linarith
  have hwn2 : w*n ≤ 1/2*n := mul_le_mul_of_nonneg_right hw1 hn0
  have hKn : K ≤ n/2 := by linarith
  have hrK : (r+3)*K ≤ (r+3)*(n/2) := mul_le_mul_of_nonneg_left hKn (by linarith)
  have hcS : (w^2 - η)*S ≤ (w^2 - η)*(θ*n*(n+1)/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have hbig2 : (40 + r)*n ≤ η*θ*n*n := mul_le_mul_of_nonneg_right hbig hn0
  have hwn0 : 0 ≤ w*n := by positivity
  have hθwn : θ*(w*n) ≤ 1*(w*n) := mul_le_mul_of_nonneg_right hθ1.le hwn0
  have hw2 : w^2 ≤ 1/4 := by nlinarith
  have hw2n : w^2*n ≤ 1/4*n := mul_le_mul_of_nonneg_right hw2 hn0
  have hw2n0 : 0 ≤ w^2*n := by positivity
  have hθw2n : θ*(w^2*n) ≤ 1*(w^2*n) := mul_le_mul_of_nonneg_right hθ1.le hw2n0
  have hηθn : 0 ≤ η*θ*n := by positivity
  have hrn : 0 ≤ r*n := mul_nonneg hr hn0
  rw [hexp] at hdiv
  nlinarith

private theorem card_twists_share_ge_low_aux {u η : ℝ} (hu0 : 1/2 ≤ u) (hu1 : u < 1) (hη : 0 < η)
    (hcoef : 0 ≤ (1-u)^2 - η) (r : ℕ) :
    ∀ᶠ N in atTop, (3:ℝ)^(u * (height N : ℝ)) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ ((1-u)^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
  have hθ := theta_pos
  have hθ2 := half_lt_theta
  have hθ1 := theta_lt_one
  have hw : 0 < 1 - u := by linarith
  filter_upwards [eventually_ge_atTop
    (⌈(40 + (r:ℝ)) / (η * theta)⌉₊ + (⌈6 / (1 - u)⌉₊ + 8))] with N hN
  have hN8 : 8 ≤ N := by omega
  have hbig : 40 + (r:ℝ) ≤ η * theta * N := big_of_ge hη hN
  have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hwn : 6 ≤ (1-u) * N := by
    have h1 : 6 / (1 - u) ≤ ⌈6 / (1 - u)⌉₊ := Nat.le_ceil _
    have h2 : ((⌈6 / (1 - u)⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈6 / (1 - u)⌉₊ ≤ N)
    have h3 : 6 / (1-u) ≤ N := h1.trans h2
    rw [div_le_iff₀ hw] at h3
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = ⌊(1 - u) * (N:ℝ)⌋₊ := ⟨_, rfl⟩
  have hFle : (F:ℝ) ≤ (1-u) * N := by rw [hF]; exact Nat.floor_le (by linarith)
  have hFgt : (1-u) * N - 1 < F := by
    rw [hF]
    have := Nat.lt_floor_add_one ((1-u) * (N:ℝ))
    linarith
  have hF6 : 6 ≤ F := by rw [hF]; exact Nat.le_floor (by exact_mod_cast hwn)
  obtain ⟨k, hk⟩ : ∃ k, k = F - 2 := ⟨_, rfl⟩
  have hkr : (k:ℝ) = F - 2 := by
    rw [hk, Nat.cast_sub (by omega)]; norm_num
  have hk4 : 4 ≤ k := by omega
  have hwN2 : (1-u) * (N:ℝ) ≤ 1/2 * N := mul_le_mul_of_nonneg_right (by linarith) hNr
  have hk2 : 2 * k ≤ N := by
    have : 2 * (k:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hJ1 : 1 ≤ height k := by
    have := half_le_height k
    omega
  have hJ2k : height k ≤ height (2*k) := hmono' (by omega)
  have hJlo : theta * k - 1 < height k := by linarith [theta_lt_height k]
  have hθk : 0 ≤ theta * (k:ℝ) := mul_nonneg hθ.le (Nat.cast_nonneg k)
  have hJhi : ((height k : ℕ):ℝ) ≤ 2 * theta * k := by
    have := height_le_theta k
    linarith
  have hx := share_arith_low (Nat.cast_nonneg r) hθ2 hθ1 hw (by linarith) hη hcoef
    (by exact_mod_cast hN8) hwn (by linarith) (by linarith) hJlo hJhi
    (two_mul_card_sites_le_theta N) hbig
  have hcount := card_units_ge_of_reset (N := N) r hJ1 hJ2k hk2 hx
  have hJN : height k ≤ height N := hmono' (by omega)
  have h1 : u * (height N : ℝ) ≤ ((height N - height k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hJN]
    have a1 := theta_lt_height N
    have a2 := height_le_theta k
    have a3 := height_le_theta N
    have a4 : u * (height N : ℝ) ≤ u * (theta * N) :=
      mul_le_mul_of_nonneg_left a3 (by linarith)
    have a5 : theta * (k:ℝ) ≤ theta * ((1-u)*N - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ.le
    nlinarith
  calc (3:ℝ)^(u * (height N : ℝ)) ≤ (3:ℝ)^(((height N - height k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = ((3^(height N - height k) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := by exact_mod_cast hcount

/-- **The lower count, lower range of shares.**  For `1/2 ≤ u < 1`, `η > 0` and every scale `r`,
for all large `N` at least `3^(u height N)` unit residues modulo `3^height N` have near share
`≥ (1 - u)² - η`: the lifts of a reset at row `k ≈ (1 - u) N` to depth `height k`.  In exponent
form: at share `s ≤ 1/4` the count is at least `3^((1 - √s) height N)`.  Unconditional. -/
@[blueprint (title := "At least 3^(u height N) unit twists mod 3^height N have near share (1-u)^2 - eta, for 1/2 <= u < 1")]
theorem card_twists_share_ge_low {u η : ℝ} (hu0 : 1/2 ≤ u) (hu1 : u < 1) (hη : 0 < η) (r : ℕ) :
    ∀ᶠ N in atTop, (3:ℝ)^(u * (height N : ℝ)) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ ((1-u)^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
  have hw2 : 0 < (1-u)^2 := by have : 0 < 1 - u := by linarith
                               positivity
  have hη' : 0 < min η ((1-u)^2) := lt_min hη hw2
  have hcoef : 0 ≤ (1-u)^2 - min η ((1-u)^2) := by linarith [min_le_right η ((1-u)^2)]
  filter_upwards [card_twists_share_ge_low_aux hu0 hu1 hη' hcoef r] with N hN
  refine hN.trans ?_
  have hab : (1-u)^2 - η ≤ (1-u)^2 - min η ((1-u)^2) := by
    linarith [min_le_left η ((1-u)^2)]
  exact_mod_cast card_share_mono N r hab

/-! ### All residues: the multiples of `3^b` -/

theorem lt_theta_log (b : ℕ) : (b:ℝ) < theta * ((Nat.log 2 (3^b) : ℕ) + 1) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 3^b < 2^(Nat.log 2 (3^b) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^b)
  have h2 : (3:ℝ)^b < (2:ℝ)^(Nat.log 2 (3^b) + 1) := by exact_mod_cast h1
  have h4 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  unfold theta
  rw [div_mul_eq_mul_div, lt_div_iff₀ h3]
  linarith

/-- The real arithmetic of `card_twists_share_ge_all`: `a = 1 - v`, `Sm` the sites above the low
region. -/
private theorem share_arith_all {θ a η n S Sm : ℝ} (hθ : 1/2 < θ) (hθ1 : θ < 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hη : 0 < η) (hn : 10 ≤ n) (hS : (n+1)*(θ*n - 2) ≤ 2*S)
    (hSm : 2*Sm ≤ θ*(a*n+8)*(a*n+9)) (hbig : 80 ≤ η*θ*n) :
    (1 - a^2 - η)*S ≤ S - Sm := by
  have hθ0 : 0 < θ := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hc : 0 ≤ a^2 + η := by positivity
  have hcS : (a^2 + η)*((n+1)*(θ*n - 2)) ≤ (a^2 + η)*(2*S) := mul_le_mul_of_nonneg_left hS hc
  have h1 : 80*n ≤ η*θ*n*n := mul_le_mul_of_nonneg_right hbig hn0
  have hηnn : 0 ≤ η*n*n := by positivity
  have h2 : 0 ≤ (θ - 1/2)*(η*n*n) := mul_nonneg (by linarith) hηnn
  have hηn : 0 ≤ η*n := by positivity
  have h3 : 0 ≤ (n - 10)*(η*n) := mul_nonneg (by linarith) hηn
  have h3' : 0 ≤ (n - 10)*η := mul_nonneg (by linarith) hη.le
  have han : a*n ≤ 1*n := mul_le_mul_of_nonneg_right ha1 hn0
  have han0 : 0 ≤ a*n := by positivity
  have h4 : θ*(a*n) ≤ 1*(a*n) := mul_le_mul_of_nonneg_right hθ1.le han0
  have ha2 : a^2 ≤ 1 := by nlinarith
  have h5 : a^2*n ≤ 1*n := mul_le_mul_of_nonneg_right ha2 hn0
  have h6 : 0 ≤ a^2*θ*n := by positivity
  have h7 : 0 ≤ η*θ*n := by positivity
  nlinarith

/-- **All residues.**  For `0 ≤ v ≤ 1`, `η > 0` and every scale `r`, for all large `N` at least
`3^((1 - v) height N)` residues modulo `3^height N` have near share `≥ 2v - v² - η`: the multiples
of `3^b`, `b = ⌊v height N⌋`, which carry the whole low region
(`TwistSpectrum.card_twists_ge_lowRegion`).  In exponent form: at share `s` the count over all
residues is at least `3^(√(1 - s) height N)`, so no bound that does not use the unit condition
improves on that exponent.  Unconditional. -/
@[blueprint (title := "Over all residues mod 3^height N, at least 3^((1-v) height N) have near share 2v - v^2 - eta (multiples of 3^(v height N))")]
theorem card_twists_share_ge_all {v η : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hη : 0 < η) (r : ℕ) :
    ∀ᶠ N in atTop, (3:ℝ)^((1 - v) * (height N : ℝ)) ≤
      (((Finset.range (3^height N)).filter fun c =>
        (2*v - v^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
  have hθ := theta_pos
  have hθ2 := half_lt_theta
  have hθ1 := theta_lt_one
  filter_upwards [eventually_ge_atTop (⌈(80:ℝ) / (η * theta)⌉₊ + 10)] with N hN
  have hN10 : 10 ≤ N := by omega
  have hbig : (80:ℝ) ≤ η * theta * N := big_of_ge hη hN
  have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hhr : (0:ℝ) ≤ height N := Nat.cast_nonneg _
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊v * (height N : ℝ)⌋₊ := ⟨_, rfl⟩
  have hvh : 0 ≤ v * (height N : ℝ) := mul_nonneg hv0 hhr
  have hble : (b:ℝ) ≤ v * height N := by rw [hb]; exact Nat.floor_le hvh
  have hbgt : v * height N - 1 < b := by
    rw [hb]
    have := Nat.lt_floor_add_one (v * (height N : ℝ))
    linarith
  have hvh1 : v * (height N : ℝ) ≤ 1 * height N := mul_le_mul_of_nonneg_right hv1 hhr
  have hbh : b ≤ height N := by
    have : (b:ℝ) ≤ height N := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 2 (3^b) := ⟨_, rfl⟩
  have hm2 : 2^m < 2 * 3^b := by
    have h1 : 2^m ≤ 3^b := by rw [hm]; exact Nat.pow_log_le_self 2 (by positivity)
    have h2 : 0 < 3^b := by positivity
    omega
  have hhigh := card_highRegion_le (N := N) hm2
  have hadd := card_lowRegion_add N b
  have hmθ : (b:ℝ) < theta * ((m:ℝ) + 1) := by rw [hm]; exact lt_theta_log b
  have hE0 : 0 ≤ (1 - v) * (N:ℝ) := mul_nonneg (by linarith) hNr
  have hMr : ((N + 1 - m : ℕ) : ℝ) ≤ (1 - v) * N + 8 := by
    by_cases hmN : m ≤ N + 1
    · rw [Nat.cast_sub hmN]
      push_cast
      by_contra hcon
      push Not at hcon
      have hlt : (m:ℝ) < v * N - 7 := by linarith
      have c1 : theta * (m:ℝ) < theta * (v * N - 7) := mul_lt_mul_of_pos_left hlt hθ
      have c2 : v * (theta * N - 1) ≤ v * (height N : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [theta_lt_height N]) hv0
      nlinarith
    · have h0 : N + 1 - m = 0 := by omega
      rw [h0]
      simp only [Nat.cast_zero]
      linarith
  have hM0 : (0:ℝ) ≤ ((N + 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSm : 2 * ((sites 2 3 (N + 1 - m) Set.univ).card : ℝ) ≤
      theta * ((1 - v) * N + 8) * ((1 - v) * N + 9) := by
    have h1 := two_mul_card_sites_le_theta (N + 1 - m)
    have e1 : theta * ((N + 1 - m : ℕ) : ℝ) ≤ theta * ((1 - v) * N + 8) :=
      mul_le_mul_of_nonneg_left hMr hθ.le
    have e2 : theta * ((N + 1 - m : ℕ) : ℝ) * (((N + 1 - m : ℕ) : ℝ) + 1) ≤
        theta * ((1 - v) * N + 8) * (((1 - v) * N + 8) + 1) :=
      mul_le_mul e1 (by linarith) (by linarith) (mul_nonneg hθ.le (by linarith))
    calc 2 * ((sites 2 3 (N + 1 - m) Set.univ).card : ℝ)
        ≤ theta * ((N + 1 - m : ℕ) : ℝ) * (((N + 1 - m : ℕ) : ℝ) + 1) := h1
      _ ≤ theta * ((1 - v) * N + 8) * (((1 - v) * N + 8) + 1) := e2
      _ = theta * ((1 - v) * N + 8) * ((1 - v) * N + 9) := by ring
  have hlow : (2*v - v^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
      ((lowRegion N b).card : ℝ) := by
    have hadd' : ((lowRegion N b).card : ℝ) +
        (((sites 2 3 N Set.univ).filter fun p => b < p.2).card : ℝ) =
          ((sites 2 3 N Set.univ).card : ℝ) := by exact_mod_cast hadd
    have hhigh' : (((sites 2 3 N Set.univ).filter fun p => b < p.2).card : ℝ) ≤
        ((sites 2 3 (N + 1 - m) Set.univ).card : ℝ) := by exact_mod_cast hhigh
    have hA := share_arith_all hθ2 hθ1 (a := 1 - v) (by linarith) (by linarith) hη
      (by exact_mod_cast hN10) (theta_le_two_mul_card_sites N) hSm hbig
    have e : 2*v - v^2 - η = 1 - (1-v)^2 - η := by ring
    rw [e]
    linarith
  have hcount := card_twists_ge_lowRegion (N := N) (r := r) hbh
  have hsub : ((Finset.range (3^height N)).filter fun c =>
      (lowRegion N b).card ≤ (nearSites c N r).card).card ≤
      ((Finset.range (3^height N)).filter fun c =>
        (2*v - v^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card := by
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, hlow.trans ?_⟩
    exact_mod_cast hc.2
  have h1 : (1 - v) * (height N : ℝ) ≤ ((height N - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbh]
    linarith
  calc (3:ℝ)^((1 - v) * (height N : ℝ)) ≤ (3:ℝ)^(((height N - b : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = ((3^(height N - b) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := by exact_mod_cast hcount.trans hsub

/-! ### A constraint on `SetHalfAtom` -/

/-- **In `SetHalfAtom` the margin `δ` is at most `η²`.**  If, for some `0 < η < 1/2`, a margin `δ`
and a scale `r`, the unit residues with near share `≥ 1/2 - δ` number at most `3^(η height N)` for
all large `N`, then `δ ≤ η²`: the reset family of `card_twists_share_ge` has `3^(u height N)`
members at share `1/2 - u² - η'`. -/
theorem setHalfAtom_delta_le {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1/2) {r : ℕ}
    (h : ∀ᶠ N in atTop, (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) ≤ (3:ℝ)^(η * (height N : ℝ))) :
    δ ≤ η^2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu_gt, hu_half, hu_sq⟩ : ∃ u : ℝ, η < u ∧ u ≤ 1/2 ∧ u^2 < δ := by
    by_cases hδ : 1/4 < δ
    · exact ⟨1/2, hη1, le_refl _, by norm_num; linarith⟩
    · push Not at hδ
      have ht : 0 < (δ - η^2)/2 := by linarith
      have hη2 : 0 ≤ η^2 := by positivity
      refine ⟨min (1/2) (η + (δ - η^2)/2), lt_min hη1 (by linarith), min_le_left _ _, ?_⟩
      have hle : min (1/2) (η + (δ - η^2)/2) ≤ η + (δ - η^2)/2 := min_le_right _ _
      have hpos : 0 < min (1/2) (η + (δ - η^2)/2) := lt_min (by norm_num) (by linarith)
      have h2 : (min (1/2) (η + (δ - η^2)/2))^2 ≤ (η + (δ - η^2)/2)^2 :=
        pow_le_pow_left₀ hpos.le hle 2
      have h3 : 0 < (δ - η^2)/2 * (2 - 2*η - (δ - η^2)/2) := mul_pos ht (by linarith)
      nlinarith
  have hη' : 0 < (δ - u^2)/2 := by linarith
  have hA := card_twists_share_ge (hη.trans hu_gt).le hu_half hη' r
  have hheight : ∀ᶠ N in atTop, 1 ≤ height N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have := half_le_height N
    omega
  obtain ⟨N, hN1, hN2, hN3⟩ := (hA.and (h.and hheight)).exists
  have hab : 1/2 - δ ≤ 1/2 - u^2 - (δ - u^2)/2 := by linarith
  have hmono : (((Finset.range (3^height N)).filter fun c =>
      c % 3 ≠ 0 ∧ (1/2 - u^2 - (δ - u^2)/2) * ((sites 2 3 N Set.univ).card : ℝ) ≤
        ((nearSites c N r).card : ℝ)).card : ℝ) ≤
      (((Finset.range (3^height N)).filter fun c =>
        c % 3 ≠ 0 ∧ (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card : ℝ) := by
    exact_mod_cast card_share_mono N r hab
  have hh1 : (1:ℝ) ≤ height N := by exact_mod_cast hN3
  have hlt : (3:ℝ)^(η * (height N : ℝ)) < (3:ℝ)^(u * (height N : ℝ)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    nlinarith
  linarith

end NormalNumbers.ConjecturePoolDigits.TwistCountLower
