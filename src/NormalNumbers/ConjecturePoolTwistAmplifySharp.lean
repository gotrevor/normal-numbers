/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplify

/-!
# The sharp amplification constant `1/(2 - β)`

Companion to `docs/conjecture-pool/strips.md`, E7.4 ("The amplification, optimized").
`TwistAmplify.exists_twist_of_nat_atom` cuts each reset at `N = 2k` and gets `1/2 + ε/8`.  Cutting at
`N = k + T` with `k : T ≈ u : v` gives the share `(2uv + βv²)/(u+v)²` (zero zone `θkT`, copy of the
integer twist `βθT²/2`, triangle `θ(k+T)²/2`), whose supremum over `u/v` is `1/(2 - β)`, attained at
`u/v = 1 - β`.

* `exists_twist_of_nat_atom_shape`: for every shape `(u, v)`, an integer twist `q`, `3 ∤ q`, with near
  share `> β` at every scale along cutoffs gives a unit twist with near share
  `> (2uv + βv²)/(u+v)² - δ` at every scale along cutoffs.
* `exists_twist_of_nat_atom_sharp`: **the same with `1/(2 - β) - δ`**, for `0 ≤ β ≤ 1`.

As `TwistShift` records, the reset twist's history (rows `< k`) is dropped here; the constant is a
lower bound for `α*`, the best atom over all twists.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistAmplifySharp

open TwistReset TwistZones TwistAmplify Filter

/-! ### Heights -/

theorem hadd' (s t : ℕ) : height s + height t ≤ height (s+t) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity)) (Nat.pow_log_le_self 3 (by positivity))

theorem hmono' : Monotone height :=
  fun _ _ h => Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h)

theorem hsub' (s t : ℕ) : height (s+t) ≤ height s + height t + 1 := by
  have h1 : 2^s < 3^(height s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^s)
  have h2 : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
  have h3 : 2^(s+t) < 3^(height s + height t + 2) := by
    calc 2^(s+t) = 2^s * 2^t := pow_add 2 s t
      _ ≤ 3^(height s + 1) * 2^t := Nat.mul_le_mul_right _ h1.le
      _ < 3^(height s + 1) * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 3^(height s + height t + 2) := by ring
  have h4 : height (s+t) < height s + height t + 2 := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

theorem height_one' : height 1 = 0 := by
  show Nat.log 3 (2^1) = 0
  exact Nat.log_of_lt (by norm_num)

theorem mul_height_le (m L : ℕ) : m * height L ≤ height (m * L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (hadd' _ _)

theorem height_mul_le (m M : ℕ) : height (m * M) ≤ m * height M + m := by
  induction m with
  | zero => simp [height_zero]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have := hsub' (m * M) M
    omega

theorem height_succ_le (L : ℕ) : height (L+1) ≤ height L + 1 := by
  have := hsub' L 1
  rw [height_one'] at this
  omega

/-! ### The share arithmetic -/

theorem sharp_arith {u v β δ C x y Z nq ST SN : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hC : 0 ≤ C) (hy1 : 1 ≤ y) (hyx : y ≤ x) (hCy : C ≤ u * y)
    (hbig : 8 * (2*u*v + β*v^2) + 2*v*C + β*v + β + 1 ≤ δ * (u+v)^2 * y)
    (hZ : v * x * (u * y - C) ≤ Z) (hST : (v*x + 1) * (v*y - 1) ≤ 2 * ST)
    (hSN : 2 * SN ≤ ((u+v)*(x+1) + 1) * ((u+v)*(y+2))) (hSN0 : 0 ≤ SN)
    (hnq : β * ST < nq) :
    ((2*u*v + β*v^2) / (u+v)^2 - δ) * SN < Z + nq := by
  have hW : 0 < u + v := by linarith
  have hW2 : 0 < (u+v)^2 := pow_pos hW 2
  have hx1 : 1 ≤ x := le_trans hy1 hyx
  have hA : 0 ≤ 2*u*v + β*v^2 := by
    have huv : 0 ≤ u*v := mul_nonneg (by linarith) (by linarith)
    have hbv : 0 ≤ β*v^2 := mul_nonneg hβ (sq_nonneg v)
    linarith
  have hvy : 0 ≤ v*y - 1 := by nlinarith
  have hvx : 0 ≤ v*x + 1 := by nlinarith
  have hST0 : 0 ≤ ST := by nlinarith [mul_nonneg hvx hvy]
  have hZ0 : 0 ≤ v * x * (u * y - C) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hnq0 : 0 ≤ β * ST := mul_nonneg hβ hST0
  have hβST : β * ((v*x + 1) * (v*y - 1)) ≤ 2 * (β * ST) := by
    have := mul_le_mul_of_nonneg_left hST hβ
    linarith
  -- `2 SN ≤ W² (x+2)(y+2)`
  have hSN' : 2 * SN ≤ (u+v)^2 * ((x+2)*(y+2)) := by
    have h1 : (u+v)*(x+1) + 1 ≤ (u+v)*(x+2) := by linarith
    have h2 : 0 ≤ (u+v)*(y+2) := mul_nonneg hW.le (by linarith)
    calc 2 * SN ≤ ((u+v)*(x+1) + 1) * ((u+v)*(y+2)) := hSN
      _ ≤ (u+v)*(x+2) * ((u+v)*(y+2)) := mul_le_mul_of_nonneg_right h1 h2
      _ = (u+v)^2 * ((x+2)*(y+2)) := by ring
  -- the polynomial inequality
  have hD0 : 0 ≤ δ * (u+v)^2 := mul_nonneg hδ.le hW2.le
  have key : (2*u*v + β*v^2 - δ*(u+v)^2) * ((x+2)*(y+2)) ≤
      2 * (v * x * (u * y - C)) + β * ((v*x + 1) * (v*y - 1)) := by
    have h1 : (8 * (2*u*v + β*v^2) + 2*v*C + β*v + β + 1) * x ≤ δ * (u+v)^2 * y * x :=
      mul_le_mul_of_nonneg_right hbig (by linarith)
    have h2 : (2*u*v + β*v^2) * y ≤ (2*u*v + β*v^2) * x := mul_le_mul_of_nonneg_left hyx hA
    have h3 : (2*u*v + β*v^2) ≤ (2*u*v + β*v^2) * x := le_mul_of_one_le_right hA hx1
    have h4 : 0 ≤ β * v * y := mul_nonneg (mul_nonneg hβ (by linarith)) (by linarith)
    have h5 : 0 ≤ δ * (u+v)^2 * x := mul_nonneg hD0 (by linarith)
    have h6 : 0 ≤ δ * (u+v)^2 * y := mul_nonneg hD0 (by linarith)
    have h7 : β ≤ β * x := le_mul_of_one_le_right hβ hx1
    linarith
  have hgW : ((2*u*v + β*v^2) / (u+v)^2 - δ) * (u+v)^2 = 2*u*v + β*v^2 - δ*(u+v)^2 := by
    rw [sub_mul, div_mul_cancel₀ _ hW2.ne']
  rcases le_or_gt ((2*u*v + β*v^2) / (u+v)^2 - δ) 0 with hg | hg
  · have : ((2*u*v + β*v^2) / (u+v)^2 - δ) * SN ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg hSN0
    linarith
  · have h1 : ((2*u*v + β*v^2) / (u+v)^2 - δ) * (2 * SN) ≤
        ((2*u*v + β*v^2) / (u+v)^2 - δ) * ((u+v)^2 * ((x+2)*(y+2))) :=
      mul_le_mul_of_nonneg_left hSN' hg.le
    have h2 : ((2*u*v + β*v^2) / (u+v)^2 - δ) * ((u+v)^2 * ((x+2)*(y+2))) =
        (2*u*v + β*v^2 - δ*(u+v)^2) * ((x+2)*(y+2)) := by
      rw [← mul_assoc, hgW]
    linarith

/-! ### One reset step with a prescribed shape -/

theorem cast_sub_ge (a b : ℕ) : (a:ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a:ℝ) ≤ b := by exact_mod_cast h
    linarith

/-- One reset step cut at shape `k : T ≈ u : v`.  Public since lap 12 (used by
`TwistGeneric` for the density step of the Baire argument); statement unchanged. -/
theorem reset_step_shape {q : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      β * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ))
    {r : ℕ} (hr : 1 ≤ r) (k₀ c₀ B₀ : ℕ) (h₀ : c₀ * 2^k₀ ≡ q [MOD 3^B₀]) :
    ∃ k T c, B₀ < height (k+T) ∧ c ≡ c₀ [MOD 3^B₀] ∧ c * 2^k ≡ q [MOD 3^height (k+T)] ∧
      c < 3^height (k+T) ∧
      ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ) * ((sites 2 3 (k+T) Set.univ).card : ℝ) <
        ((nearSites c (k+T) r).card : ℝ) := by
  -- the period of 2 modulo `3^B₀`
  obtain ⟨P, hPdef⟩ : ∃ P, P = Nat.totient (3^B₀) := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; exact Nat.totient_pos.mpr (by positivity)
  have h2P : 2^P ≡ 1 [MOD 3^B₀] := by
    rw [hPdef]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right B₀ (by norm_num))
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = P + 1 + q + r := ⟨_, rfl⟩
  have hur : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hvr : (1:ℝ) ≤ v := by exact_mod_cast hv
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * (2*(u:ℝ)*v + β*(v:ℝ)^2) + 2*(v:ℝ)*C + β*v + β + 1 :=
    ⟨_, rfl⟩
  have hDpos : 0 < δ * ((u:ℝ)+v)^2 := by positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = ⌈K / (δ * ((u:ℝ)+v)^2)⌉₊ + C + k₀ + B₀ + 1 := ⟨_, rfl⟩
  have hΛK : ∀ y : ℝ, (Λ:ℝ) ≤ y → K ≤ δ * ((u:ℝ)+v)^2 * y := by
    intro y hy
    have h1 : K / (δ * ((u:ℝ)+v)^2) ≤ (⌈K / (δ * ((u:ℝ)+v)^2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ⌈K / (δ * ((u:ℝ)+v)^2)⌉₊ ≤ Λ := by omega
    have h2 : (⌈K / (δ * ((u:ℝ)+v)^2)⌉₊ : ℝ) ≤ Λ := by exact_mod_cast h2'
    have h3 : K / (δ * ((u:ℝ)+v)^2) ≤ y := h1.trans (h2.trans hy)
    rw [div_le_iff₀ hDpos] at h3
    linarith
  -- a cutoff `T` of the `q`-triangle, far out
  obtain ⟨T, hT, hTnear⟩ := (frequently_atTop.mp (hfreq r hr)) (v * (2*Λ + 2))
  obtain ⟨L, hLdef⟩ : ∃ L, L = T / v := ⟨_, rfl⟩
  have hTL : v * L ≤ T := by rw [hLdef]; exact Nat.mul_div_le T v
  have hTL' : T < v * (L + 1) := by
    have h1 := Nat.div_add_mod T v
    have h2 : T % v < v := Nat.mod_lt _ (by omega)
    rw [← hLdef] at h1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hL : 2*Λ + 2 ≤ L := by
    rw [hLdef]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm (2*Λ+2) v]; exact hT)
  have hLT : L ≤ T := le_trans (Nat.le_mul_of_pos_left L (by omega)) hTL
  have hhL : Λ ≤ height L := le_trans (by omega) (half_le_height L)
  -- the reset row `k ≈ u L`, congruent to `k₀` modulo the period
  have hk₀ : k₀ ≤ u * L := le_trans (by omega) (Nat.le_mul_of_pos_left L (by omega))
  obtain ⟨m, hm⟩ : ∃ m, m = (u * L - k₀) / P := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₀ + P * m := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (u * L - k₀) P
  have hmod' : (u * L - k₀) % P < P := Nat.mod_lt _ hP
  rw [← hm] at hdm
  have hk1 : k ≤ u * L := by omega
  have hk2 : u * L < k + P := by omega
  have h2k : 2^k ≡ 2^k₀ [MOD 3^B₀] := by
    have h := (h2P.pow m).mul_left (2^k₀)
    rw [one_pow, mul_one] at h
    rw [hk, pow_add, pow_mul]
    exact h
  -- heights
  have hTv : v * height L ≤ height T :=
    (mul_height_le v L).trans (hmono' hTL)
  have hku : u * height L ≤ height k + P + 1 := by
    have h1 := mul_height_le u L
    have h2 : height (u * L) ≤ height (k + P) := hmono' hk2.le
    have h3 := hsub' k P
    have h4 := height_le P
    omega
  have hNh : height (k+T) ≤ (u+v) * (height L + 2) := by
    have h1 : k + T ≤ (u+v) * (L+1) := by
      have : u * L ≤ u * (L+1) := Nat.mul_le_mul_left u (by omega)
      rw [Nat.add_mul]
      omega
    have h2 := height_mul_le (u+v) (L+1)
    have h3 := height_succ_le L
    have h4 : height (k+T) ≤ height ((u+v) * (L+1)) := hmono' h1
    have h5 : (u+v) * height (L+1) ≤ (u+v) * (height L + 1) := Nat.mul_le_mul_left _ h3
    rw [Nat.mul_add] at h5 ⊢
    omega
  have hB : B₀ < height (k+T) := by
    have h1 : height T ≤ height (k+T) := hmono' (by omega)
    have h2 : height L ≤ height T := hmono' hLT
    omega
  -- the twist: `c ≡ q * 2^(-k)` modulo `3^height (k+T)`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Nat.totient (3^height (k+T)) := ⟨_, rfl⟩
  have hφpos : 0 < φ := by rw [hφ]; exact Nat.totient_pos.mpr (by positivity)
  have h2φ : 2^φ ≡ 1 [MOD 3^height (k+T)] := by
    rw [hφ]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨c, hcdef⟩ : ∃ c, c = (q * (2^(φ-1))^k) % 3^height (k+T) := ⟨_, rfl⟩
  have hclt : c < 3^height (k+T) := by rw [hcdef]; exact Nat.mod_lt _ (by positivity)
  have hc : c * 2^k ≡ q [MOD 3^height (k+T)] := by
    have h1 : c ≡ q * (2^(φ-1))^k [MOD 3^height (k+T)] := by
      rw [hcdef]; exact Nat.mod_modEq _ _
    have h2 := h1.mul_right (2^k)
    have e : q * (2^(φ-1))^k * 2^k = q * (2^φ)^k := by
      rw [mul_assoc, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hφpos]
    rw [e] at h2
    have h3 := (h2φ.pow k).mul_left q
    rw [one_pow, mul_one] at h3
    exact h2.trans h3
  have hcc : c ≡ c₀ [MOD 3^B₀] := by
    have h1 : c * 2^k ≡ q [MOD 3^B₀] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hB.le) hc
    have h2 : c₀ * 2^k ≡ q [MOD 3^B₀] := (h2k.mul_left c₀).trans h₀
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow B₀ k (by norm_num : Nat.Coprime 3 2)) (h1.trans h2.symm)
  -- the count
  have hq3 : q ≤ 3^q := (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hamp := amplify_near (M := q) hr hq3 hc
  have hS1 := le_two_mul_card_sites T
  have hS2 := two_mul_card_sites_le (k+T)
  -- the zone, in naturals
  have hCL : C ≤ u * height L := by
    have : height L ≤ u * height L := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hZn : v * L * (u * height L - C) ≤ T * (height k - (q + r)) := by
    apply Nat.mul_le_mul hTL
    omega
  -- to the reals
  have hZr : (v:ℝ) * L * ((u:ℝ) * height L - C) ≤ ((T * (height k - (q + r)) : ℕ) : ℝ) := by
    have h : ((v * L * (u * height L - C) : ℕ) : ℝ) ≤ ((T * (height k - (q + r)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hZn
    have e : ((v * L * (u * height L - C) : ℕ) : ℝ) = (v:ℝ) * L * ((u:ℝ) * height L - C) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hCL, Nat.cast_mul]
    rw [e] at h
    exact h
  have hST : ((v:ℝ) * L + 1) * ((v:ℝ) * height L - 1) ≤
      2 * ((sites 2 3 T Set.univ).card : ℝ) := by
    have h : ((T:ℝ) + 1) * (height T : ℝ) ≤ 2 * ((sites 2 3 T Set.univ).card : ℝ) + ((T:ℝ) + 1) := by
      exact_mod_cast hS1
    have hT1 : (v:ℝ) * L ≤ T := by exact_mod_cast hTL
    have hT2 : (v:ℝ) * height L ≤ height T := by exact_mod_cast hTv
    have hy1 : (1:ℝ) ≤ (v:ℝ) * height L := by
      have : 1 ≤ v * height L := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      exact_mod_cast this
    have hprod : ((v:ℝ) * L + 1) * ((v:ℝ) * height L - 1) ≤ ((T:ℝ) + 1) * ((height T : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hSN : 2 * ((sites 2 3 (k+T) Set.univ).card : ℝ) ≤
      (((u:ℝ)+v) * ((L:ℝ)+1) + 1) * (((u:ℝ)+v) * ((height L : ℝ) + 2)) := by
    have h1 : k + T + 1 ≤ (u+v) * (L+1) + 1 := by
      have : u * L ≤ u * (L+1) := Nat.mul_le_mul_left u (by omega)
      rw [Nat.add_mul]
      omega
    have h : 2 * (sites 2 3 (k+T) Set.univ).card ≤ ((u+v) * (L+1) + 1) * ((u+v) * (height L + 2)) :=
      hS2.trans (Nat.mul_le_mul h1 hNh)
    exact_mod_cast h
  have hampr : ((T * (height k - (q + r)) : ℕ) : ℝ) + ((nearSites q T r).card : ℝ) ≤
      ((nearSites c (k+T) r).card : ℝ) := by exact_mod_cast hamp
  have hy1 : (1:ℝ) ≤ height L := by exact_mod_cast (le_trans (by omega) hhL : 1 ≤ height L)
  have hyx : (height L : ℝ) ≤ L := by exact_mod_cast height_le L
  have hCy : (C:ℝ) ≤ u * height L := by exact_mod_cast hCL
  have hbig : 8 * (2*(u:ℝ)*v + β*(v:ℝ)^2) + 2*(v:ℝ)*C + β*v + β + 1 ≤
      δ * ((u:ℝ)+v)^2 * height L := by
    rw [← hK]
    exact hΛK _ (by exact_mod_cast hhL)
  have key := sharp_arith hur hvr hβ hδ (Nat.cast_nonneg C) hy1 hyx hCy hbig hZr hST hSN
    (Nat.cast_nonneg _) hTnear
  exact ⟨k, T, c, hB, hcc, hc, hclt, lt_of_lt_of_le key hampr⟩

/-! ### Nested resets -/

theorem exists_seq' {α : Type*} (G : α → Prop) (R : ℕ → α → α → Prop) (a₀ : α) (h₀ : G a₀)
    (hstep : ∀ i a, G a → ∃ b, G b ∧ R i a b) :
    ∃ f : ℕ → α, ∀ i, G (f i) ∧ R i (f i) (f (i+1)) := by
  classical
  let F : ℕ → {a // G a} := fun n => Nat.rec (motive := fun _ => {a // G a}) ⟨a₀, h₀⟩
    (fun i s => ⟨Classical.choose (hstep i s.1 s.2), (Classical.choose_spec (hstep i s.1 s.2)).1⟩) n
  exact ⟨fun n => (F n).1,
    fun i => ⟨(F i).2, (Classical.choose_spec (hstep i (F i).1 (F i).2)).2⟩⟩

private abbrev Good' (q : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  s.2.2 * 2^s.1 ≡ q [MOD 3^height (s.1 + s.2.1)]

private abbrev Next' (g : ℝ) (i : ℕ) (a b : ℕ × ℕ × ℕ) : Prop :=
  height (a.1 + a.2.1) < height (b.1 + b.2.1) ∧
  b.2.2 ≡ a.2.2 [MOD 3^height (a.1 + a.2.1)] ∧
  b.2.2 < 3^height (b.1 + b.2.1) ∧
  g * ((sites 2 3 (b.1 + b.2.1) Set.univ).card : ℝ) <
    ((nearSites b.2.2 (b.1 + b.2.1) (i+1)).card : ℝ)

theorem digit_congr' {a b m p : ℕ} (h : a ≡ b [MOD 3^m]) (hp : p < m) :
    a / 3^p % 3 = b / 3^p % 3 := by
  have h' : a % (3^p * 3) = b % (3^p * 3) := by
    have h1 : a ≡ b [MOD 3^(p+1)] := Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_of_lt hp)) h
    rw [pow_succ] at h1
    exact h1
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h']

/-- **Amplification with a prescribed shape** (E7.4).  If the integer twist `q`, prime to 3, has
near share `> β` at every scale along cutoffs, then for every `u, v ≥ 1` and `δ > 0` some unit twist
has near share `> (2uv + βv²)/(u+v)² - δ` at every scale along cutoffs. -/
theorem exists_twist_of_nat_atom_shape {q : ℕ} (hq : ¬ 3 ∣ q) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      β * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  classical
  have hG0 : Good' q (0, 0, 0) := by
    show 0 * 2^0 ≡ q [MOD 3^height (0 + 0)]
    simp [height, Nat.ModEq, Nat.mod_one]
  obtain ⟨f, hf⟩ := exists_seq' (Good' q)
    (Next' ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ)) (0, 0, 0) hG0 (by
    rintro i ⟨k₀, T₀, c₀⟩ hG
    obtain ⟨k, T, c, h1, h2, h3, h4, h5⟩ :=
      reset_step_shape hβ hδ hu hv hfreq (r := i+1) (by omega) k₀ c₀ (height (k₀ + T₀)) hG
    exact ⟨(k, T, c), h3, h1, h2, h4, h5⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (f i).1 + (f i).2.1 :=
    ⟨fun i => (f i).1 + (f i).2.1, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ i, K i = (f i).1 := ⟨fun i => (f i).1, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (f i).2.2 := ⟨fun i => (f i).2.2, fun _ => rfl⟩
  have hgood : ∀ i, c i * 2^(K i) ≡ q [MOD 3^height (N i)] := by
    intro i; rw [hc, hK, hN]; exact (hf i).1
  have hgrow : ∀ i, height (N i) < height (N (i+1)) := by
    intro i; rw [hN, hN]; exact (hf i).2.1
  have hnest1 : ∀ i, c (i+1) ≡ c i [MOD 3^height (N i)] := by
    intro i; rw [hc, hc, hN]; exact (hf i).2.2.1
  have hlt : ∀ i, c (i+1) < 3^height (N (i+1)) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.1
  have hcount : ∀ i, ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ) *
      ((sites 2 3 (N (i+1)) Set.univ).card : ℝ) <
      ((nearSites (c (i+1)) (N (i+1)) (i+1)).card : ℝ) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.2
  have hBmono : Monotone fun i => height (N i) :=
    monotone_nat_of_le_succ fun i => (hgrow i).le
  have hBge : ∀ i, i ≤ height (N i) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hgrow i; omega
  have hnest : ∀ i j, i ≤ j → c j ≡ c i [MOD 3^height (N i)] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hBmono hij)) (hnest1 j)).trans ih
  have hval : ∀ i, 1 ≤ i →
      digitsVal (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (height (N i)) = c i := by
    intro i hi
    have h := digitsVal_eq_mod
      (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) (c i) (height (N i)) (by
        intro p hp
        show c (p+1) / 3^p % 3 = c i / 3^p % 3
        rcases le_total (p+1) i with hle | hle
        · exact (digit_congr' (hnest (p+1) i hle)
            (lt_of_lt_of_le (Nat.lt_succ_self p) (hBge (p+1)))).symm
        · exact digit_congr' (hnest i (p+1) hle) hp)
    rw [h]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact Nat.mod_eq_of_lt (hlt i')
  refine ⟨fun p => ⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro h0
    have hv0 : c (0+1) / 3^0 % 3 = 0 := congrArg Fin.val h0
    rw [pow_zero, Nat.div_one] at hv0
    have h3 : 3 ∣ c 1 := Nat.dvd_of_mod_eq_zero hv0
    have hB1 : 1 ≤ height (N 1) := hBge 1
    have hm : c 1 * 2^(K 1) ≡ q [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) (hgood 1)
    exact hq ((hm.dvd_iff (dvd_refl 3)).mp (Dvd.dvd.mul_right h3 _))
  · intro r hr
    rw [frequently_atTop]
    intro a
    refine ⟨N (a + r + 1), ?_, ?_⟩
    · have h1 := hBge (a + r + 1)
      have h2 := height_le (N (a + r + 1))
      omega
    · rw [hval (a + r + 1) (by omega)]
      have h1 := hcount (a + r)
      have h2 := Finset.card_le_card
        (nearSites_anti (c (a + r + 1)) (N (a + r + 1)) (show r ≤ a + r + 1 by omega))
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)

/-! ### The sharp constant -/

/-- The shape `u : v ≈ (1 - β) : 1` is within `4/v` of the supremum `1/(2 - β)`. -/
theorem shape_near_sharp {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {v : ℕ} (hv : 1 ≤ v) :
    1 / (2 - β) - 4 / (v:ℝ) ≤
      (2*((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ)*v + β*(v:ℝ)^2) / (((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ) + v)^2 := by
  set u : ℝ := ((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ) with hu
  have hvr : (1:ℝ) ≤ v := by exact_mod_cast hv
  have h0 : 0 ≤ (1-β)*v := mul_nonneg (by linarith) (by linarith)
  have hc1 : (1-β)*v ≤ (⌈(1-β)*v⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈(1-β)*v⌉₊ : ℝ) < (1-β)*v + 1 := Nat.ceil_lt_add_one h0
  have hu' : u = (⌈(1-β)*v⌉₊ : ℝ) + 1 := by rw [hu, Nat.cast_add, Nat.cast_one]
  have he1 : 0 ≤ u - (1-β)*v := by linarith
  have he2 : u - (1-β)*v ≤ 2 := by linarith
  have hu0 : 1 ≤ u := by linarith
  have h2b : 0 < 2 - β := by linarith
  have hW : 0 < u + v := by linarith
  have h2b' : 2 - β ≠ 0 := ne_of_gt h2b
  have hW' : u + v ≠ 0 := ne_of_gt hW
  have hid : 1 / (2 - β) - (2*u*v + β*(v:ℝ)^2) / (u + v)^2 =
      (u - (1-β)*v)^2 / ((2 - β) * (u+v)^2) := by
    field_simp
    ring
  have hden : (v:ℝ) ≤ (2 - β) * (u+v)^2 := by
    have h2 : (v:ℝ) ≤ (u+v)^2 := by nlinarith
    have h3 : (u+v)^2 ≤ (2-β)*(u+v)^2 := by nlinarith [sq_nonneg (u+v)]
    linarith
  have hnum : (u - (1-β)*v)^2 ≤ 4 := by nlinarith
  have hpos1 : 0 < (2 - β) * (u+v)^2 := mul_pos h2b (pow_pos hW 2)
  have hpos2 : (0:ℝ) < v := by linarith
  have hfrac : (u - (1-β)*v)^2 / ((2 - β) * (u+v)^2) ≤ 4 / (v:ℝ) := by
    rw [div_le_div_iff₀ hpos1 hpos2]
    exact mul_le_mul hnum hden (by linarith) (by norm_num)
  linarith

/-- **The sharp amplification** (E7.4, `α* ≥ 1/(2 - β)`).  If the integer twist `q`, prime to 3, has
near share `> β` at every scale along cutoffs, `0 ≤ β ≤ 1`, then for every `δ > 0` some unit twist
has near share `> 1/(2 - β) - δ` at every scale along cutoffs. -/
@[blueprint (title := "Sharp amplification: an integer-twist atom β gives a twist with atom 1/(2-β)")]
theorem exists_twist_of_nat_atom_sharp {q : ℕ} (hq : ¬ 3 ∣ q) {β δ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      β * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (1 / (2 - β) - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ, v = ⌈8 / δ⌉₊ + 1 := ⟨_, rfl⟩
  have hv : 1 ≤ v := by omega
  have hv8 : 8 / δ ≤ (v:ℝ) := by
    have h1 := Nat.le_ceil (8 / δ)
    have h2 : ((⌈8 / δ⌉₊ + 1 : ℕ) : ℝ) = (⌈8 / δ⌉₊ : ℝ) + 1 := by push_cast; ring
    rw [hvdef, h2]
    linarith
  have h4v : 4 / (v:ℝ) ≤ δ / 2 := by
    have hvpos : (0:ℝ) < v := by exact_mod_cast hv
    rw [div_le_iff₀ hvpos]
    have : 8 ≤ δ * v := by rwa [div_le_iff₀ hδ, mul_comm] at hv8
    linarith
  have hshape := shape_near_sharp hβ0 hβ1 hv
  obtain ⟨d, hd0, hd⟩ := exists_twist_of_nat_atom_shape hq hβ0 (half_pos hδ)
    (u := ⌈(1-β)*v⌉₊ + 1) (by omega) hv hfreq
  refine ⟨d, hd0, fun r hr => (hd r hr).mono fun N hN => ?_⟩
  have hS : (0:ℝ) ≤ ((sites 2 3 N Set.univ).card : ℝ) := Nat.cast_nonneg _
  have hle : 1 / (2 - β) - δ ≤
      (2*((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ)*v + β*(v:ℝ)^2) / (((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ) + v)^2 - δ/2 := by
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hS) hN

end NormalNumbers.ConjecturePoolDigits.TwistAmplifySharp
