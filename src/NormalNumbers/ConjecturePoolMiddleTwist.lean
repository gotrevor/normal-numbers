/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTopRuns

/-!
# Middle-run decay is not uniform over 3-adic twists (difficulty check for `MiddleZeroRuns`)

`MiddleZeroRuns` (`ConjecturePoolTopRuns.lean`) is the open content of `TwistZeroRuns 1` after
the runs near both ends of the row are removed by linear forms in logarithms.  Its sibling for
3-adic twists `c·2^n` is false: a twist designed with
`c·2^K ≡ 3^σ + 3^h (mod 3^(height N))`, `K = N/2`, `h = height K - 1`, carries in rows `K + t`
a zero zone on the digits `σ + log₃ 2^t … h - 1`, capped by a nonzero digit at `h`, deep below
the top of the row and far above its bottom.  Its share of the triangle stays bounded below.

So a proof of `MiddleZeroRuns` cannot be uniform over twists: it must use, in the middle of the
row, that `2^n` is an integer.  The known exceptional twists (resets) put their zones at
the top of the row, where the archimedean cut removes them for `c = 1`; this one does not.
Numerics: `probes/middle_runs_probe.py` (N = 3000: middle share `≈ 0.94×` random for `c = 1`,
`≈ 28×` random at `r = 5` for this twist).

* `not_twistMiddleUniform`: the uniform-over-twists middle statement is false.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter Topology

/-- Zero-run middle sites of a twist (represented by a natural number `c`): the `r` digits below
`j` of `c·2^n` are `0`, the residue below `j` is `≥ 3^σ` (the run starts at or above `σ`), and
some digit at a position `i ∈ [j, height n - τ)` is nonzero (the run ends `τ` below the top). -/
noncomputable def twistMiddleSites (c N r σ τ : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p =>
    3^r * ((c * 2^p.1) % 3^p.2) < 3^p.2 ∧ 3^σ ≤ (c * 2^p.1) % 3^p.2 ∧
      ∃ i ∈ Finset.Ico p.2 (Nat.log 3 (2^p.1) - τ), 3^i ≤ (c * 2^p.1) % 3^(i+1)

/-- The twist-uniform sibling of `MiddleZeroRuns` (zero runs, cuts `logCut 2`, `logCut 1`). -/
def TwistMiddleUniform : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ r : ℕ, ∀ᶠ N in atTop, ∀ c : ℕ,
    ((twistMiddleSites c N r (logCut 2 N) (logCut 1 N)).card : ℚ) ≤
      ε * (sites 2 3 N Set.univ).card

theorem eventually_logCut_le (k : ℕ) : ∀ᶠ N : ℕ in atTop, 1000 * logCut k N ≤ N := by
  filter_upwards [(tendsto_order.1 (tendsto_logCut k)).2 (1/1000) (by norm_num),
    eventually_ge_atTop 1] with N hN h1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast h1
  rw [div_lt_iff₀ hNpos] at hN
  have hL : (1 : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith)
    linarith
  have hpow : (1 : ℝ) ≤ (1 + Real.log ((N : ℝ) + 1))^k := one_le_pow₀ hL
  have hlc : (0 : ℝ) ≤ logCut k N := Nat.cast_nonneg _
  have : (logCut k N : ℝ) ≤ (1 + (logCut k N : ℝ)) * (1 + Real.log ((N : ℝ) + 1))^k := by
    nlinarith
  have : (1000 * logCut k N : ℝ) ≤ N := by linarith
  exact_mod_cast this

theorem half_le_log_two_pow (n : ℕ) : n / 2 ≤ Nat.log 3 (2^n) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 3^(n/2) ≤ 4^(n/2) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2^(2 * (n/2)) := by rw [pow_mul]; norm_num
    _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_two_pow_add (a b : ℕ) :
    Nat.log 3 (2^a) + Nat.log 3 (2^b) ≤ Nat.log 3 (2^(a+b)) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity))
    (Nat.pow_log_le_self 3 (by positivity))

theorem sites_card_le_sq (N : ℕ) : (sites 2 3 N Set.univ).card ≤ N * N := by
  classical
  calc (sites 2 3 N Set.univ).card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).card := by
        apply Finset.card_le_card
        rintro ⟨n, j⟩ hp
        obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp
        have := le_of_three_pow_le_two_pow h4
        simp only [Finset.mem_product, Finset.mem_Icc]
        omega
    _ = N * N := by simp

/-- The designed twist: `c·2^K ≡ (3^σ + 3^h) (mod 3^M)`. -/
theorem designed_twist_modEq (σ h K M : ℕ) :
    (3^σ + 3^h) * 2^((Nat.totient (3^M) - 1) * K) * 2^K ≡ 3^σ + 3^h [MOD 3^M] := by
  have hφ : 1 ≤ Nat.totient (3^M) := Nat.totient_pos.2 (by positivity)
  have hcop : Nat.Coprime 2 (3^M) := Nat.Coprime.pow_right M (by norm_num)
  have he : (3^σ + 3^h) * 2^((Nat.totient (3^M) - 1) * K) * 2^K =
      (3^σ + 3^h) * (2^(Nat.totient (3^M)))^K := by
    rw [mul_assoc, ← pow_add, ← pow_mul]
    congr 2
    have : (Nat.totient (3^M) - 1) * K + K = (Nat.totient (3^M) - 1 + 1) * K := by ring
    rw [this, Nat.sub_add_cancel hφ]
  rw [he]
  calc (3^σ + 3^h) * (2^(Nat.totient (3^M)))^K ≡ (3^σ + 3^h) * 1^K [MOD 3^M] :=
        Nat.ModEq.mul_left _ (Nat.ModEq.pow K (Nat.ModEq.pow_totient hcop))
    _ = 3^σ + 3^h := by simp

/-- **The twist-uniform sibling of `MiddleZeroRuns` is false.** -/
@[blueprint (title := "Middle-run decay fails for some 3-adic twists, so the c = 1 case needs integrality in the middle")]
theorem not_twistMiddleUniform : ¬ TwistMiddleUniform := by
  classical
  intro hU
  obtain ⟨r, hr⟩ := hU (1/100) (by norm_num)
  obtain ⟨N, hN, hσN, hτN, hbig⟩ :=
    (hr.and ((eventually_logCut_le 2).and ((eventually_logCut_le 1).and
      (eventually_ge_atTop (100000 * (r + 1)))))).exists
  set σ := logCut 2 N with hσdef
  set τ := logCut 1 N with hτdef
  set M := Nat.log 3 (2^N) with hM
  set K := N / 2 with hK
  set h := Nat.log 3 (2^K) - 1 with hh
  set T1 := 2 * τ + 4 with hT1
  set T2 := N / 8 with hT2
  set J1 := r + σ + T2 + 1 with hJ1
  set c := (3^σ + 3^h) * 2^((Nat.totient (3^M) - 1) * K) with hc
  have hKlog := half_le_log_two_pow K
  have hKN : Nat.log 3 (2^K) ≤ M :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the box `[T1, T2] × [J1, h]` sits inside the middle sites of `c`
  have hbox : (Finset.Icc T1 T2 ×ˢ Finset.Icc J1 h).card ≤
      (twistMiddleSites c N r σ τ).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (K + p.1, p.2))
    · rintro ⟨t, j⟩ hp
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc] at hp
      obtain ⟨⟨ht1, ht2⟩, hj1, hj2⟩ := hp
      -- `3^σ 2^t < 3^(J1 - r)`, hence everything below `j` is the integer `3^σ 2^t`
      have h2t : 2^t ≤ 3^T2 :=
        (Nat.pow_le_pow_left (by norm_num) t).trans (Nat.pow_le_pow_right (by norm_num) ht2)
      have hsmall : 3^r * (3^σ * 2^t) < 3^j := by
        calc 3^r * (3^σ * 2^t) ≤ 3^r * (3^σ * 3^T2) := by gcongr
          _ = 3^(r + σ + T2) := by rw [pow_add, pow_add]; ring
          _ < 3^j := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hsmall' : 3^σ * 2^t < 3^j := by
        have : 3^σ * 2^t ≤ 3^r * (3^σ * 2^t) := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hjh : 3^j ≤ 3^h := Nat.pow_le_pow_right (by norm_num) hj2
      have hmod : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^M] := by
        rw [pow_add, ← mul_assoc]
        exact Nat.ModEq.mul_right _ (designed_twist_modEq σ h K M)
      have hhM : h + 1 ≤ M := by omega
      -- residue below `j`
      have hres : (c * 2^(K + t)) % 3^j = 3^σ * 2^t := by
        have hm : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^j] :=
          Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (by omega)) hmod
        rw [show (c * 2^(K + t)) % 3^j = ((3^σ + 3^h) * 2^t) % 3^j from hm]
        have hd : 3^j ∣ 3^h * 2^t := Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hj2) _
        obtain ⟨q, hq⟩ := hd
        rw [add_mul, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall']
      -- the digit at `h` is nonzero
      have hdig : 3^h ≤ (c * 2^(K + t)) % 3^(h + 1) := by
        have hm : c * 2^(K + t) ≡ (3^σ + 3^h) * 2^t [MOD 3^(h+1)] :=
          Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 hhM) hmod
        rw [show (c * 2^(K + t)) % 3^(h+1) = ((3^σ + 3^h) * 2^t) % 3^(h+1) from hm]
        have hs := Nat.div_add_mod (2^t) 3
        set s := 2^t % 3 with hs'
        set q := 2^t / 3
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with h0 | h0
          · exfalso
            have h3 : 3 ∣ 2^t := Nat.dvd_of_mod_eq_zero h0
            have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
            norm_num at this
          · exact h0
        have hs2 : s < 3 := Nat.mod_lt _ (by norm_num)
        have hexp : (3^σ + 3^h) * 2^t = (3^σ * 2^t + 3^h * s) + 3^(h+1) * q := by
          have : (3^σ + 3^h) * 2^t = 3^σ * 2^t + 3^h * (3 * q + s) := by rw [hs]; ring
          rw [this, pow_succ]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
        have hlt : 3^σ * 2^t + 3^h * s < 3^(h+1) := by
          rw [pow_succ]
          have : 3^h * s ≤ 3^h * 2 := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt]
        have : 3^h ≤ 3^h * s := Nat.le_mul_of_pos_right _ hs1
        omega
      -- the top: `h + τ < height (K + t)`
      have htop : h + τ < Nat.log 3 (2^(K + t)) := by
        have h1 := log_two_pow_add K t
        have h2 := half_le_log_two_pow t
        omega
      have hjM : 3^j ≤ 2^(K + t) := by
        have : j ≤ Nat.log 3 (2^(K + t)) := by omega
        exact (Nat.pow_le_pow_right (by norm_num) this).trans
          (Nat.pow_log_le_self 3 (by positivity))
      simp only [Finset.mem_coe, twistMiddleSites, Finset.mem_filter]
      refine ⟨(mem_sites (by norm_num)).2 ⟨by omega, by omega, by omega, hjM, Set.mem_univ _⟩,
        ?_, ?_, h, ?_, hdig⟩
      · rw [hres]; exact hsmall
      · rw [hres]; exact Nat.le_mul_of_pos_right _ (by positivity)
      · simp only [Finset.mem_Ico]; omega
    · rintro ⟨t, j⟩ - ⟨t', j'⟩ - he
      simp only [Prod.mk.injEq] at he
      simp only [Prod.mk.injEq]
      omega
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hbox
  -- the box is large: both sides are at least `N/9`
  have hA : N ≤ 9 * (T2 + 1 - T1) := by omega
  have hB : N ≤ 9 * (h + 1 - J1) := by omega
  set A := T2 + 1 - T1 with hAdef
  set B := h + 1 - J1 with hBdef
  have hprod : N * N ≤ 81 * (A * B) := by
    calc N * N ≤ (9 * A) * (9 * B) := Nat.mul_le_mul hA hB
      _ = 81 * (A * B) := by ring
  have hsites := sites_card_le_sq N
  have hNN : 1 ≤ N * N := Nat.one_le_iff_ne_zero.2 (by
    have : N ≠ 0 := by omega
    positivity)
  have hQ : ((twistMiddleSites c N r σ τ).card : ℚ) ≤ 1/100 * (sites 2 3 N Set.univ).card := hN c
  have h1 : ((A * B : ℕ) : ℚ) ≤ ((twistMiddleSites c N r σ τ).card : ℚ) := by
    exact_mod_cast hbox
  have h2 : ((sites 2 3 N Set.univ).card : ℚ) ≤ ((N * N : ℕ) : ℚ) := by exact_mod_cast hsites
  have h3 : ((N * N : ℕ) : ℚ) ≤ 81 * ((A * B : ℕ) : ℚ) := by exact_mod_cast hprod
  have h4 : (1 : ℚ) ≤ ((N * N : ℕ) : ℚ) := by exact_mod_cast hNN
  linarith

end NormalNumbers.ConjecturePoolDigits
