/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracusePow
import NormalNumbers.CPrimeQuantET

/-!
# Renewal-time equidistribution of Collatz integer mirrors, with a rate

Lane G, review lap 18.

`collatz_renewal_equidist` (lap 16) says: for a random odd `N < 2^K`, the base-2 shift
`fract(2^{A_n(N)} · mirrorNat N)` of the Collatz mirror at the `n`-th renewal time
`A_n(N) = a_0 + ⋯ + a_{n-1}` equidistributes as `n → ∞`, then `K → ∞`.  It is qualitative.

Here (`collatz_renewal_rate`): for every `A` there is `C_A` with

    | #{odd N < 2^K : fract(2^{A_n(N)} mirrorNat N) ∈ [u, v)} / 2^{K-1} - (v - u) | ≤ C_A / (n+1)^A

for every `n`, every `K ≥ 4n + 1` and every interval `[u, v) ⊆ [0, 1]`.  So the convergence is
effective, at Tao's strength in `n`, and holds at the finite height `K = 4n + 1` (no `K → ∞`).

Inputs.
* Weyl sums (`renewal_weyl_le`): at frequency `k ≥ 1` the integer average differs from the dual
  characteristic function `φ_n(k)` by twice the long-word mass `L(n, K)` (Terras counting,
  `avg_sub_short_le`, and the tail of `hasSum_dualTerm`) plus `2πk/3^{n+1}` (the mirror tail,
  `norm_ex_shift_sub_le`).
* The long-word mass is a large deviation of a sum of `n` geometric valuations:
  `L(n, K) ≤ 3^n (2/3)^K` (`longMass_le`, exponential moment at `3/2`).
* `|φ_n(k)| ≤ C_B/(n+1)^B` for `1 ≤ k ≤ H` (`exists_norm_dualChar_le_pow` after removing the
  power of 3 from `k`, `dualChar_pow_three_mul`).
* The Erdős–Turán inequality by a Fejér sandwich (`PrimeModel.Quant.visit_err`), with
  `δ = (n+1)^{-A}/2` and `H = (n+1)^{3A}`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset Filter Topology
open NormalNumbers.ConjecturePoolCollatzFourier

/-- The long-word mass: the probability that `n` geometric valuations sum past `K - 1`. -/
noncomputable def longMass (n K : ℕ) : ℝ :=
  1 - ∑ w ∈ shortWords n K, (1 / 2 : ℝ) ^ (∑ i, (w i + 1))

/-- **Large deviation of the valuation sum.**  `P(a_0 + ⋯ + a_{n-1} ≥ K) ≤ 3^n (2/3)^K`. -/
theorem hasSum_wordWeight_ratio {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    HasSum (fun w : Fin n → ℕ => r ^ (∑ i, (w i + 1))) ((r / (1 - r)) ^ n) := by
  induction n with
  | zero =>
    have := hasSum_fintype (fun w : Fin 0 → ℕ => r ^ (∑ i, (w i + 1)))
    simpa using this
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    have hf : (fun w : Fin (n + 1) → ℕ => r ^ (∑ i, (w i + 1))) ∘
        (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)) =
        fun p : ℕ × (Fin n → ℕ) => r ^ (p.1 + 1) * r ^ (∑ i, (p.2 i + 1)) := by
      funext p
      simp only [Function.comp_apply, Fin.snocEquiv_apply]
      rw [sum_snoc_succ, pow_add]
    rw [hf]
    have h1' : HasSum (fun a : ℕ => r ^ (a + 1)) (r / (1 - r)) := by
      have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
      have e : (fun a : ℕ => r ^ (a + 1)) = fun a => r * r ^ a := by funext a; ring
      rw [e, div_eq_mul_inv]
      exact this
    have hs1 : Summable (fun a : ℕ => r ^ (a + 1)) := h1'.summable
    have := h1'.mul ih (Summable.mul_of_nonneg (f := fun a : ℕ => r ^ (a + 1))
      (g := fun w : Fin n → ℕ => r ^ (∑ i, (w i + 1))) hs1 ih.summable
      (fun a => by show (0 : ℝ) ≤ r ^ (a + 1); positivity)
      (fun w => by show (0 : ℝ) ≤ r ^ (∑ i, (w i + 1)); positivity))
    rw [pow_succ']
    simpa using this

theorem longMass_le (n K : ℕ) : longMass n K ≤ 3 ^ n * (2 / 3 : ℝ) ^ K := by
  have hW := hasSum_wordWeight n
  have hG := hasSum_wordWeight_ratio (r := 3 / 4) (by norm_num) (by norm_num) n
  have hsplit := hW.summable.sum_add_tsum_compl (s := shortWords n K)
  rw [hW.tsum_eq] at hsplit
  have hL : longMass n K = ∑' x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ),
      (1 / 2 : ℝ) ^ (∑ i, ((x : Fin n → ℕ) i + 1)) := by
    unfold longMass; linarith
  rw [hL]
  set g : (Fin n → ℕ) → ℝ := fun w => (2 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ (∑ i, (w i + 1)) with hg
  have hgs : Summable g := hG.summable.mul_left _
  have hpt : ∀ x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ),
      (1 / 2 : ℝ) ^ (∑ i, ((x : Fin n → ℕ) i + 1)) ≤ g x := by
    rintro ⟨w, hw⟩
    have hw' : w ∉ shortWords n K := hw
    rw [mem_shortWords] at hw'
    have hK : K ≤ ∑ i, (w i + 1) := by omega
    simp only [hg]
    rw [show (1 / 2 : ℝ) = (2 / 3) * (3 / 4) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1) hK)
      (by positivity)
  calc ∑' x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ), (1 / 2 : ℝ) ^ (∑ i, ((x : Fin n → ℕ) i + 1))
      ≤ ∑' x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ), g x :=
        Summable.tsum_le_tsum hpt (hW.summable.subtype _) (hgs.subtype _)
    _ ≤ ∑' w, g w := Summable.tsum_subtype_le g _
          (fun w => by show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ (∑ i, (w i + 1)); positivity) hgs
    _ = 3 ^ n * (2 / 3 : ℝ) ^ K := by
        have : ∑' w, g w = (2 / 3 : ℝ) ^ K * ((3 / 4) / (1 - 3 / 4)) ^ n := (hG.mul_left _).tsum_eq
        rw [this]
        norm_num
        ring

theorem longMass_eq_tsum (n K : ℕ) : longMass n K = ∑' x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ),
    (1 / 2 : ℝ) ^ (∑ i, ((x : Fin n → ℕ) i + 1)) := by
  have hW := hasSum_wordWeight n
  have hsplit := hW.summable.sum_add_tsum_compl (s := shortWords n K)
  rw [hW.tsum_eq] at hsplit
  unfold longMass; linarith

/-- The words outside `shortWords n K` carry at most the long-word mass of `φ_n(c)`. -/
theorem norm_dualChar_sub_short_le (n c K : ℕ) :
    ‖dualChar n c - ∑ w ∈ shortWords n K, dualTerm n c w‖ ≤ longMass n K := by
  have hT := hasSum_dualTerm n c
  have hsplit := hT.summable.sum_add_tsum_compl (s := shortWords n K)
  rw [hT.tsum_eq] at hsplit
  have e : dualChar n c - ∑ w ∈ shortWords n K, dualTerm n c w =
      ∑' x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ), dualTerm n c x := by
    rw [← hsplit]; ring
  rw [e, longMass_eq_tsum]
  have hW := hasSum_wordWeight n
  have hs : Summable (fun x : ↑((shortWords n K : Set (Fin n → ℕ))ᶜ) =>
      ‖dualTerm n c x‖) := by
    simp only [norm_dualTerm]; exact hW.summable.subtype _
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  simp only [norm_dualTerm]

/-- **The integer Weyl sum at the renewal time.**  For `K ≥ 1` and a frequency `k`, the average of
`e(k · 2^{A_n(N)} mirrorNat N)` over odd `N < 2^K` is within `2L(n,K) + 2πk/3^{n+1}` of `φ_n(k)`. -/
theorem renewal_weyl_le (n K k : ℕ) (hK : 1 ≤ K) :
    ‖(∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
        ex ((k : ℝ) * (2 ^ psum (vals N) n * mirrorNat N))) / (2 : ℂ) ^ (K - 1)‖ ≤
      ‖dualChar n k‖ + 2 * longMass n K + 2 * Real.pi * k / 3 ^ (n + 1) := by
  set S := (Finset.range (2 ^ K)).filter Odd with hS
  have hcard : (S.card : ℝ) = 2 ^ (K - 1) := by
    rw [hS, card_odd_range K hK]; push_cast; ring
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  set a := ∑ N ∈ S, ex ((k : ℝ) * (2 ^ psum (vals N) n * mirrorNat N)) with ha
  set d := ∑ N ∈ S, ex ((k : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1)) with hd
  set T := ∑ w ∈ shortWords n K, dualTerm n k w with hT
  have e : a / (2 : ℂ) ^ (K - 1) = (a / (2 : ℂ) ^ (K - 1) - d / (2 : ℂ) ^ (K - 1)) +
      (d / (2 : ℂ) ^ (K - 1) - T) + (T - dualChar n k) + dualChar n k := by ring
  have h1 : ‖a / (2 : ℂ) ^ (K - 1) - d / (2 : ℂ) ^ (K - 1)‖ ≤ 2 * Real.pi * k / 3 ^ (n + 1) := by
    rw [← sub_div, norm_div, norm_pow, Complex.norm_two, div_le_iff₀ hpos, ha, hd,
      ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ N ∈ S, ‖ex ((k : ℝ) * (2 ^ psum (vals N) n * mirrorNat N)) -
            ex ((k : ℝ) * dualOrbit (vals N) n / 3 ^ (n + 1))‖
        ≤ ∑ _N ∈ S, 2 * Real.pi * k / 3 ^ (n + 1) := by
          refine sum_le_sum (fun N hN => ?_)
          have := norm_ex_shift_sub_le n N (mem_filter.mp hN).2 (k : ℤ)
          simp only [Int.cast_natCast] at this
          rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)] at this
      _ = 2 * Real.pi * k / 3 ^ (n + 1) * 2 ^ (K - 1) := by
          rw [sum_const, nsmul_eq_mul, hcard, mul_comm]
  have h2 : ‖d / (2 : ℂ) ^ (K - 1) - T‖ ≤ longMass n K := avg_sub_short_le n k K hK
  have h3 : ‖T - dualChar n k‖ ≤ longMass n K := by
    rw [norm_sub_rev]; exact norm_dualChar_sub_short_le n k K
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  linarith

/-- **Every polynomial rate at every frequency up to a power of `n`.**  For `1 ≤ k ≤ (n+1)^P`,
`|φ_n(k)| ≤ C/(n+1)^B` (the power of 3 in `k` costs at most `P log_3(n+1)` levels). -/
theorem exists_norm_dualChar_le_of_le (P B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ k →
    k ≤ (n + 1) ^ P → ‖dualChar n k‖ ≤ C / ((n : ℝ) + 1) ^ B := by
  obtain ⟨CB, hCB, hdec⟩ := exists_norm_dualChar_le_pow B
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * P) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max (2 ^ B * CB) (((m0 : ℝ) + 1) ^ B), by positivity, fun n k hk hkP => ?_⟩
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hn : m0 ≤ n + 1
  · -- large `n`: the power of 3 in `k` is at most `(n+1)/2`
    have h1 := hm0 (n + 1) hn
    have hlt : (n + 1) ^ (2 * P) < 3 ^ (n + 1) := by
      have h3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
      rw [div_lt_one h3] at h1
      exact_mod_cast h1
    obtain ⟨s, k', hk', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 3 (by norm_num)
    have hs : 2 * s ≤ n + 1 := by
      by_contra hcon
      have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero (by rintro rfl; simp at hk')
      have e1 : 3 ^ (n + 1) ≤ 3 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 3 ^ (2 * s) ≤ (3 ^ s * k') ^ 2 := by
        rw [mul_comm 2 s, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hk'1) 2
      have e3 : (3 ^ s * k') ^ 2 ≤ ((n + 1) ^ P) ^ 2 := Nat.pow_le_pow_left hkP 2
      rw [← pow_mul, mul_comm P 2] at e3
      omega
    have hsn : s ≤ n := by omega
    have heq := dualChar_pow_three_mul s (n - s) k'
    rw [Nat.sub_add_cancel hsn] at heq
    rw [heq]
    refine (hdec k' hk' (n - s)).trans ?_
    have hm : (0 : ℝ) < ((n - s : ℕ) : ℝ) + 1 := by positivity
    have hcmp : (n : ℝ) + 1 ≤ 2 * (((n - s : ℕ) : ℝ) + 1) := by
      have : n + 1 ≤ 2 * (n - s + 1) := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (pow_pos hm B) (pow_pos hx B)]
    calc CB * ((n : ℝ) + 1) ^ B ≤ CB * (2 * (((n - s : ℕ) : ℝ) + 1)) ^ B :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hcmp B) hCB
      _ = 2 ^ B * CB * (((n - s : ℕ) : ℝ) + 1) ^ B := by rw [mul_pow]; ring
      _ ≤ max (2 ^ B * CB) (((m0 : ℝ) + 1) ^ B) * (((n - s : ℕ) : ℝ) + 1) ^ B :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hm.le B)
  · -- small `n`: the trivial bound
    refine (norm_dualChar_le_one n k).trans ?_
    rw [le_div_iff₀ (pow_pos hx B), one_mul]
    refine le_trans ?_ (le_max_right _ _)
    have : (n : ℝ) + 1 ≤ (m0 : ℝ) + 1 := by
      have : n + 1 ≤ m0 + 1 := by omega
      exact_mod_cast this
    exact pow_le_pow_left₀ hx.le this B

/-- Polynomials lose to geometric decay: `(n+1)^P r^n` is bounded for `0 < r < 1`. -/
theorem exists_pow_mul_geom_le (P : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ P * r ^ n ≤ D := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one P
    (abs_lt.mpr ⟨by linarith, hr1⟩)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 / r + ∑ m ∈ Finset.range N0, ((m : ℝ) + 1) ^ P * r ^ m, fun n => ?_⟩
  have hnn : 0 ≤ ∑ m ∈ Finset.range N0, ((m : ℝ) + 1) ^ P * r ^ m :=
    sum_nonneg (fun m _ => by positivity)
  by_cases h : N0 ≤ n + 1
  · have := hN0 (n + 1) h
    push_cast at this
    have h' : ((n : ℝ) + 1) ^ P * r ^ n ≤ 1 / r := by
      rw [le_div_iff₀ hr0]
      calc ((n : ℝ) + 1) ^ P * r ^ n * r = ((n : ℝ) + 1) ^ P * r ^ (n + 1) := by ring
        _ ≤ 1 := this.le
    linarith
  · have hmem : n ∈ Finset.range N0 := mem_range.mpr (by omega)
    have := single_le_sum (f := fun m : ℕ => ((m : ℝ) + 1) ^ P * r ^ m)
      (fun m _ => by positivity) hmem
    have : 0 ≤ 1 / r := by positivity
    linarith

/-- Odd `N < 2^K` are `2j + 1` with `j < 2^{K-1}`: counting form. -/
theorem card_odd_filter_eq (K : ℕ) (hK : 1 ≤ K) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range (2 ^ K)).filter fun N => Odd N ∧ p N).card =
      ((Finset.range (2 ^ (K - 1))).filter fun j => p (2 * j + 1)).card := by
  have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmap : (Finset.range (2 ^ K)).filter Odd = (Finset.range (2 ^ (K - 1))).map
      ⟨fun j => 2 * j + 1, fun a b h => by simp only at h; omega⟩ := by
    ext N
    simp only [mem_filter, mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hN, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨show 2 * j + 1 < 2 ^ K by omega, ⟨j, rfl⟩⟩
  rw [← Finset.filter_filter, hmap, Finset.filter_map, card_map]
  rfl

/-- Odd `N < 2^K` are `2j + 1` with `j < 2^{K-1}`: sum form. -/
theorem sum_odd_eq {M : Type*} [AddCommMonoid M] (K : ℕ) (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ N ∈ (Finset.range (2 ^ K)).filter Odd, f N =
      ∑ j ∈ Finset.range (2 ^ (K - 1)), f (2 * j + 1) := by
  have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmap : (Finset.range (2 ^ K)).filter Odd = (Finset.range (2 ^ (K - 1))).map
      ⟨fun j => 2 * j + 1, fun a b h => by simp only at h; omega⟩ := by
    ext N
    simp only [mem_filter, mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hN, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨show 2 * j + 1 < 2 ^ K by omega, ⟨j, rfl⟩⟩
  rw [hmap, sum_map]
  rfl

theorem ex_int_mul_fract (k : ℤ) (z : ℝ) : ex ((k : ℝ) * Int.fract z) = ex ((k : ℝ) * z) := by
  have hz : (k : ℝ) * z = (k : ℝ) * Int.fract z + ((k * ⌊z⌋ : ℤ) : ℝ) := by
    calc (k : ℝ) * z = (k : ℝ) * (Int.fract z + ⌊z⌋) := by rw [Int.fract_add_floor]
      _ = _ := by push_cast; ring
  rw [hz, ex_add']
  have : ex ((k * ⌊z⌋ : ℤ) : ℝ) = 1 := by
    unfold ex
    have := Complex.exp_int_mul_two_pi_mul_I (k * ⌊z⌋)
    rw [← this]; congr 1; push_cast; ring
  rw [this, mul_one]

/-- The Fejér-side Weyl mean of the reindexed sample is the odd-`N` average. -/
theorem renewal_fourierMean_eq (n K k : ℕ) (hK : 1 ≤ K) :
    fourierMean (fun j => Int.fract (2 ^ psum (vals (2 * j + 1)) n * mirrorNat (2 * j + 1)))
        (k : ℤ) (2 ^ (K - 1)) =
      (∑ N ∈ (Finset.range (2 ^ K)).filter Odd,
        ex ((k : ℝ) * (2 ^ psum (vals N) n * mirrorNat N))) / (2 : ℂ) ^ (K - 1) := by
  unfold fourierMean
  rw [sum_odd_eq K hK]
  push_cast
  -- v4.36 port: `congr 1` unfolds the complex arithmetic; name the congruences instead
  refine congrArg₂ (· / ·) ?_ rfl
  refine sum_congr rfl (fun j _ => ?_)
  have := ex_int_mul_fract (k : ℤ) (2 ^ psum (vals (2 * j + 1)) n * mirrorNat (2 * j + 1))
  simp only [Int.cast_natCast] at this
  rw [← this]
  unfold ex
  refine congrArg Complex.exp ?_
  push_cast
  ring

/-- **FROZEN (lap 18).  Collatz integers: the renewal-time base-2 shifts of the mirror have
discrepancy `O_A(n^{-A})` once `K ≥ 4n + 1`.**  For every `A` one constant `C_A` serves every
depth `n`, every height `K ≥ 4n + 1` and every interval `[u, v) ⊆ [0, 1]`.  The effective form of
`collatz_renewal_equidist`.  PROVED lap 18 (`visit_err` with `δ = (n+1)^{-A}/2`,
`H = (n+1)^{3A}`; `renewal_weyl_le`, `longMass_le`, `exists_norm_dualChar_le_of_le`). -/
@[blueprint (title := "Collatz integers: the mirror's base-2 shifts at the renewal times have discrepancy O(n^-A) for every A")]
theorem collatz_renewal_rate (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n K : ℕ, 4 * n + 1 ≤ K →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ Int.fract (2 ^ psum (vals N) n * mirrorNat N) ∈ Set.Ico u v).card : ℝ) /
            2 ^ (K - 1) - (v - u)| ≤ C / ((n : ℝ) + 1) ^ A := by
  obtain ⟨C3, hC3, h3⟩ := exists_norm_dualChar_le_of_le (3 * A) (4 * A)
  obtain ⟨D1, hD1⟩ := exists_pow_mul_geom_le (4 * A) (r := 16 / 27) (by norm_num) (by norm_num)
  obtain ⟨D2, hD2⟩ := exists_pow_mul_geom_le (7 * A) (r := 1 / 3) (by norm_num) (by norm_num)
  have hD1' : 0 ≤ D1 := le_trans (by positivity) (hD1 0)
  have hD2' : 0 ≤ D2 := le_trans (by positivity) (hD2 0)
  refine ⟨2 + 2 * C3 + 4 * D1 + 4 * Real.pi * D2, by positivity, ?_⟩
  intro n K hK u v hu huv hv
  have hK1 : 1 ≤ K := by omega
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set X : ℝ := x ^ A with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hx1
  have hX0 : 0 < X := by linarith
  set H : ℕ := (n + 1) ^ (3 * A) with hHdef
  have hH : (H : ℝ) = X ^ 3 := by
    rw [hHdef, hXdef, hx, ← pow_mul, mul_comm A 3]; push_cast; ring
  set δ : ℝ := 1 / (2 * X) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set U : ℕ → ℝ := fun j => Int.fract (2 ^ psum (vals (2 * j + 1)) n * mirrorNat (2 * j + 1))
    with hU
  have hVE := PrimeModel.Quant.visit_err H U (fun j => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    hδ hδ2 hu huv hv (2 ^ (K - 1)) (by positivity)
  -- the visit count is the odd-`N` count
  have hvc : (visitCount U u v (2 ^ (K - 1)) : ℝ) = (((Finset.range (2 ^ K)).filter fun N : ℕ =>
      Odd N ∧ Int.fract (2 ^ psum (vals N) n * mirrorNat N) ∈ Set.Ico u v).card : ℝ) := by
    rw [card_odd_filter_eq K hK1]
    rfl
  rw [hvc] at hVE
  push_cast at hVE
  refine hVE.trans ?_
  -- the Weyl sums
  have hL : longMass n K ≤ (16 / 27 : ℝ) ^ n := by
    refine (longMass_le n K).trans ?_
    calc (3 : ℝ) ^ n * (2 / 3) ^ K ≤ 3 ^ n * (2 / 3) ^ (4 * n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (by positivity)
      _ = (16 / 27 : ℝ) ^ n := by rw [pow_mul, ← mul_pow]; norm_num
  have hTk : ∀ k ∈ Icc 1 H, ‖fourierMean U (k : ℤ) (2 ^ (K - 1))‖ / (Real.pi * k) ≤
      C3 / X ^ 4 + 2 * (16 / 27 : ℝ) ^ n + 2 * Real.pi * X ^ 3 / 3 ^ (n + 1) := by
    intro k hk
    rw [mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hfm := renewal_fourierMean_eq n K k hK1
    have hw := renewal_weyl_le n K k hK1
    rw [← hfm] at hw
    have hpk : 1 ≤ Real.pi * k := by nlinarith [Real.pi_gt_three]
    refine (div_le_self (norm_nonneg _) hpk).trans (hw.trans ?_)
    have hc3 := h3 n k hk.1 hk.2
    have hx4 : x ^ (4 * A) = X ^ 4 := by rw [hXdef, ← pow_mul, mul_comm]
    rw [hx4] at hc3
    have hkH : (k : ℝ) ≤ X ^ 3 := by rw [← hH]; exact_mod_cast hk.2
    have : 2 * Real.pi * (k : ℝ) / 3 ^ (n + 1) ≤ 2 * Real.pi * X ^ 3 / 3 ^ (n + 1) := by
      gcongr
    linarith
  have hsum : 2 * ∑ k ∈ Icc 1 H, ‖fourierMean U (k : ℤ) (2 ^ (K - 1))‖ / (Real.pi * k) ≤
      2 * (X ^ 3 * (C3 / X ^ 4 + 2 * (16 / 27 : ℝ) ^ n + 2 * Real.pi * X ^ 3 / 3 ^ (n + 1))) := by
    gcongr
    refine (sum_le_sum hTk).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hH]
  refine (add_le_add le_rfl hsum).trans ?_
  -- the three error terms
  have e1 : 2 * δ = 1 / X := by rw [hδdef]; field_simp
  have e2 : 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) ≤ 1 / X := by
    rw [hH, hδdef, div_le_div_iff₀ (by positivity) hX0]
    field_simp
    nlinarith [pow_pos hX0 3]
  have e3 : X ^ 3 * (C3 / X ^ 4) = C3 / X := by field_simp
  have e4 : X ^ 3 * (16 / 27 : ℝ) ^ n ≤ D1 / X := by
    rw [le_div_iff₀ hX0]
    have := hD1 n
    rw [← hx] at this
    have h4 : X ^ 4 = x ^ (4 * A) := by rw [hXdef, ← pow_mul, mul_comm]
    calc X ^ 3 * (16 / 27 : ℝ) ^ n * X = X ^ 4 * (16 / 27 : ℝ) ^ n := by ring
      _ ≤ D1 := by rw [h4]; exact this
  have e5 : X ^ 3 * (X ^ 3 / 3 ^ (n + 1)) ≤ D2 / X := by
    rw [le_div_iff₀ hX0]
    have := hD2 n
    rw [← hx] at this
    have h7 : X ^ 7 = x ^ (7 * A) := by rw [hXdef, ← pow_mul, mul_comm]
    have h3n : (1 / 3 : ℝ) ^ n * (1 / 3) = 1 / 3 ^ (n + 1) := by
      rw [← pow_succ, one_div_pow]
    calc X ^ 3 * (X ^ 3 / 3 ^ (n + 1)) * X = X ^ 7 * (1 / 3 : ℝ) ^ n * (1 / 3) := by
          rw [mul_assoc (X ^ 7), h3n]; ring
      _ ≤ X ^ 7 * (1 / 3 : ℝ) ^ n * 1 := by
          gcongr; norm_num
      _ ≤ D2 := by rw [mul_one, h7]; exact this
  have hfin : 2 * δ + 1 / (4 * δ ^ 2 * ((H : ℝ) + 1)) +
      2 * (X ^ 3 * (C3 / X ^ 4 + 2 * (16 / 27 : ℝ) ^ n + 2 * Real.pi * X ^ 3 / 3 ^ (n + 1))) ≤
      (2 + 2 * C3 + 4 * D1 + 4 * Real.pi * D2) / X := by
    have ex3 : X ^ 3 * (C3 / X ^ 4 + 2 * (16 / 27 : ℝ) ^ n + 2 * Real.pi * X ^ 3 / 3 ^ (n + 1)) =
        X ^ 3 * (C3 / X ^ 4) + 2 * (X ^ 3 * (16 / 27 : ℝ) ^ n) +
          2 * Real.pi * (X ^ 3 * (X ^ 3 / 3 ^ (n + 1))) := by ring
    rw [ex3, e3, e1]
    have hpi := Real.pi_pos
    have := mul_le_mul_of_nonneg_left e5 (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    have h' : (2 + 2 * C3 + 4 * D1 + 4 * Real.pi * D2) / X =
        1 / X + 1 / X + 2 * (C3 / X) + 4 * (D1 / X) + 4 * Real.pi * (D2 / X) := by ring
    rw [h']
    nlinarith
  exact hfin

end NormalNumbers.CollatzMirror
