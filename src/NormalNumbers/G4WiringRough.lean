import NormalNumbers.G4WiringCRT
import Mathlib.NumberTheory.Primorial
import NormalNumbers.PadicValNatBridge

/-!
# N1 split: smooth (CRT, elementary) × rough (`RoughIndependence`, the crux)

`KICKOFF-2026-09-20-rough-independence-lap.md`.  After stripping the primes `p ≤ y` from `ω`, the
window mean factorises into the product of its site means up to a bounded constant with error
`≍ 1/(y log N)` (blueprint probe 6).  That is the frozen node `RoughIndependence`; the small-prime
part is genuinely elementary (periodicity mod `primorial y` + a boundary-block estimate) and is
proved here.

Frozen Props, never proved in this file: `RoughIndependence`, `SmoothRoughDecoupling`,
`SmoothNonvanishing`.
-/

open Filter Topology Finset
open scoped BigOperators

namespace NormalNumbers.G4

open NormalNumbers.PrimeLambert

/-! ### Leaf 1: the smooth/rough split of `ω` -/

/-- Distinct prime divisors of `m` that exceed `y` (the `y`-rough part of `ω`). -/
def omegaAbove (y m : ℕ) : ℕ := (m.primeFactors.filter (fun p => y < p)).card
/-- Distinct prime divisors of `m` that are `≤ y` (the `y`-smooth part of `ω`). -/
def omegaLe (y m : ℕ) : ℕ := (m.primeFactors.filter (fun p => p ≤ y)).card

theorem omegaR_eq_omegaLe_add_omegaAbove (y m : ℕ) :
    omegaR m = (omegaLe y m : ℝ) + omegaAbove y m := by
  have h := Finset.card_filter_add_card_filter_not (s := m.primeFactors) (p := fun p => p ≤ y)
  have h' : omegaLe y m + omegaAbove y m = m.primeFactors.card := by
    rw [omegaLe, omegaAbove]
    refine Eq.trans ?_ h
    congr 1
    exact Finset.card_nbij id (by intro a ha; simpa using by simpa using ha)
      (fun a _ b _ hab => hab) (by
        intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
        exact ⟨a, ⟨ha.1, by omega⟩, rfl⟩)
  rw [omegaR_eq, ← h']
  push_cast
  ring

/-- `ω_{≤y}(m)` is `primorial y`-periodic for `m ≠ 0`.

⚠️ The kickoff's verbatim form (no hypothesis on `m`) is **false** at `m = 0`: `primeFactors 0 = ∅`
so `omegaLe y 0 = 0`, while `omegaLe y (primorial y) = #{p ≤ y prime} > 0` for `y ≥ 2`.  Every use
site has `m = n + j + 1 ≥ 1`, so the hypothesis costs nothing. -/
theorem omegaLe_add_primorial (y m : ℕ) (hm : m ≠ 0) :
    omegaLe y (m + primorial y) = omegaLe y m := by
  have hP : 0 < primorial y := primorial_pos y
  unfold omegaLe
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdvd, -⟩, hpy⟩
    have hpP : p ∣ primorial y := hp.dvd_primorial_iff.2 hpy
    refine ⟨⟨hp, ?_, hm⟩, hpy⟩
    have := Nat.dvd_sub hdvd hpP
    simpa using this
  · rintro ⟨⟨hp, hdvd, -⟩, hpy⟩
    have hpP : p ∣ primorial y := hp.dvd_primorial_iff.2 hpy
    exact ⟨⟨hp, hdvd.add hpP, by omega⟩, hpy⟩

noncomputable def smoothTail (y J n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (omegaLe y (n + j + 1) : ℝ) / (4 : ℝ) ^ (j + 1)
noncomputable def roughTail (y J n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (omegaAbove y (n + j + 1) : ℝ) / (4 : ℝ) ^ (j + 1)

theorem truncTail_eq_smooth_add_rough (y J n : ℕ) :
    truncTail J n = smoothTail y J n + roughTail y J n := by
  rw [truncTail, smoothTail, roughTail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [omegaR_eq_omegaLe_add_omegaAbove y (n + j + 1)]
  ring

theorem ePhase_truncTail_factor (y J n : ℕ) (h : ℤ) :
    ePhase (h * truncTail J n) = ePhase (h * smoothTail y J n) * ePhase (h * roughTail y J n) := by
  rw [truncTail_eq_smooth_add_rough y J n, mul_add, ePhase_add]

theorem smoothTail_add_primorial (y J n : ℕ) :
    smoothTail y J (n + primorial y) = smoothTail y J n := by
  rw [smoothTail, smoothTail]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 2
  rw [show n + primorial y + j + 1 = (n + j + 1) + primorial y from by ring]
  exact omegaLe_add_primorial y (n + j + 1) (by omega)

/-! ### The smooth / rough means -/

noncomputable def smoothWindowMean (N J : ℕ) (h : ℤ) (y : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico N (2 * N), ePhase (h * smoothTail y J n)) / N
noncomputable def roughWindowMean (N J : ℕ) (h : ℤ) (y : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico N (2 * N), ePhase (h * roughTail y J n)) / N
noncomputable def smoothSiteMean (N : ℕ) (h : ℤ) (j y : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico N (2 * N), ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)) / N
noncomputable def roughSiteMean (N : ℕ) (h : ℤ) (j y : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico N (2 * N), ePhase (h * omegaAbove y (n + j) / (4 : ℝ) ^ j)) / N

/-! ### Leaf 2: the schedule form of `CRTConstant` -/

/-- Schedule form of `CRTConstant`: the law only along `J = windowJ N`. -/
def CRTConstantSched (h : ℤ) : Prop :=
  ∃ (c : ℕ → ℂ) (B C : ℝ), (∀ J, ‖c J‖ ≤ B) ∧ ∀ᶠ N : ℕ in atTop,
    ‖fullWindowMean N (windowJ N) h - c (windowJ N) * ∏ j ∈ Finset.Icc 1 (windowJ N), fullSiteMean N h j‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖

theorem crtConstantSched_of_crtConstant {h : ℤ} (hL : CRTConstant h) : CRTConstantSched h := by
  obtain ⟨c, B, C, hcB, hlaw⟩ := hL
  exact ⟨c, B, C, hcB, hlaw.mono (fun N hN => hN (windowJ N))⟩

theorem fullWindowMean_tendsto_zero_of_sched {h : ℤ} (hL : CRTConstantSched h)
    (hSite : SiteDecayFull) (hh : h ≠ 0) :
    Tendsto (fun N => fullWindowMean N (windowJ N) h) atTop (𝓝 0) := by
  obtain ⟨c, B, C, hcB, hlaw⟩ := hL
  set j₀ : ℕ := h.natAbs + 1 with hj₀def
  have hj₀1 : 1 ≤ j₀ := by omega
  have hnotint : ¬ ∃ m : ℤ, (h : ℝ) / (4 : ℝ) ^ j₀ = m := by
    rintro ⟨m, hm⟩
    have h4 : ((4 : ℝ) ^ j₀) ≠ 0 := by positivity
    have hR : (h : ℝ) = (m : ℝ) * (4 : ℝ) ^ j₀ := by field_simp at hm; linarith [hm]
    have hZ : h = m * 4 ^ j₀ := by exact_mod_cast hR
    have hm0 : m ≠ 0 := by rintro rfl; simp at hZ; exact hh hZ
    have hlb : (4 : ℤ) ^ j₀ ≤ |h| := by
      rw [hZ, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 ^ j₀)]
      have : 1 ≤ |m| := Int.one_le_abs (by omega)
      nlinarith [abs_nonneg m, (by positivity : (0 : ℤ) < 4 ^ j₀)]
    have hub : h.natAbs < 4 ^ j₀ := by
      calc h.natAbs < 2 ^ h.natAbs := Nat.lt_two_pow_self
        _ ≤ 4 ^ (h.natAbs + 1) := by
            calc 2 ^ h.natAbs ≤ 4 ^ h.natAbs := Nat.pow_le_pow_left (by norm_num) _
              _ ≤ 4 ^ (h.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have habs : |h| = (h.natAbs : ℤ) := Int.abs_eq_natAbs h
    have : ((4 : ℤ) ^ j₀) ≤ (h.natAbs : ℤ) := by rw [habs] at hlb; exact hlb
    have hub' : ((h.natAbs : ℤ)) < 4 ^ j₀ := by exact_mod_cast hub
    omega
  have hsite := hSite h j₀ hj₀1 hnotint
  have hBnn : (0 : ℝ) ≤ B := le_trans (norm_nonneg _) (hcB 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _))
    (g := fun N => (B + |C|) * ‖fullSiteMean N h j₀‖) ?_ (by simpa using hsite.const_mul (B + |C|))
  filter_upwards [hlaw, tendsto_windowJ.eventually_ge_atTop j₀, eventually_ge_atTop 3]
    with N hN hNJ hN3
  set J := windowJ N with hJ
  set P : ℝ := ∏ j ∈ Finset.Icc 1 J, ‖fullSiteMean N h j‖ with hP
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hmem : j₀ ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj₀1, hNJ⟩
  have hPle : P ≤ ‖fullSiteMean N h j₀‖ := by
    rw [hP, ← Finset.prod_erase_mul _ _ hmem]
    have h1 : (∏ j ∈ (Finset.Icc 1 J).erase j₀, ‖fullSiteMean N h j‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => norm_fullSiteMean_le_one _ _ _)
    nlinarith [norm_nonneg (fullSiteMean N h j₀),
      Finset.prod_nonneg (fun j (_ : j ∈ (Finset.Icc 1 J).erase j₀) => norm_nonneg
        (fullSiteMean N h j))]
  have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogN : (1 : ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hCbound : C / Real.log N ≤ |C| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self C, abs_nonneg C]
  have hprodnorm : ‖c J * ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j‖ ≤ B * P := by
    rw [norm_mul, norm_prod]
    exact mul_le_mul (hcB J) le_rfl hPnn hBnn
  calc ‖fullWindowMean N J h‖
      ≤ ‖fullWindowMean N J h - c J * ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j‖
          + ‖c J * ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j‖ := by
        simpa using norm_add_le (fullWindowMean N J h
          - c J * ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j)
          (c J * ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j)
    _ ≤ C / Real.log N * P + B * P := by gcongr
    _ ≤ |C| * P + B * P := by nlinarith
    _ = (B + |C|) * P := by ring
    _ ≤ (B + |C|) * ‖fullSiteMean N h j₀‖ := by
        have : (0 : ℝ) ≤ B + |C| := by positivity
        nlinarith

/-! ### The frozen nodes -/

/-- **Frozen node N1b** (blueprint probe 6, 2026-09-20). -/
def RoughIndependence (h : ℤ) : Prop :=
  ∃ (c : ℕ → ℕ → ℂ) (B C : ℝ), (∀ y J, ‖c y J‖ ≤ B) ∧ ∀ y : ℕ, 2 ≤ y → ∀ᶠ N : ℕ in atTop,
    ‖roughWindowMean N (windowJ N) h y
        - c y (windowJ N) * ∏ j ∈ Finset.Icc 1 (windowJ N), roughSiteMean N h j y‖
      ≤ C / ((y : ℝ) * Real.log N) * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖roughSiteMean N h j y‖

/-- **Frozen node N1a′**: decoupling of the periodic small-prime phase from the rough phase. -/
def SmoothRoughDecoupling (h : ℤ) : Prop :=
  ∃ C : ℝ, ∀ y : ℕ, 2 ≤ y → ∀ᶠ N : ℕ in atTop,
    ‖fullWindowMean N (windowJ N) h - smoothWindowMean N (windowJ N) h y * roughWindowMean N (windowJ N) h y‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖ ∧
    ‖(∏ j ∈ Finset.Icc 1 (windowJ N), fullSiteMean N h j)
        - (∏ j ∈ Finset.Icc 1 (windowJ N), smoothSiteMean N h j y)
          * ∏ j ∈ Finset.Icc 1 (windowJ N), roughSiteMean N h j y‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖

/-- Single-`y` form of N1a′, as the wiring consumes it. -/
def SmoothRoughDecouplingAt (h : ℤ) (y : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    ‖fullWindowMean N (windowJ N) h - smoothWindowMean N (windowJ N) h y
        * roughWindowMean N (windowJ N) h y‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖ ∧
    ‖(∏ j ∈ Finset.Icc 1 (windowJ N), fullSiteMean N h j)
        - (∏ j ∈ Finset.Icc 1 (windowJ N), smoothSiteMean N h j y)
          * ∏ j ∈ Finset.Icc 1 (windowJ N), roughSiteMean N h j y‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖

lemma smoothRoughDecouplingAt_of_decoupling {h : ℤ} (hD : SmoothRoughDecoupling h) {y : ℕ}
    (hy : 2 ≤ y) : SmoothRoughDecouplingAt h y := by
  obtain ⟨C, hev⟩ := hD
  exact ⟨C, hev y hy⟩

/-- **Frozen, elementary** (N1a): the product of smooth site means is bounded below. -/
def SmoothNonvanishing (h : ℤ) : Prop :=
  ∀ y : ℕ, 2 ≤ y → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    δ ≤ ∏ j ∈ Finset.Icc 1 (windowJ N), ‖smoothSiteMean N h j y‖

/-- The single-`y` form of N1a.  `SmoothNonvanishing h` is definitionally
`∀ y ≥ 2, SmoothNonvanishingAt h y`, so `hS y hy : SmoothNonvanishingAt h y` for `hS` of the
frozen type.  The wiring only ever consumes `y = 2`, and at `y = 2` the node is *proved* below
(`smoothNonvanishingAt_two`), off the Chowla sector. -/
def SmoothNonvanishingAt (h : ℤ) (y : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    δ ≤ ∏ j ∈ Finset.Icc 1 (windowJ N), ‖smoothSiteMean N h j y‖

/-! ### Leaf 3: periodic means -/

/-- The average over `[N, 2N)` of a `P`-periodic function bounded by `1` is within `2P/N` of its
average over one period. -/
theorem periodic_mean_close (F : ℕ → ℂ) (P : ℕ) (hP : 0 < P) (hper : ∀ n, F (n + P) = F n)
    (hb : ∀ n, ‖F n‖ ≤ 1) (N : ℕ) (hN : 0 < N) :
    ‖(∑ n ∈ Finset.Ico N (2 * N), F n) / N - (∑ n ∈ Finset.range P, F n) / P‖ ≤ 2 * P / N := by
  set A : ℂ := ∑ n ∈ Finset.range P, F n with hA
  -- every block of `P` consecutive values sums to `A`
  have hblock : ∀ a : ℕ, ∑ n ∈ Finset.Ico a (a + P), F n = A := by
    intro a
    induction a with
    | zero => rw [hA, Finset.range_eq_Ico, Nat.zero_add]
    | succ a ih =>
        have h1 : ∑ n ∈ Finset.Ico a (a + 1 + P), F n
            = F a + ∑ n ∈ Finset.Ico (a + 1) (a + 1 + P), F n :=
          Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        have h2 : ∑ n ∈ Finset.Ico a (a + 1 + P), F n
            = (∑ n ∈ Finset.Ico a (a + P), F n) + F (a + P) := by
          rw [show a + 1 + P = (a + P) + 1 from by omega]
          exact Finset.sum_Ico_succ_top (by omega) _
        have h3 : F (a + P) = F a := hper a
        rw [ih] at h2
        rw [h3] at h2
        rw [h1] at h2
        have : ∑ n ∈ Finset.Ico (a + 1) (a + 1 + P), F n = A := by
          have := h2
          linear_combination (norm := ring_nf) this
        simpa using this
  -- `k` full blocks starting at `N`
  set k : ℕ := N / P with hk
  set s : ℕ := N % P with hs
  have hNks : N = k * P + s := by
    rw [hk, hs, mul_comm]; exact (Nat.div_add_mod N P).symm
  have hsP : s < P := Nat.mod_lt _ hP
  have hfull : ∀ j : ℕ, ∑ n ∈ Finset.Ico N (N + j * P), F n = (j : ℂ) * A := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show N + (j + 1) * P = (N + j * P) + P from by ring,
          ← Finset.sum_Ico_consecutive F (Nat.le_add_right N (j * P))
            (Nat.le_add_right (N + j * P) P), ih, hblock]
        push_cast
        ring
  have hsplit2 : ∑ n ∈ Finset.Ico N (2 * N), F n
      = (k : ℂ) * A + ∑ n ∈ Finset.Ico (N + k * P) (2 * N), F n := by
    rw [← hfull k]
    rw [← Finset.sum_Ico_consecutive F (by omega : N ≤ N + k * P) (by omega : N + k * P ≤ 2 * N)]
  set R : ℂ := ∑ n ∈ Finset.Ico (N + k * P) (2 * N), F n with hR
  have hRle : ‖R‖ ≤ (s : ℝ) := by
    have hcard : (Finset.Ico (N + k * P) (2 * N)).card = s := by
      rw [Nat.card_Ico]; omega
    calc ‖R‖ ≤ ∑ n ∈ Finset.Ico (N + k * P) (2 * N), ‖F n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (N + k * P) (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum (fun n _ => hb n)
      _ = (s : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hAle : ‖A‖ ≤ (P : ℝ) := by
    calc ‖A‖ ≤ ∑ n ∈ Finset.range P, ‖F n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range P, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hb n)
      _ = (P : ℝ) := by simp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hkey : (∑ n ∈ Finset.Ico N (2 * N), F n) / N - A / P
      = A * (((k : ℝ) * P - N : ℝ) : ℂ) / ((N : ℂ) * P) + R / N := by
    rw [hsplit2]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    field_simp
    push_cast
    ring
  have hkPN : |(k : ℝ) * P - N| ≤ (P : ℝ) := by
    have : (N : ℝ) = (k : ℝ) * P + s := by exact_mod_cast hNks
    rw [this]
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hsP' : (s : ℝ) ≤ (P : ℝ) := by exact_mod_cast hsP.le
    rw [abs_le]; constructor <;> linarith
  have hsP' : (s : ℝ) ≤ (P : ℝ) := by exact_mod_cast hsP.le
  rw [hkey]
  have h1 : ‖A * (((k : ℝ) * P - N : ℝ) : ℂ) / ((N : ℂ) * P)‖ ≤ (P : ℝ) / N := by
    rw [norm_div, norm_mul, norm_mul]
    rw [Complex.norm_real, Complex.norm_natCast, Complex.norm_natCast, Real.norm_eq_abs]
    rw [div_le_div_iff₀ (by positivity) hNR]
    have hstep : ‖A‖ * |(k : ℝ) * P - N| ≤ (P : ℝ) * P :=
      mul_le_mul hAle hkPN (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hstep hNR.le]
  have h2 : ‖R / (N : ℂ)‖ ≤ (P : ℝ) / N := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hNR hNR]
    nlinarith [hRle, hsP', hNR.le]
  calc ‖A * (((k : ℝ) * P - N : ℝ) : ℂ) / ((N : ℂ) * P) + R / N‖
      ≤ ‖A * (((k : ℝ) * P - N : ℝ) : ℂ) / ((N : ℂ) * P)‖ + ‖R / (N : ℂ)‖ := norm_add_le _ _
    _ ≤ (P : ℝ) / N + (P : ℝ) / N := by linarith
    _ = 2 * P / N := by ring

/-! ### Helpers for leaf 4 -/

/-- Telescoping product estimate: two products of unit-bounded factors differ by at most
`card · ε` if the factors differ by at most `ε`. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hf' : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hg' : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hfg' : ∀ i ∈ s, ‖f i - g i‖ ≤ ε := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      have hrec := ih hf' hg' hfg'
      have hma : a ∈ insert a s := Finset.mem_insert_self a s
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hid : f a * (∏ i ∈ s, f i) - g a * ∏ i ∈ s, g i
          = f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
      have hgs : ‖∏ i ∈ s, g i‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hg'
      have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      rw [hid, hcard]
      calc ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i‖
          ≤ ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ + ‖(f a - g a) * ∏ i ∈ s, g i‖ :=
            norm_add_le _ _
        _ = ‖f a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ + ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ((s.card : ℝ) * ε) + ε * 1 := by
            gcongr
            · exact hf a hma
            · exact hfg a hma
        _ = ((s.card : ℝ) + 1) * ε := by ring

/-- `windowJ N / N → 0`: the schedule is `log₂ log₂ N`, far smaller than `N`. -/
theorem windowJ_div_tendsto_zero : Tendsto (fun N : ℕ => (windowJ N : ℝ) / N) atTop (𝓝 0) := by
  have hsq : ∀ L : ℕ, 4 ≤ L → L ^ 2 ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih =>
        have h1 : 2 * L + 1 ≤ L ^ 2 := by nlinarith
        have : (L + 1) ^ 2 = L ^ 2 + (2 * L + 1) := by ring
        calc (L + 1) ^ 2 = L ^ 2 + (2 * L + 1) := this
          _ ≤ 2 ^ L + 2 ^ L := by omega
          _ = 2 ^ (L + 1) := by ring
  have hlog : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by norm_num) ha⟩)
  have hgtends : Tendsto (fun L : ℕ => 1 / (L : ℝ)) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact Tendsto.div_atTop tendsto_const_nhds hL
  refine squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ (hgtends.comp hlog)
  filter_upwards [eventually_ge_atTop 16] with N hN
  set L := Nat.log 2 N with hLdef
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ N)
  have hJle : windowJ N ≤ L := by
    have : Nat.log 2 L < L := Nat.log_lt_self 2 (by omega)
    simpa [windowJ, ← hLdef] using this
  have hpow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hLN : L ^ 2 ≤ N := le_trans (hsq L hL4) hpow
  have hLR : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
  have hJR : (windowJ N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hJle
  have hLNR : ((L : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hLN
  have hNR : (0 : ℝ) < N := by positivity
  show (windowJ N : ℝ) / N ≤ 1 / (L : ℝ)
  rw [div_le_div_iff₀ hNR (by linarith)]
  nlinarith [hJR, hLNR, hLR]

/-- `windowJ N · log N / N → 0`: the schedule is `log₂ log₂ N`, so even against a factor `log N`
it is `o(N)`.  (`L³ ≤ 2^L ≤ N` and `log N ≤ L + 1`, with `L = log₂ N`.) -/
theorem windowJ_log_div_tendsto_zero :
    Tendsto (fun N : ℕ => (windowJ N : ℝ) * Real.log N / N) atTop (𝓝 0) := by
  have hcube : ∀ L : ℕ, 10 ≤ L → L ^ 3 ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih =>
        have h1 : 3 * L ^ 2 + 3 * L + 1 ≤ L ^ 3 := by nlinarith
        calc (L + 1) ^ 3 = L ^ 3 + (3 * L ^ 2 + 3 * L + 1) := by ring
          _ ≤ 2 ^ L + 2 ^ L := by omega
          _ = 2 ^ (L + 1) := by ring
  have hlog : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by norm_num) ha⟩)
  have hgtends : Tendsto (fun L : ℕ => 2 / (L : ℝ)) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact Tendsto.div_atTop tendsto_const_nhds hL
  refine squeeze_zero' ?_ ?_ (hgtends.comp hlog)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg h1
    positivity
  filter_upwards [eventually_ge_atTop 1024] with N hN
  set L := Nat.log 2 N with hLdef
  have hL10 : 10 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 10 ≤ N)
  have hJle : windowJ N ≤ L := by
    have : Nat.log 2 L < L := Nat.log_lt_self 2 (by omega)
    simpa [windowJ, ← hLdef] using this
  have hpow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hLN : L ^ 3 ≤ N := le_trans (hcube L hL10) hpow
  have hN1024 : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR : (0 : ℝ) < N := by linarith
  have hLR : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
  have hJR : (windowJ N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hJle
  have hLNR : ((L : ℝ)) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hLN
  have hlogle : Real.log N ≤ (L : ℝ) + 1 := by
    have hlt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hltR : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hlt.le
    calc Real.log N ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hNR hltR
      _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ ((L : ℝ) + 1) * 1 := by
          have := Real.log_two_lt_d9
          nlinarith [hLR]
      _ = (L : ℝ) + 1 := by ring
  have hlognn : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by linarith)
  have hL3 : (L : ℝ) ^ 2 * 10 ≤ (L : ℝ) ^ 3 := by nlinarith
  have hJnn : (0 : ℝ) ≤ (windowJ N : ℝ) := Nat.cast_nonneg _
  show (windowJ N : ℝ) * Real.log N / N ≤ 2 / (L : ℝ)
  rw [div_le_div_iff₀ hNR (by linarith)]
  have hstep : (windowJ N : ℝ) * Real.log N ≤ (L : ℝ) * ((L : ℝ) + 1) := by
    calc (windowJ N : ℝ) * Real.log N ≤ (L : ℝ) * Real.log N := by nlinarith
      _ ≤ (L : ℝ) * ((L : ℝ) + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hstep (show (0:ℝ) ≤ (L:ℝ) by linarith), hL3, hLNR, hLR]

/-! ### Norm bounds for the smooth / rough means -/

lemma norm_smoothSiteMean_le_one (N : ℕ) (h : ℤ) (j y : ℕ) : ‖smoothSiteMean N h j y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [smoothSiteMean]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [smoothSiteMean, norm_div, Complex.norm_natCast, div_le_one hNR]
  calc ‖∑ n ∈ Finset.Ico N (2 * N), ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖
      ≤ ∑ n ∈ Finset.Ico N (2 * N), ‖ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖ :=
        norm_sum_le _ _
    _ = (N : ℝ) := by
        rw [Finset.sum_congr rfl (fun n _ => norm_ePhase _), Finset.sum_const, nsmul_eq_mul,
          mul_one, Nat.card_Ico]
        congr 1
        omega

lemma norm_roughSiteMean_le_one (N : ℕ) (h : ℤ) (j y : ℕ) : ‖roughSiteMean N h j y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [roughSiteMean]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [roughSiteMean, norm_div, Complex.norm_natCast, div_le_one hNR]
  calc ‖∑ n ∈ Finset.Ico N (2 * N), ePhase (h * omegaAbove y (n + j) / (4 : ℝ) ^ j)‖
      ≤ ∑ n ∈ Finset.Ico N (2 * N), ‖ePhase (h * omegaAbove y (n + j) / (4 : ℝ) ^ j)‖ :=
        norm_sum_le _ _
    _ = (N : ℝ) := by
        rw [Finset.sum_congr rfl (fun n _ => norm_ePhase _), Finset.sum_const, nsmul_eq_mul,
          mul_one, Nat.card_Ico]
        congr 1
        omega

/-! ### Leaf 4: N1a proper -/

theorem smoothWindowCRT' (h : ℤ) (y : ℕ) (hy : 2 ≤ y) (hS : SmoothNonvanishingAt h y) :
    ∃ (c' : ℕ → ℂ) (B : ℝ), (∀ J, ‖c' J‖ ≤ B) ∧ ∀ᶠ N : ℕ in atTop,
      ‖smoothWindowMean N (windowJ N) h y
          - c' (windowJ N) * ∏ j ∈ Finset.Icc 1 (windowJ N), smoothSiteMean N h j y‖
        ≤ B * (windowJ N : ℝ) * primorial y / N := by
  classical
  obtain ⟨δ, hδ, hδN⟩ := hS
  set P : ℕ := primorial y with hPdef
  have hP : 0 < P := primorial_pos y
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  -- the two period averages (independent of `N`)
  set AW : ℕ → ℂ := fun J => (∑ n ∈ Finset.range P, ePhase (h * smoothTail y J n)) / P with hAW
  set Aj : ℕ → ℂ :=
    fun j => (∑ n ∈ Finset.range P, ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)) / P with hAj
  set c' : ℕ → ℂ := fun J =>
    if ‖∏ j ∈ Finset.Icc 1 J, Aj j‖ < δ / 2 then 0
    else AW J / ∏ j ∈ Finset.Icc 1 J, Aj j with hc'
  have hAWle : ∀ J, ‖AW J‖ ≤ 1 := by
    intro J
    rw [hAW]
    simp only
    rw [norm_div, Complex.norm_natCast, div_le_one hPR]
    calc ‖∑ n ∈ Finset.range P, ePhase (h * smoothTail y J n)‖
        ≤ ∑ n ∈ Finset.range P, ‖ePhase (h * smoothTail y J n)‖ := norm_sum_le _ _
      _ = (P : ℝ) := by
          rw [Finset.sum_congr rfl (fun n _ => norm_ePhase _), Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.card_range]
  have hAjle : ∀ j, ‖Aj j‖ ≤ 1 := by
    intro j
    rw [hAj]
    simp only
    rw [norm_div, Complex.norm_natCast, div_le_one hPR]
    calc ‖∑ n ∈ Finset.range P, ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖
        ≤ ∑ n ∈ Finset.range P, ‖ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖ := norm_sum_le _ _
      _ = (P : ℝ) := by
          rw [Finset.sum_congr rfl (fun n _ => norm_ePhase _), Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.card_range]
  have hSitele : ∀ (N : ℕ) (j : ℕ), ‖smoothSiteMean N h j y‖ ≤ 1 := by
    intro N j
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [smoothSiteMean]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [smoothSiteMean, norm_div, Complex.norm_natCast, div_le_one hNR]
    calc ‖∑ n ∈ Finset.Ico N (2 * N), ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖
        ≤ ∑ n ∈ Finset.Ico N (2 * N), ‖ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)‖ :=
          norm_sum_le _ _
      _ = (N : ℝ) := by
          rw [Finset.sum_congr rfl (fun n _ => norm_ePhase _), Finset.sum_const, nsmul_eq_mul,
            mul_one, Nat.card_Ico]
          congr 1
          omega
  refine ⟨c', 2 + 4 / δ, ?_, ?_⟩
  · intro J
    rw [hc']
    simp only
    split_ifs with hlt
    · simp only [norm_zero]; positivity
    · push_neg at hlt
      rw [norm_div]
      have hden : δ / 2 ≤ ‖∏ j ∈ Finset.Icc 1 J, Aj j‖ := hlt
      have hden0 : (0 : ℝ) < ‖∏ j ∈ Finset.Icc 1 J, Aj j‖ := lt_of_lt_of_le (by linarith) hden
      rw [div_le_iff₀ hden0]
      have h1 : ‖AW J‖ ≤ 1 := hAWle J
      have hpos : (0 : ℝ) < 2 + 4 / δ := by positivity
      have hkey : (2 + 4 / δ) * (δ / 2) = δ + 2 := by field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left hden hpos.le
      linarith
  · -- the eventual estimate
    have hsmall : ∀ᶠ N : ℕ in atTop, (windowJ N : ℝ) / N ≤ δ / (8 * P) := by
      have := windowJ_div_tendsto_zero
      have hpos : (0 : ℝ) < δ / (8 * P) := by positivity
      exact this.eventually (eventually_le_nhds hpos)
    filter_upwards [hδN, hsmall, eventually_gt_atTop 0] with N hδprod hNsmall hN0
    set J := windowJ N with hJdef
    clear_value J
    have hJ1 : 1 ≤ J := by rw [hJdef, windowJ]; omega
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    -- window mean vs its period average
    have hW : ‖smoothWindowMean N J h y - AW J‖ ≤ 2 * P / N := by
      have := periodic_mean_close (fun n => ePhase (h * smoothTail y J n)) P hP
        (fun n => by rw [smoothTail_add_primorial]) (fun n => le_of_eq (norm_ePhase _)) N hN0
      simpa [smoothWindowMean, hAW] using this
    -- site means vs their period averages
    have hSj : ∀ j, 1 ≤ j → ‖smoothSiteMean N h j y - Aj j‖ ≤ 2 * P / N := by
      intro j hj
      have hper : ∀ n : ℕ, ePhase (h * omegaLe y (n + P + j) / (4 : ℝ) ^ j)
          = ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j) := by
        intro n
        have hEq : omegaLe y (n + P + j) = omegaLe y (n + j) := by
          rw [show n + P + j = (n + j) + P from by omega]
          exact omegaLe_add_primorial y (n + j) (by omega)
        rw [hEq]
      have := periodic_mean_close (fun n => ePhase (h * omegaLe y (n + j) / (4 : ℝ) ^ j)) P hP
        hper (fun n => le_of_eq (norm_ePhase _)) N hN0
      simpa [smoothSiteMean, hAj] using this
    have hεnn : (0 : ℝ) ≤ 2 * P / N := by positivity
    have hcard : (Finset.Icc 1 J).card = J := by rw [Nat.card_Icc]; omega
    have hprod : ‖(∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y) - ∏ j ∈ Finset.Icc 1 J, Aj j‖
        ≤ (J : ℝ) * (2 * P / N) := by
      have := norm_prod_sub_prod_le (Finset.Icc 1 J) (fun j => smoothSiteMean N h j y) Aj
        (2 * P / N) hεnn (fun j _ => hSitele N j) (fun j _ => hAjle j)
        (fun j hj => hSj j (Finset.mem_Icc.mp hj).1)
      rwa [hcard] at this
    -- the bound `J · 2P/N ≤ δ/2`
    have hJP : (J : ℝ) * (2 * P / N) ≤ δ / 2 := by
      have h1 : (J : ℝ) / N ≤ δ / (8 * P) := hNsmall
      have : (J : ℝ) * (2 * P / N) = 2 * P * ((J : ℝ) / N) := by field_simp
      rw [this]
      calc 2 * (P : ℝ) * ((J : ℝ) / N) ≤ 2 * P * (δ / (8 * P)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 4 := by field_simp; ring
        _ ≤ δ / 2 := by linarith
    -- so the product of period averages is bounded below and `c'` takes its "else" branch
    have hnormfull : δ ≤ ‖∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y‖ := by
      rw [norm_prod]; exact hδprod
    have hAjbig : δ / 2 ≤ ‖∏ j ∈ Finset.Icc 1 J, Aj j‖ := by
      have := norm_sub_norm_le (∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y)
        (∏ j ∈ Finset.Icc 1 J, Aj j)
      linarith [hprod, hnormfull, this]
    have hne : (∏ j ∈ Finset.Icc 1 J, Aj j) ≠ 0 := by
      intro hzero
      rw [hzero] at hAjbig
      simp at hAjbig
      linarith
    have hcval : c' J = AW J / ∏ j ∈ Finset.Icc 1 J, Aj j := by
      rw [hc']; simp only; rw [ite_eq_right (by push_neg; exact hAjbig)]
    have hcmul : c' J * ∏ j ∈ Finset.Icc 1 J, Aj j = AW J := by
      rw [hcval]; field_simp
    have hcnorm : ‖c' J‖ ≤ 2 / δ := by
      rw [hcval, norm_div, div_le_div_iff₀ (by linarith [hAjbig] : (0:ℝ) < ‖∏ j ∈ Finset.Icc 1 J, Aj j‖) hδ]
      nlinarith [hAWle J, hAjbig]
    -- assemble
    have hdecomp : smoothWindowMean N J h y - c' J * ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y
        = (smoothWindowMean N J h y - AW J)
          + c' J * ((∏ j ∈ Finset.Icc 1 J, Aj j) - ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y) := by
      rw [mul_sub, hcmul]; ring
    have hJR : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    calc ‖smoothWindowMean N J h y - c' J * ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y‖
        ≤ ‖smoothWindowMean N J h y - AW J‖
            + ‖c' J * ((∏ j ∈ Finset.Icc 1 J, Aj j)
              - ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y)‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ 2 * P / N + (2 / δ) * ((J : ℝ) * (2 * P / N)) := by
          refine add_le_add hW ?_
          · rw [norm_mul]
            have hnn : (0 : ℝ) ≤ ‖(∏ j ∈ Finset.Icc 1 J, Aj j)
                - ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y‖ := norm_nonneg _
            have hsymm : ‖(∏ j ∈ Finset.Icc 1 J, Aj j)
                - ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j y‖ ≤ (J : ℝ) * (2 * P / N) := by
              rw [← norm_neg]; simpa using hprod
            have h2δ : (0 : ℝ) ≤ 2 / δ := by positivity
            exact mul_le_mul hcnorm hsymm hnn h2δ
      _ ≤ (2 + 4 / δ) * (J : ℝ) * P / N := by
          have e2 : (2 / δ) * ((J : ℝ) * (2 * P / N)) = (4 / δ) * (J : ℝ) * P / N := by
            field_simp; ring
          have e1 : 2 * (P : ℝ) / N ≤ 2 * (J : ℝ) * P / N := by
            rw [div_le_div_iff₀ hNR hNR]
            nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hJR) hPR.le) hNR.le]
          have hfield : (2 + 4 / δ) * (J : ℝ) * P / N
              - (2 * P / N + (2 / δ) * ((J : ℝ) * (2 * P / N)))
              = 2 * ((J : ℝ) - 1) * P / N := by field_simp; ring
          have hnn : (0 : ℝ) ≤ 2 * ((J : ℝ) - 1) * P / N := by
            apply div_nonneg _ hNR.le
            nlinarith [hJR, hPR.le]
          linarith [hfield, hnn, e1, e2]

/-- The kickoff's form of N1a, now a corollary of the single-`y` one. -/
theorem smoothWindowCRT (h : ℤ) (y : ℕ) (hy : 2 ≤ y) (hS : SmoothNonvanishing h) :
    ∃ (c' : ℕ → ℂ) (B : ℝ), (∀ J, ‖c' J‖ ≤ B) ∧ ∀ᶠ N : ℕ in atTop,
      ‖smoothWindowMean N (windowJ N) h y
          - c' (windowJ N) * ∏ j ∈ Finset.Icc 1 (windowJ N), smoothSiteMean N h j y‖
        ≤ B * (windowJ N : ℝ) * primorial y / N :=
  smoothWindowCRT' h y hy (hS y hy)

/-! ### Leaf 5–6: the wiring -/

/-- The shape of `RoughIndependence` that the wiring actually consumes: a single `y`, and a
relative error `C / log N` with no `1/y` gain. -/
def RoughIndependenceAt (h : ℤ) (y : ℕ) : Prop :=
  ∃ (c : ℕ → ℂ) (B C : ℝ), (∀ J, ‖c J‖ ≤ B) ∧ ∀ᶠ N : ℕ in atTop,
    ‖roughWindowMean N (windowJ N) h y
        - c (windowJ N) * ∏ j ∈ Finset.Icc 1 (windowJ N), roughSiteMean N h j y‖
      ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖roughSiteMean N h j y‖

theorem roughIndependenceAt_of_rough {h : ℤ} (hR : RoughIndependence h) {y : ℕ} (hy : 2 ≤ y) :
    RoughIndependenceAt h y := by
  obtain ⟨c, B, C, hcB, hev⟩ := hR
  have hy0 : (0 : ℝ) < y := by
    have : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  refine ⟨c y, B, C / y, fun J => hcB y J, (hev y hy).mono (fun N hN => ?_)⟩
  have : C / ((y : ℝ) * Real.log N) = C / y / Real.log N := by
    rw [div_div]
  rwa [this] at hN

set_option maxHeartbeats 1000000 in
/-- **Wiring, sharpened**: N1 (schedule form) needs `RoughIndependence` only at the *single*
value `y = 2`, and only with a `C / log N` relative error — the `1/y` gain of the frozen node is
never used.  This is the honest shape of the open obligation. -/
theorem crtConstantSched_of_roughAt {h : ℤ} (hR : RoughIndependenceAt h 2)
    (hD : SmoothRoughDecouplingAt h 2) (hS : SmoothNonvanishingAt h 2) : CRTConstantSched h := by
  classical
  obtain ⟨cR, BR, CR, hcRB, hRev⟩ := hR
  obtain ⟨CD, hDev⟩ := hD
  obtain ⟨c', B', hc'B, h4ev⟩ := smoothWindowCRT' h 2 le_rfl hS
  obtain ⟨δ, hδ, hδev⟩ := hS
  set P₀ : ℕ := primorial 2 with hP₀
  have hP₀R : (0 : ℝ) < P₀ := by rw [hP₀]; exact_mod_cast primorial_pos 2
  clear_value P₀
  have hB'nn : (0 : ℝ) ≤ B' := le_trans (norm_nonneg _) (hc'B 0)
  have hBRnn : (0 : ℝ) ≤ BR := le_trans (norm_nonneg _) (hcRB 0)
  set κ : ℝ := (1 + |CD|) / δ with hκ
  have hκnn : (0 : ℝ) ≤ κ := by rw [hκ]; positivity
  refine ⟨fun J => c' J * cR J, B' * BR,
    |CD| + (BR + |CR|) * κ + B' * |CR| * κ + B' * BR * |CD|, ?_, ?_⟩
  · intro J
    rw [norm_mul]
    exact mul_le_mul (hc'B J) (hcRB J) (norm_nonneg _) hB'nn
  · -- the `J · P₀ / N` errors are `≤ 1 / log N` eventually
    have hsmall : ∀ᶠ N : ℕ in atTop,
        (B' * P₀ + 1) * ((windowJ N : ℝ) * Real.log N / N) ≤ 1 := by
      have hlim : Tendsto (fun N : ℕ => (B' * P₀ + 1) * ((windowJ N : ℝ) * Real.log N / N))
          atTop (𝓝 0) := by
        simpa using (windowJ_log_div_tendsto_zero).const_mul (B' * P₀ + 1)
      exact (hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))).mono
        (fun N hN => hN.le)
    filter_upwards [hRev, hDev, hδev, h4ev, hsmall, eventually_ge_atTop 3]
      with N hRN hDN hδN h4N hsmallN hN3
    set J := windowJ N with hJdef
    clear_value J
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hNR : (0 : ℝ) < N := by linarith
    have hlogN : (1 : ℝ) ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hlogpos : (0 : ℝ) < Real.log N := by linarith
    -- abbreviations
    set SW : ℂ := smoothWindowMean N J h 2 with hSW
    set RW : ℂ := roughWindowMean N J h 2 with hRW
    set PS : ℂ := ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2 with hPS
    set PR : ℂ := ∏ j ∈ Finset.Icc 1 J, roughSiteMean N h j 2 with hPR
    set Pf : ℂ := ∏ j ∈ Finset.Icc 1 J, fullSiteMean N h j with hPf
    set F : ℝ := ∏ j ∈ Finset.Icc 1 J, ‖fullSiteMean N h j‖ with hF
    set K : ℝ := ∏ j ∈ Finset.Icc 1 J, ‖roughSiteMean N h j 2‖ with hK
    set Sn : ℝ := ∏ j ∈ Finset.Icc 1 J, ‖smoothSiteMean N h j 2‖ with hSn
    have hFnn : (0 : ℝ) ≤ F := Finset.prod_nonneg (fun j _ => norm_nonneg _)
    have hKnn : (0 : ℝ) ≤ K := Finset.prod_nonneg (fun j _ => norm_nonneg _)
    have hPfF : ‖Pf‖ = F := by rw [hPf, hF, norm_prod]
    have hPRK : ‖PR‖ = K := by rw [hPR, hK, norm_prod]
    have hPSSn : ‖PS‖ = Sn := by rw [hPS, hSn, norm_prod]
    have hSnle : Sn ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
        (fun j _ => norm_smoothSiteMean_le_one _ _ _ _)
    -- (b) of the decoupling: transfer `K` to `F`
    have hKF : K ≤ κ * F := by
      have h1 : ‖Pf - PS * PR‖ ≤ CD / Real.log N * F := hDN.2
      have h2 : ‖PS * PR‖ ≤ F + CD / Real.log N * F := by
        have hA : ‖PS * PR‖ - ‖Pf‖ ≤ ‖PS * PR - Pf‖ := norm_sub_norm_le _ _
        have hB : ‖PS * PR - Pf‖ ≤ CD / Real.log N * F := by
          rw [norm_sub_rev]; exact h1
        rw [hPfF] at hA
        linarith
      have h3 : CD / Real.log N ≤ |CD| := by
        rw [div_le_iff₀ hlogpos]; nlinarith [le_abs_self CD, abs_nonneg CD]
      have h4 : Sn * K ≤ (1 + |CD|) * F := by
        rw [← hPSSn, ← hPRK, ← norm_mul]
        nlinarith [h2, hFnn, h3]
      have h5 : δ * K ≤ Sn * K := by nlinarith [hδN, hKnn]
      rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [h4, h5]
    -- `‖R_W‖ ≤ (B_R + |C_R|) K`
    have hCRlog : CR / Real.log N ≤ |CR| := by
      rw [div_le_iff₀ hlogpos]
      nlinarith [le_abs_self CR, abs_nonneg CR]
    have hRWK : ‖RW‖ ≤ (BR + |CR|) * K := by
      have h1 : ‖RW - cR J * PR‖ ≤ CR / Real.log N * K := by
        simpa [hRW, hPR, hK, hJdef] using hRN
      have h2 : ‖cR J * PR‖ ≤ BR * K := by
        rw [norm_mul, hPRK]
        exact mul_le_mul (hcRB J) le_rfl hKnn hBRnn
      have h3 : ‖RW‖ ≤ ‖RW - cR J * PR‖ + ‖cR J * PR‖ := by
        simpa using norm_add_le (RW - cR J * PR) (cR J * PR)
      nlinarith [h1, h2, h3, hKnn, hCRlog]
    -- the four pieces
    have hT1 : ‖fullWindowMean N J h - SW * RW‖ ≤ |CD| / Real.log N * F := by
      have h1 : ‖fullWindowMean N J h - SW * RW‖ ≤ CD / Real.log N * F := hDN.1
      have h3 : CD / Real.log N ≤ |CD| / Real.log N := by
        gcongr
        exact le_abs_self CD
      exact h1.trans (mul_le_mul_of_nonneg_right h3 hFnn)
    have hJP : B' * (J : ℝ) * P₀ / N ≤ 1 / Real.log N := by
      rw [div_le_div_iff₀ hNR hlogpos]
      have hJnn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
      have hlognn : (0 : ℝ) ≤ Real.log N := by linarith
      have hJL : (0 : ℝ) ≤ (J : ℝ) * Real.log N := by positivity
      have hkey : (B' * P₀ + 1) * ((J : ℝ) * Real.log N / N) ≤ 1 := hsmallN
      have hmul : (B' * P₀ + 1) * ((J : ℝ) * Real.log N) ≤ N := by
        have hdiv : (B' * P₀ + 1) * ((J : ℝ) * Real.log N) / N ≤ 1 := by
          calc (B' * P₀ + 1) * ((J : ℝ) * Real.log N) / N
              = (B' * P₀ + 1) * ((J : ℝ) * Real.log N / N) := by ring
            _ ≤ 1 := hkey
        have := (div_le_iff₀ hNR).mp hdiv
        linarith
      nlinarith [hmul, hJL, hB'nn, hP₀R.le]
    have hT2 : ‖(SW - c' J * PS) * RW‖ ≤ (1 / Real.log N) * ((BR + |CR|) * K) := by
      have h1 : ‖SW - c' J * PS‖ ≤ B' * (J : ℝ) * P₀ / N := by
        simpa [hSW, hPS, hJdef, hP₀] using h4N
      rw [norm_mul]
      have hb : (0 : ℝ) ≤ (BR + |CR|) * K := by positivity
      exact mul_le_mul (h1.trans hJP) hRWK (norm_nonneg _) (by positivity)
    have hT3 : ‖(c' J * PS) * (RW - cR J * PR)‖ ≤ B' * (|CR| / Real.log N * K) := by
      rw [norm_mul]
      have h1 : ‖c' J * PS‖ ≤ B' := by
        rw [norm_mul, hPSSn]
        nlinarith [hc'B J, hSnle, norm_nonneg (c' J), hB'nn,
          Finset.prod_nonneg (fun j (_ : j ∈ Finset.Icc 1 J) =>
            norm_nonneg (smoothSiteMean N h j 2))]
      have h2 : ‖RW - cR J * PR‖ ≤ |CR| / Real.log N * K := by
        have := (show ‖RW - cR J * PR‖ ≤ CR / Real.log N * K by
          simpa [hRW, hPR, hK, hJdef] using hRN)
        have h3 : CR / Real.log N ≤ |CR| / Real.log N := by
          gcongr
          exact le_abs_self CR
        nlinarith [this, h3, hKnn]
      exact mul_le_mul h1 h2 (norm_nonneg _) hB'nn
    have hT4 : ‖(c' J * cR J) * (PS * PR - Pf)‖ ≤ B' * BR * (|CD| / Real.log N * F) := by
      rw [norm_mul]
      have h1 : ‖c' J * cR J‖ ≤ B' * BR := by
        rw [norm_mul]; exact mul_le_mul (hc'B J) (hcRB J) (norm_nonneg _) hB'nn
      have h2 : ‖PS * PR - Pf‖ ≤ |CD| / Real.log N * F := by
        rw [norm_sub_rev]
        have h3 : CD / Real.log N ≤ |CD| / Real.log N := by
          gcongr
          exact le_abs_self CD
        nlinarith [hDN.2, h3, hFnn]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    -- assemble
    have hdecomp : fullWindowMean N J h - (c' J * cR J) * Pf
        = (fullWindowMean N J h - SW * RW) + (SW - c' J * PS) * RW
          + (c' J * PS) * (RW - cR J * PR) + (c' J * cR J) * (PS * PR - Pf) := by
      ring
    have hKκ : K ≤ κ * F := hKF
    have hnorm4 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      intro a b c d
      calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
        _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by linarith [norm_add_le (a + b) c]
        _ ≤ ((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖ := by linarith [norm_add_le a b]
    calc ‖fullWindowMean N J h - (c' J * cR J) * Pf‖
        ≤ ‖fullWindowMean N J h - SW * RW‖ + ‖(SW - c' J * PS) * RW‖
            + ‖(c' J * PS) * (RW - cR J * PR)‖ + ‖(c' J * cR J) * (PS * PR - Pf)‖ := by
          rw [hdecomp]; exact hnorm4 _ _ _ _
      _ ≤ |CD| / Real.log N * F + (1 / Real.log N) * ((BR + |CR|) * K)
            + B' * (|CR| / Real.log N * K) + B' * BR * (|CD| / Real.log N * F) := by
          linarith [hT1, hT2, hT3, hT4]
      _ ≤ (|CD| + (BR + |CR|) * κ + B' * |CR| * κ + B' * BR * |CD|) / Real.log N * F := by
          have hinv : (0 : ℝ) < 1 / Real.log N := by positivity
          have e1 : (1 / Real.log N) * ((BR + |CR|) * K)
              ≤ (1 / Real.log N) * ((BR + |CR|) * (κ * F)) := by
            have hbc : (0 : ℝ) ≤ BR + |CR| := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKκ hbc) hinv.le
          have e2 : B' * (|CR| / Real.log N * K) ≤ B' * (|CR| / Real.log N * (κ * F)) := by
            have h0 : (0 : ℝ) ≤ |CR| / Real.log N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKκ h0) hB'nn
          have e3 : (|CD| + (BR + |CR|) * κ + B' * |CR| * κ + B' * BR * |CD|)
                / Real.log N * F
              = |CD| / Real.log N * F + (1 / Real.log N) * ((BR + |CR|) * (κ * F))
                + B' * (|CR| / Real.log N * (κ * F)) + B' * BR * (|CD| / Real.log N * F) := by
            have hL0 : Real.log N ≠ 0 := ne_of_gt hlogpos
            field_simp
          rw [e3]
          linarith [e1, e2]
/-- The kickoff's wiring, now a corollary of the sharpened one. -/
theorem crtConstantSched_of_rough {h : ℤ} (hR : RoughIndependence h) (hD : SmoothRoughDecoupling h)
    (hS : SmoothNonvanishing h) : CRTConstantSched h :=
  crtConstantSched_of_roughAt (roughIndependenceAt_of_rough hR le_rfl)
    (smoothRoughDecouplingAt_of_decoupling hD le_rfl) (hS 2 le_rfl)

theorem isNormal_G4_of_rough
    (hSD : ∀ h : ℤ, h ≠ 0 → ¬ ChowlaSector h →
      RoughIndependence h ∧ SmoothRoughDecoupling h ∧ SmoothNonvanishing h)
    (hCh : ∀ h : ℤ, h ≠ 0 → ChowlaSector h → WindowDecay h)
    (hSite : SiteDecayFull) : IsNormal 4 (primeLambertAtBase 4) := by
  refine isNormal_G4_of_windowDecay (fun h hh => ?_)
  by_cases hc : ChowlaSector h
  · exact hCh h hh hc
  · obtain ⟨hR, hD, hS⟩ := hSD h hh hc
    exact fullWindowMean_tendsto_zero_of_sched (crtConstantSched_of_rough hR hD hS) hSite hh


/-! ### N1a **discharged** at `y = 2`

At `y = 2` the smooth site mean is, up to `O(1/N)`, the period-2 average
`(1 + e(h 4^{-j}))/2`, whose modulus is `|cos(π h 4^{-j})|`.  The product over `j ≤ J` is bounded
below uniformly in `J` exactly when no `h 4^{-j}` is a half-integer — i.e. exactly when `v₂(h)` is
even, which is the complement of `ChowlaSector`.  So the frozen node `SmoothNonvanishing`, at the
only `y` the wiring consumes, is a **theorem** on the sector where the wiring invokes it. -/

lemma omegaLe_two_eq (m : ℕ) (hm : m ≠ 0) : omegaLe 2 m = if 2 ∣ m then 1 else 0 := by
  classical
  have hfil : (m.primeFactors.filter (fun p => p ≤ 2)) = if 2 ∣ m then {2} else ∅ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    split_ifs with hd
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hp, _, _⟩, hle⟩
        exact le_antisymm hle hp.two_le
      · rintro rfl
        exact ⟨⟨Nat.prime_two, hd, hm⟩, le_rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hp, hdvd, _⟩ hle
      exact hd (le_antisymm hle hp.two_le ▸ hdvd)
  rw [omegaLe, hfil]
  split_ifs <;> simp

/-- The period-2 average that `smoothSiteMean _ h j 2` approximates. -/
noncomputable def halfAvg (h : ℤ) (j : ℕ) : ℂ := (1 + ePhase ((h : ℝ) / (4 : ℝ) ^ j)) / 2

lemma norm_halfAvg_le_one (h : ℤ) (j : ℕ) : ‖halfAvg h j‖ ≤ 1 := by
  rw [halfAvg, norm_div, Complex.norm_ofNat]
  have h1 : ‖(1 : ℂ) + ePhase ((h : ℝ) / (4 : ℝ) ^ j)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + ePhase ((h : ℝ) / (4 : ℝ) ^ j)‖ ≤ ‖(1 : ℂ)‖ + ‖ePhase ((h : ℝ) / (4:ℝ)^j)‖ :=
          norm_add_le _ _
      _ = 2 := by rw [norm_one, norm_ePhase]; norm_num
  linarith [h1]

lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

/-- Leaf: the `y = 2` site mean is within `4/N` of the period average. -/
lemma smoothSiteMean_two_close (h : ℤ) (j : ℕ) (hj : 1 ≤ j) (N : ℕ) (hN : 0 < N) :
    ‖smoothSiteMean N h j 2 - halfAvg h j‖ ≤ 4 / N := by
  classical
  set F : ℕ → ℂ := fun n => ePhase ((h : ℝ) * omegaLe 2 (n + j) / (4 : ℝ) ^ j) with hF
  have hper : ∀ n, F (n + 2) = F n := by
    intro n
    have h1 : n + 2 + j ≠ 0 := by omega
    have h2 : n + j ≠ 0 := by omega
    have hiff : (2 ∣ n + 2 + j) ↔ (2 ∣ n + j) := by omega
    have heq : omegaLe 2 (n + 2 + j) = omegaLe 2 (n + j) := by
      rw [omegaLe_two_eq _ h1, omegaLe_two_eq _ h2]
      simp only [hiff]
    simp only [hF]
    rw [heq]
  have hb : ∀ n, ‖F n‖ ≤ 1 := fun n => le_of_eq (norm_ePhase _)
  have key := periodic_mean_close F 2 (by norm_num) hper hb N hN
  have hsum : (∑ n ∈ Finset.range 2, F n) / ((2 : ℕ) : ℂ) = halfAvg h j := by
    have hr : (∑ n ∈ Finset.range 2, F n) = F 0 + F 1 := by
      simp [Finset.sum_range_succ]
    rcases Nat.even_or_odd j with he | ho
    · have hj2 : j % 2 = 0 := Nat.even_iff.mp he
      have h0 : omegaLe 2 (0 + j) = 1 := by
        rw [omegaLe_two_eq _ (by omega), ite_eq_left (by omega)]
      have h1 : omegaLe 2 (1 + j) = 0 := by
        rw [omegaLe_two_eq _ (by omega), ite_eq_right (by omega)]
      rw [hr, hF]
      simp only [h0, h1]
      rw [halfAvg]
      norm_num [ePhase_zero]
      ring_nf
    · have hj2 : j % 2 = 1 := Nat.odd_iff.mp ho
      have h0 : omegaLe 2 (0 + j) = 0 := by
        rw [omegaLe_two_eq _ (by omega), ite_eq_right (by omega)]
      have h1 : omegaLe 2 (1 + j) = 1 := by
        rw [omegaLe_two_eq _ (by omega), ite_eq_left (by omega)]
      rw [hr, hF]
      simp only [h0, h1]
      rw [halfAvg]
      norm_num [ePhase_zero]
  have hsite : smoothSiteMean N h j 2 = (∑ n ∈ Finset.Ico N (2 * N), F n) / N := rfl
  rw [hsite, ← hsum]
  calc ‖(∑ n ∈ Finset.Ico N (2 * N), F n) / N - (∑ n ∈ Finset.range 2, F n) / ((2:ℕ):ℂ)‖
      ≤ 2 * ((2 : ℕ) : ℝ) / N := key
    _ = 4 / N := by norm_num

/-- Off the Chowla sector no `h 4^{-j}` is a half-integer. -/
lemma ePhase_ne_neg_one_of_not_chowla {h : ℤ} (hh : h ≠ 0) (hc : ¬ ChowlaSector h)
    {j : ℕ} (hj : 1 ≤ j) : ePhase ((h : ℝ) / (4 : ℝ) ^ j) ≠ -1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro heq
  set x : ℝ := (h : ℝ) / (4 : ℝ) ^ j with hx
  have hsq : ePhase (x + x) = 1 := by
    rw [ePhase_add, heq]; norm_num
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((x + x : ℝ) : ℂ)) = 1 := hsq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hcast : ((x + x : ℝ) : ℂ) = (n : ℂ) := by
    refine mul_right_cancel₀ hne ?_
    linear_combination hn
  have hreal : x + x = (n : ℝ) := by exact_mod_cast hcast
  -- `n` is odd, else `ePhase x = 1`
  have hnodd : ¬ (2 ∣ n) := by
    rintro ⟨m, hmdef⟩
    have hxm : x = (m : ℝ) := by
      rw [hmdef] at hreal
      push_cast at hreal
      linarith
    have : ePhase x = 1 := by
      rw [hxm, show ((m : ℝ)) = 0 + (m : ℤ) from by push_cast; ring, ePhase_add_int, ePhase_zero]
    rw [heq] at this
    norm_num at this
  -- `2h = n · 4^j`
  have h4 : ((4 : ℝ) ^ j) ≠ 0 := by positivity
  have hmulR : (2 : ℝ) * h = (n : ℝ) * (4 : ℝ) ^ j := by
    rw [hx] at hreal
    field_simp at hreal
    linarith
  have hmulZ : (2 : ℤ) * h = n * 4 ^ j := by exact_mod_cast hmulR
  set k : ℕ := 2 * j - 1 with hk
  have hkodd : Odd k := ⟨j - 1, by omega⟩
  have hpow : (4 : ℤ) ^ j = 2 * 2 ^ k := by
    have : (4 : ℤ) ^ j = 2 ^ (2 * j) := by
      rw [show (4 : ℤ) = 2 ^ 2 from by norm_num, ← pow_mul]
    rw [this, show 2 * j = k + 1 from by omega, pow_succ]
    ring
  have hh2 : h = n * 2 ^ k := by
    have : (2 : ℤ) * h = 2 * (n * 2 ^ k) := by rw [hmulZ, hpow]; ring
    omega
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hh2; exact hh hh2
  have hval : padicValInt 2 h = k := by
    rw [hh2, padicValInt.mul hn0 (by positivity)]
    have hz : padicValInt 2 n = 0 := by
      refine padicValInt.eq_zero_of_not_dvd ?_
      simpa using hnodd
    have hp : padicValInt 2 ((2 : ℤ) ^ k) = k := by
      rw [padicValInt, ← Nat.padicValNat_def, show ((2 : ℤ) ^ k).natAbs = 2 ^ k from by simp,
        padicValNat.prime_pow]
    rw [hz, hp, zero_add]
  exact hc (by rw [ChowlaSector, hval]; exact hkodd)

/-- Weierstrass-type product bound. -/
lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f ε : ι → ℝ)
    (hε : ∀ i ∈ s, 0 ≤ ε i) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1)
    (hlb : ∀ i ∈ s, 1 - ε i ≤ f i) :
    1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have hmem : ∀ i ∈ t, i ∈ insert a t := fun i hi => Finset.mem_insert_of_mem hi
      have hat : a ∈ insert a t := Finset.mem_insert_self a t
      have IH := ih (fun i hi => hε i (hmem i hi)) (fun i hi => h0 i (hmem i hi))
        (fun i hi => h1 i (hmem i hi)) (fun i hi => hlb i (hmem i hi))
      have hpnn : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg (fun i hi => h0 i (hmem i hi))
      have hple : (∏ i ∈ t, f i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi => h0 i (hmem i hi)) (fun i hi => h1 i (hmem i hi))
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hfa : 1 - ε a ≤ f a := hlb a hat
      have hεa : 0 ≤ ε a := hε a hat
      nlinarith [hpnn, hple, IH, hfa, hεa]

/-- Geometric tail. -/
lemma sum_quarter_pow_Ico_le (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, ((1 : ℝ) / 4) ^ j ≤ (4 / 3) * ((1 : ℝ) / 4) ^ a := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hfac : ∀ k ∈ Finset.range (b - a),
      ((1 : ℝ) / 4) ^ (a + k) = ((1:ℝ)/4) ^ a * ((1:ℝ)/4) ^ k := fun k _ => pow_add _ _ _
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range (b - a), ((1 : ℝ) / 4) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : ((1:ℝ)/4) ≠ 1),
      show ∀ x : ℝ, (x - 1) / ((1:ℝ)/4 - 1) = (4/3) * (1 - x) from fun x => by ring]
    have hp : (0 : ℝ) ≤ ((1:ℝ)/4) ^ (b - a) := by positivity
    linarith
  have hanm : (0 : ℝ) ≤ ((1:ℝ)/4) ^ a := by positivity
  nlinarith [hgeom, hanm]

/-- **N1a is a theorem at `y = 2`** off the Chowla sector. -/
theorem smoothNonvanishingAt_two {h : ℤ} (hh : h ≠ 0) (hc : ¬ ChowlaSector h) :
    SmoothNonvanishingAt h 2 := by
  classical
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have habs : (0 : ℝ) < |(h : ℝ)| := by
    have : ((h : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hh
    positivity
  -- choose the cut `j₁`
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (16 * Real.pi * |(h : ℝ)|) (by norm_num : (1:ℝ) < 4)
  set j₁ : ℕ := m + 1 with hj₁
  have hj₁1 : 1 ≤ j₁ := by omega
  have hcut : 16 * Real.pi * |(h : ℝ)| < (4 : ℝ) ^ j₁ := by
    refine hm.trans_le ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set A : ℕ → ℝ := fun j => ‖halfAvg h j‖ with hA
  have hA1 : ∀ j, A j ≤ 1 := fun j => norm_halfAvg_le_one h j
  have hA0 : ∀ j, 0 ≤ A j := fun j => norm_nonneg _
  have hApos : ∀ j, 1 ≤ j → 0 < A j := by
    intro j hj
    rw [hA]
    simp only
    rw [norm_pos_iff, halfAvg]
    intro hzero
    have : (1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j) = 0 := by
      field_simp at hzero; linear_combination hzero
    exact ePhase_ne_neg_one_of_not_chowla hh hc hj (by linear_combination this)
  set δ₀ : ℝ := ∏ j ∈ Finset.Ico 1 j₁, A j with hδ₀
  have hδ₀pos : 0 < δ₀ := by
    refine Finset.prod_pos (fun j hj => hApos j ?_)
    exact (Finset.mem_Ico.mp hj).1
  -- tail bound
  have htail : ∀ j, j₁ ≤ j → 1 - (2 * Real.pi * |(h : ℝ)|) * ((1:ℝ)/4) ^ j ≤ A j := by
    intro j hj
    have hd : ‖ePhase ((h : ℝ) / (4:ℝ)^j) - ePhase 0‖ ≤ 4 * Real.pi * |(h : ℝ) / (4:ℝ)^j - 0| :=
      norm_ePhase_sub _ _
    have h4 : (0 : ℝ) < (4:ℝ)^j := by positivity
    have habs2 : |(h : ℝ) / (4:ℝ)^j - 0| = |(h:ℝ)| * ((1:ℝ)/4)^j := by
      rw [sub_zero, abs_div, abs_of_pos h4, div_pow, one_pow]
      field_simp
    rw [ePhase_zero, habs2] at hd
    have hnorm : ‖(1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j)‖
        ≥ 2 - 4 * Real.pi * (|(h:ℝ)| * ((1:ℝ)/4)^j) := by
      have hsplit : (1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j)
          = 2 + (ePhase ((h : ℝ) / (4:ℝ)^j) - 1) := by ring
      rw [hsplit]
      have := norm_sub_norm_le (2 : ℂ) (-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1))
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h3 : ‖-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1)‖ = ‖ePhase ((h : ℝ) / (4:ℝ)^j) - 1‖ := by
        rw [norm_neg]
      have h4' : (2 : ℂ) - (-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1)) = 2 + (ePhase ((h : ℝ) / (4:ℝ)^j) - 1) := by
        ring
      rw [h2, h3, h4'] at this
      linarith [this, hd]
    rw [hA]
    simp only [halfAvg, norm_div, Complex.norm_ofNat]
    linarith [hnorm]
  -- the uniform lower bound on the head·tail product
  have hprodA : ∀ J : ℕ, j₁ ≤ J + 1 → δ₀ / 2 ≤ ∏ j ∈ Finset.Icc 1 J, A j := by
    intro J hJ
    have hIcc : Finset.Icc 1 J = Finset.Ico 1 (J + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsplit : (∏ j ∈ Finset.Ico 1 j₁, A j) * ∏ j ∈ Finset.Ico j₁ (J+1), A j
        = ∏ j ∈ Finset.Ico 1 (J+1), A j := Finset.prod_Ico_consecutive _ hj₁1 hJ
    set ε : ℕ → ℝ := fun j => (2 * Real.pi * |(h : ℝ)|) * ((1:ℝ)/4) ^ j with hε
    have hsum : ∑ j ∈ Finset.Ico j₁ (J+1), ε j ≤ 1 / 2 := by
      have h1 : ∑ j ∈ Finset.Ico j₁ (J+1), ε j
          = (2 * Real.pi * |(h : ℝ)|) * ∑ j ∈ Finset.Ico j₁ (J+1), ((1:ℝ)/4) ^ j := by
        rw [hε, ← Finset.mul_sum]
      have h2 := sum_quarter_pow_Ico_le j₁ (J+1)
      have hq : ((1:ℝ)/4) ^ j₁ = 1 / (4:ℝ)^j₁ := by
        rw [div_pow, one_pow]
      have h4pos : (0 : ℝ) < (4:ℝ)^j₁ := by positivity
      have hkey : (2 * Real.pi * |(h : ℝ)|) * ((4/3) * ((1:ℝ)/4) ^ j₁) ≤ 1 / 2 := by
        have h5 : (2 * Real.pi * |(h : ℝ)|) * ((4/3) * (1 / (4:ℝ)^j₁))
            = (8/3) * (Real.pi * |(h : ℝ)|) / (4:ℝ)^j₁ := by
          field_simp; ring
        rw [hq, h5, div_le_iff₀ h4pos]
        nlinarith [hcut, hpi, habs]
      have hcoef : (0:ℝ) ≤ 2 * Real.pi * |(h : ℝ)| := by positivity
      calc ∑ j ∈ Finset.Ico j₁ (J+1), ε j
          = (2 * Real.pi * |(h : ℝ)|) * ∑ j ∈ Finset.Ico j₁ (J+1), ((1:ℝ)/4) ^ j := h1
        _ ≤ (2 * Real.pi * |(h : ℝ)|) * ((4/3) * ((1:ℝ)/4) ^ j₁) := by
              exact mul_le_mul_of_nonneg_left h2 hcoef
        _ ≤ 1 / 2 := hkey
    have htailprod : (1:ℝ)/2 ≤ ∏ j ∈ Finset.Ico j₁ (J+1), A j := by
      have := one_sub_sum_le_prod (Finset.Ico j₁ (J+1)) A ε
        (fun i _ => by rw [hε]; positivity) (fun i _ => hA0 i) (fun i _ => hA1 i)
        (fun i hi => htail i (Finset.mem_Ico.mp hi).1)
      linarith [this, hsum]
    rw [hIcc, ← hsplit]
    have hδ₀nn : 0 ≤ δ₀ := hδ₀pos.le
    rw [← hδ₀]
    nlinarith [htailprod, hδ₀pos]
  -- transfer to the site means
  refine ⟨δ₀ / 4, by positivity, ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, 4 * (windowJ N : ℝ) / N ≤ δ₀ / 4 := by
    have hlim : Tendsto (fun N : ℕ => 4 * ((windowJ N : ℝ) / N)) atTop (𝓝 0) := by
      simpa using windowJ_div_tendsto_zero.const_mul (4 : ℝ)
    refine (hlim.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < δ₀ / 4))).mono ?_
    intro N hN
    calc 4 * (windowJ N : ℝ) / N = 4 * ((windowJ N : ℝ) / N) := by ring
      _ ≤ δ₀ / 4 := hN.le
  filter_upwards [hsmall, tendsto_windowJ.eventually_ge_atTop j₁, eventually_gt_atTop 0]
    with N hNsmall hNJ hN0
  set J := windowJ N with hJ
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hdiff : ‖(∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2) - ∏ j ∈ Finset.Icc 1 J, halfAvg h j‖
      ≤ (Finset.Icc 1 J).card * (4 / N) := by
    refine norm_prod_sub_prod_le _ _ _ _ (by positivity)
      (fun j _ => norm_smoothSiteMean_le_one N h j 2) (fun j _ => norm_halfAvg_le_one h j)
      (fun j hj => smoothSiteMean_two_close h j (Finset.mem_Icc.mp hj).1 N hN0)
  have hcard : ((Finset.Icc 1 J).card : ℝ) ≤ (J : ℝ) := by
    rw [Nat.card_Icc]
    simp
  have hprodnorm : ∏ j ∈ Finset.Icc 1 J, ‖smoothSiteMean N h j 2‖
      = ‖∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2‖ := by
    rw [norm_prod]
  have hAprod : ‖∏ j ∈ Finset.Icc 1 J, halfAvg h j‖ = ∏ j ∈ Finset.Icc 1 J, A j := by
    rw [norm_prod]
  have hlow : δ₀ / 2 ≤ ∏ j ∈ Finset.Icc 1 J, A j := hprodA J (by omega)
  have hstep := norm_sub_norm_le (∏ j ∈ Finset.Icc 1 J, halfAvg h j)
    (∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2)
  rw [hprodnorm]
  have hdiff' : ‖(∏ j ∈ Finset.Icc 1 J, halfAvg h j) - ∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2‖
      ≤ (J : ℝ) * (4 / N) := by
    rw [norm_sub_rev]
    exact hdiff.trans (by nlinarith [hcard, (by positivity : (0:ℝ) ≤ 4 / N)])
  have hJN : (J : ℝ) * (4 / N) ≤ δ₀ / 4 := by
    have : (J : ℝ) * (4 / N) = 4 * (J : ℝ) / N := by ring
    rw [this]; exact hNsmall
  rw [hAprod] at hstep
  linarith [hstep, hdiff', hlow, hJN]

/-! ### The site half of N1a′ is an exact identity

At `y = 2` the smooth phase at one site takes only the two values `1` (odd argument) and
`ζ_j = e(h 4^{-j})` (even argument), so the site covariance can be computed exactly: it is
`(ζ_j − 1)` times the discrepancy between the rough mean over the whole window and its restriction
to the odd residue.  No analysis enters.  Since `‖ζ_j − 1‖ ≤ 2π|h| 4^{-j}`, the per-site errors are
geometrically small in `j`, which is what makes the `J`-uniformity of `SmoothRoughDecoupling`
cheap.  See `PROBE-2026-09-20-smooth-rough-decoupling.md`. -/

/-- The rough phase at one site. -/
noncomputable def roughPhase (h : ℤ) (j n : ℕ) : ℂ :=
  ePhase ((h : ℝ) * omegaAbove 2 (n + j) / (4 : ℝ) ^ j)

/-- The full phase splits into the two-valued smooth factor and the rough phase. -/
lemma fullPhase_eq (h : ℤ) (j n : ℕ) (hj : 1 ≤ j) :
    ePhase ((h : ℝ) * omegaR (n + j) / (4 : ℝ) ^ j)
      = (if 2 ∣ n + j then ePhase ((h : ℝ) / (4:ℝ)^j) else 1) * roughPhase h j n := by
  have hne : n + j ≠ 0 := by omega
  have hsplit : (h : ℝ) * omegaR (n + j) / (4:ℝ)^j
      = (h : ℝ) * omegaLe 2 (n + j) / (4:ℝ)^j + (h : ℝ) * omegaAbove 2 (n + j) / (4:ℝ)^j := by
    rw [omegaR_eq_omegaLe_add_omegaAbove 2 (n + j)]; ring
  rw [hsplit, ePhase_add, roughPhase]
  congr 1
  rw [omegaLe_two_eq _ hne]
  by_cases hd : 2 ∣ n + j
  · rw [ite_eq_left hd, ite_eq_left hd]; norm_num
  · rw [ite_eq_right hd, ite_eq_right hd]; norm_num [ePhase_zero]

/-- **The covariance of a two-valued factor is exact.**  If `s n = a` on `p` and `b` off `p`,
then `𝔼[s·r] − 𝔼[s]𝔼[r] = (a − b)(c_¬p Σ_p r − c_p Σ_¬p r)/N²`.  No hypothesis on `r`. -/
theorem twoValued_covariance (N : ℕ) (hN : 0 < N) (p : ℕ → Prop) [DecidablePred p]
    (a b : ℂ) (r : ℕ → ℂ) :
    (∑ n ∈ Finset.Ico N (2*N), (if p n then a else b) * r n) / N
      - ((∑ n ∈ Finset.Ico N (2*N), (if p n then a else b)) / N)
        * ((∑ n ∈ Finset.Ico N (2*N), r n) / N)
      = (a - b) * ((((Finset.Ico N (2*N)).filter (fun n => ¬ p n)).card : ℂ)
            * (∑ n ∈ (Finset.Ico N (2*N)).filter p, r n)
          - (((Finset.Ico N (2*N)).filter p).card : ℂ)
            * (∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ p n), r n)) / (N:ℂ)^2 := by
  classical
  set S : Finset ℕ := Finset.Ico N (2*N) with hS
  set Se : ℂ := ∑ n ∈ S.filter p, r n with hSe
  set So : ℂ := ∑ n ∈ S.filter (fun n => ¬ p n), r n with hSo
  set ce : ℂ := ((S.filter p).card : ℂ) with hce
  set co : ℂ := ((S.filter (fun n => ¬ p n)).card : ℂ) with hco
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ce + co = (N : ℂ) := by
    rw [hce, hco, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, hS, Nat.card_Ico]
    congr 1
    omega
  have h1 : ∑ n ∈ S, (if p n then a else b) * r n = a * Se + b * So := by
    rw [← Finset.sum_filter_add_sum_filter_not S p]
    rw [hSe, hSo, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun n hn => by rw [ite_eq_left (Finset.mem_filter.mp hn).2])
    · exact Finset.sum_congr rfl (fun n hn => by rw [ite_eq_right (Finset.mem_filter.mp hn).2])
  have h2 : ∑ n ∈ S, (if p n then a else b) = a * ce + b * co := by
    rw [← Finset.sum_filter_add_sum_filter_not S p]
    congr 1
    · rw [hce, Finset.sum_congr rfl (fun n hn => by
        rw [ite_eq_left (Finset.mem_filter.mp hn).2]), Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [hco, Finset.sum_congr rfl (fun n hn => by
        rw [ite_eq_right (Finset.mem_filter.mp hn).2]), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ∑ n ∈ S, r n = Se + So := by
    rw [← Finset.sum_filter_add_sum_filter_not S p]
  rw [h1, h2, h3, ← hcard]
  have hsum0 : ce + co ≠ 0 := by rw [hcard]; exact hNC
  field_simp
  ring

/-- **Exact site covariance**.  With `ζ = e(h 4^{-j})`, `cₑ`/`c_o` the number of even/odd
arguments and `Sₑ`/`S_o` the corresponding rough sums, the one-site covariance is
`(ζ − 1)(c_o Sₑ − cₑ S_o)/N²`. -/
theorem fullSiteMean_covariance_identity (N : ℕ) (h : ℤ) (j : ℕ) (hj : 1 ≤ j) (hN : 0 < N) :
    fullSiteMean N h j - smoothSiteMean N h j 2 * roughSiteMean N h j 2
      = (ePhase ((h:ℝ)/(4:ℝ)^j) - 1)
        * ((((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j), roughPhase h j n
            - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n)
        / (N : ℂ)^2 := by
  classical
  set S : Finset ℕ := Finset.Ico N (2*N) with hS
  set ζ : ℂ := ePhase ((h:ℝ)/(4:ℝ)^j) with hζ
  set Se : ℂ := ∑ n ∈ S.filter (fun n => 2 ∣ n + j), roughPhase h j n with hSe
  set So : ℂ := ∑ n ∈ S.filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n with hSo
  set ce : ℂ := ((S.filter (fun n => 2 ∣ n + j)).card : ℂ) with hce
  set co : ℂ := ((S.filter (fun n => ¬ 2 ∣ n + j)).card : ℂ) with hco
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ce + co = (N : ℂ) := by
    rw [hce, hco, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, hS, Nat.card_Ico]
    congr 1
    omega
  -- the three window sums
  have hfull : ∑ n ∈ S, ePhase ((h : ℝ) * omegaR (n + j) / (4 : ℝ) ^ j) = ζ * Se + So := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => 2 ∣ n + j)]
    rw [hSe, hSo, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [fullPhase_eq h j n hj, ite_eq_left (Finset.mem_filter.mp hn).2]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [fullPhase_eq h j n hj, ite_eq_right (Finset.mem_filter.mp hn).2, one_mul]
  have hsmooth : ∑ n ∈ S, ePhase ((h : ℝ) * omegaLe 2 (n + j) / (4 : ℝ) ^ j) = ζ * ce + co := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => 2 ∣ n + j)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [hce, Finset.sum_congr rfl (fun n hn => ?_), Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hne : n + j ≠ 0 := by omega
      rw [omegaLe_two_eq _ hne, ite_eq_left (Finset.mem_filter.mp hn).2]
      norm_num [hζ]
    · rw [hco, Finset.sum_congr rfl (fun n hn => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : n + j ≠ 0 := by omega
      rw [omegaLe_two_eq _ hne, ite_eq_right (Finset.mem_filter.mp hn).2]
      norm_num [ePhase_zero]
  have hrough : ∑ n ∈ S, roughPhase h j n = Se + So := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => 2 ∣ n + j)]
  have hf : fullSiteMean N h j = (ζ * Se + So) / N := by rw [fullSiteMean, ← hS, hfull]
  have hs : smoothSiteMean N h j 2 = (ζ * ce + co) / N := by rw [smoothSiteMean, ← hS, hsmooth]
  have hr : roughSiteMean N h j 2 = (Se + So) / N := by
    rw [roughSiteMean, ← hS, ← hrough]
    rfl
  have hsum0 : ce + co ≠ 0 := by rw [hcard]; exact hNC
  rw [hf, hs, hr, ← hcard]
  field_simp
  ring

/-- The covariance in "mean minus conditional mean" form: `(ζ − 1)·(c_o/N)·(E r − E[r | odd])`,
divided out.  Bound form: the covariance is at most `‖ζ − 1‖` times the odd-residue discrepancy. -/
theorem norm_fullSiteMean_covariance_le (N : ℕ) (h : ℤ) (j : ℕ) (hj : 1 ≤ j) (hN : 0 < N) :
    ‖fullSiteMean N h j - smoothSiteMean N h j 2 * roughSiteMean N h j 2‖
      ≤ 4 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4) ^ j
        * (‖(((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j), roughPhase h j n
            - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n‖
           / (N : ℝ)^2) := by
  classical
  rw [fullSiteMean_covariance_identity N h j hj hN, norm_div, norm_mul]
  have hz : ‖ePhase ((h:ℝ)/(4:ℝ)^j) - 1‖ ≤ 4 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4) ^ j := by
    have hd : ‖ePhase ((h : ℝ) / (4:ℝ)^j) - ePhase 0‖ ≤ 4 * Real.pi * |(h : ℝ) / (4:ℝ)^j - 0| :=
      norm_ePhase_sub _ _
    have h4 : (0 : ℝ) < (4:ℝ)^j := by positivity
    have habs2 : |(h : ℝ) / (4:ℝ)^j - 0| = |(h:ℝ)| * ((1:ℝ)/4)^j := by
      rw [sub_zero, abs_div, abs_of_pos h4, div_pow, one_pow]
      field_simp
    rw [ePhase_zero, habs2] at hd
    linarith [hd]
  have hden : ‖((N : ℂ)^2)‖ = (N : ℝ)^2 := by
    rw [norm_pow, Complex.norm_natCast]
  rw [hden]
  have hd2 : (0:ℝ) < (N:ℝ)^2 := by
    have hNR : (0:ℝ) < N := by exact_mod_cast hN
    positivity
  rw [show 4 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4) ^ j
        * (‖(((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j), roughPhase h j n
            - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n‖
           / (N : ℝ)^2)
      = (4 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4) ^ j)
        * ‖(((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j), roughPhase h j n
            - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ)
              * ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n‖
        / (N : ℝ)^2 from by ring]
  gcongr

/-! ### Relative telescoping -/

/-- `∏(1+εᵢ) ≤ 1 + 2∑εᵢ` when `∑εᵢ ≤ 1/2`. -/
lemma prod_one_add_le {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hsum : ∑ i ∈ s, ε i ≤ 1/2) : ∏ i ∈ s, (1 + ε i) ≤ 1 + 2 * ∑ i ∈ s, ε i := by
  classical
  revert hsum
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a t ha ih =>
      intro hsum
      rw [Finset.prod_insert ha, Finset.sum_insert ha] at *
      have hSt : (0:ℝ) ≤ ∑ i ∈ t, ε i := Finset.sum_nonneg (fun i _ => hε i)
      have hSt2 : ∑ i ∈ t, ε i ≤ 1/2 := by linarith [hε a]
      have IH := ih hSt2
      have hprodnn : (0:ℝ) ≤ ∏ i ∈ t, (1 + ε i) :=
        Finset.prod_nonneg (fun i _ => by linarith [hε i])
      nlinarith [hε a, IH, hSt, hprodnn]

/-- Relative telescoping: if each factor differs from `f i` by at most `εᵢ‖f i‖`, the products
differ by at most `(∏(1+εᵢ) − 1)∏‖f i‖`. -/
lemma norm_prod_sub_prod_rel {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (ε : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i) (hd : ∀ i ∈ s, ‖f i - g i‖ ≤ ε i * ‖f i‖) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ((∏ i ∈ s, (1 + ε i)) - 1) * ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have hd' : ∀ i ∈ t, ‖f i - g i‖ ≤ ε i * ‖f i‖ :=
        fun i hi => hd i (Finset.mem_insert_of_mem hi)
      have IH := ih hd'
      have hat : a ∈ insert a t := Finset.mem_insert_self a t
      set P : ℝ := ∏ i ∈ t, (1 + ε i) with hP
      set F : ℝ := ∏ i ∈ t, ‖f i‖ with hF
      have hFnn : 0 ≤ F := Finset.prod_nonneg (fun i _ => norm_nonneg _)
      have hPnn : 1 ≤ P := by
        rw [hP]
        calc (1:ℝ) = ∏ i ∈ t, (1:ℝ) := by simp
          _ ≤ ∏ i ∈ t, (1 + ε i) :=
              Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => by linarith [hε i])
      have hgt : ‖∏ i ∈ t, g i‖ ≤ P * F := by
        have h1 : ‖∏ i ∈ t, g i‖ ≤ ‖∏ i ∈ t, f i‖ + ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ := by
          have := norm_sub_norm_le (∏ i ∈ t, g i) (∏ i ∈ t, f i)
          have h2 : ‖(∏ i ∈ t, g i) - ∏ i ∈ t, f i‖ = ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ :=
            norm_sub_rev _ _
          rw [h2] at this
          linarith
        have h3 : ‖∏ i ∈ t, f i‖ = F := by rw [hF, norm_prod]
        rw [h3] at h1
        linarith [IH, h1]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.prod_insert ha]
      have hsplit : (f a * ∏ i ∈ t, f i) - g a * ∏ i ∈ t, g i
          = f a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) + (f a - g a) * ∏ i ∈ t, g i := by ring
      have hbound : ‖(f a * ∏ i ∈ t, f i) - g a * ∏ i ∈ t, g i‖
          ≤ ‖f a‖ * ((P - 1) * F) + (ε a * ‖f a‖) * (P * F) := by
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul]
        have hda := hd a hat
        have hεa : (0:ℝ) ≤ ε a * ‖f a‖ := mul_nonneg (hε a) (norm_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left IH (norm_nonneg _))
          (mul_le_mul hda hgt (norm_nonneg _) hεa)
      have hfa : 0 ≤ ‖f a‖ := norm_nonneg _
      calc ‖(f a * ∏ i ∈ t, f i) - g a * ∏ i ∈ t, g i‖
          ≤ ‖f a‖ * ((P - 1) * F) + (ε a * ‖f a‖) * (P * F) := hbound
        _ = ((1 + ε a) * P - 1) * (‖f a‖ * F) := by ring
      
/-! ### The window half of N1a′ is the *same* identity

At `y = 2` the smooth *window* phase is two-valued too: `[2 ∣ n+j+1]` alternates with `j`, so
`smoothTail 2 J n` depends on `n` only through its parity.  Both halves of
`SmoothRoughDecoupling` at `y = 2` are therefore instances of `twoValued_covariance`, and the
whole node collapses to a single quantity: the even/odd discrepancy of the rough phase. -/

/-- The value of `smoothTail 2 J` at even arguments. -/
noncomputable def tailEven (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (if 2 ∣ (j + 1) then (1:ℝ) else 0) / (4:ℝ) ^ (j + 1)
/-- The value of `smoothTail 2 J` at odd arguments. -/
noncomputable def tailOdd (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (if ¬ 2 ∣ (j + 1) then (1:ℝ) else 0) / (4:ℝ) ^ (j + 1)

lemma smoothTail_two_eq (J n : ℕ) :
    smoothTail 2 J n = if 2 ∣ n then tailEven J else tailOdd J := by
  by_cases hn : 2 ∣ n
  · rw [ite_eq_left hn, smoothTail, tailEven]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [omegaLe_two_eq _ (by omega)]
    have hiff : (2 ∣ n + j + 1) ↔ (2 ∣ (j + 1)) := by omega
    by_cases hd : 2 ∣ (j + 1)
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]; norm_num
    · rw [ite_eq_right (fun hx => hd (hiff.mp hx)), ite_eq_right hd]; norm_num
  · rw [ite_eq_right hn, smoothTail, tailOdd]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [omegaLe_two_eq _ (by omega)]
    have hiff : (2 ∣ n + j + 1) ↔ ¬ (2 ∣ (j + 1)) := by omega
    by_cases hd : 2 ∣ (j + 1)
    · rw [ite_eq_right (fun hx => (hiff.mp hx) hd), ite_eq_right (not_not_intro hd)]; norm_num
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]; norm_num

/-- **Exact window covariance** at `y = 2`. -/
theorem fullWindowMean_covariance_identity (N J : ℕ) (h : ℤ) (hN : 0 < N) :
    fullWindowMean N J h - smoothWindowMean N J h 2 * roughWindowMean N J h 2
      = (ePhase ((h:ℝ) * tailEven J) - ePhase ((h:ℝ) * tailOdd J))
        * ((((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n)).card : ℂ)
            * (∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n),
                ePhase ((h:ℝ) * roughTail 2 J n))
          - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n)).card : ℂ)
            * (∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n),
                ePhase ((h:ℝ) * roughTail 2 J n))) / (N:ℂ)^2 := by
  classical
  set a : ℂ := ePhase ((h:ℝ) * tailEven J) with ha
  set b : ℂ := ePhase ((h:ℝ) * tailOdd J) with hb
  set r : ℕ → ℂ := fun n => ePhase ((h:ℝ) * roughTail 2 J n) with hr
  have hsmoothphase : ∀ n, ePhase ((h:ℝ) * smoothTail 2 J n) = if 2 ∣ n then a else b := by
    intro n
    rw [smoothTail_two_eq]
    by_cases hn : 2 ∣ n
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
  have hfull : fullWindowMean N J h
      = (∑ n ∈ Finset.Ico N (2*N), (if 2 ∣ n then a else b) * r n) / N := by
    rw [fullWindowMean]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [ePhase_truncTail_factor 2 J n h, hsmoothphase n]
  have hsm : smoothWindowMean N J h 2
      = (∑ n ∈ Finset.Ico N (2*N), (if 2 ∣ n then a else b)) / N := by
    rw [smoothWindowMean]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => hsmoothphase n)
  have hro : roughWindowMean N J h 2 = (∑ n ∈ Finset.Ico N (2*N), r n) / N := rfl
  rw [hfull, hsm, hro]
  exact twoValued_covariance N hN (fun n => 2 ∣ n) a b r

/-! ### N1a′ at `y = 2` reduces to a single parity-discrepancy node -/

/-- The even/odd discrepancy of a phase `r` over `[N,2N)`, with the parity taken at `n + j`. -/
noncomputable def parityDisc (N j : ℕ) (r : ℕ → ℂ) : ℂ :=
  ((((Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j)).card : ℂ))
      * (∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j), r n)
    - ((((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ))
      * (∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => ¬ 2 ∣ n + j), r n)

lemma site_covariance_parityDisc (N : ℕ) (h : ℤ) (j : ℕ) (hj : 1 ≤ j) (hN : 0 < N) :
    fullSiteMean N h j - smoothSiteMean N h j 2 * roughSiteMean N h j 2
      = (ePhase ((h:ℝ)/(4:ℝ)^j) - 1) * parityDisc N j (roughPhase h j) / (N:ℂ)^2 := by
  rw [fullSiteMean_covariance_identity N h j hj hN, parityDisc]

lemma window_covariance_parityDisc (N J : ℕ) (h : ℤ) (hN : 0 < N) :
    fullWindowMean N J h - smoothWindowMean N J h 2 * roughWindowMean N J h 2
      = (ePhase ((h:ℝ) * tailEven J) - ePhase ((h:ℝ) * tailOdd J))
        * parityDisc N 0 (fun n => ePhase ((h:ℝ) * roughTail 2 J n)) / (N:ℂ)^2 := by
  rw [fullWindowMean_covariance_identity N J h hN, parityDisc]
  simp only [Nat.add_zero]

/-- **New node, strictly weaker than N1a′**: the rough phase carries no parity bias beyond
`O(1/log N)`, measured relative to the full site means.  By the two exact covariance identities
this is *equivalent* to `SmoothRoughDecouplingAt h 2` (the forward direction is proved below).
The `1/4^j` gain in the site identity makes the `J`-uniformity automatic. -/
def ParityDiscrepancy (h : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (∀ j, 1 ≤ j → ‖parityDisc N j (roughPhase h j)‖
        ≤ C / Real.log N * ((N:ℝ)^2 * ‖fullSiteMean N h j‖))
    ∧ ‖parityDisc N 0 (fun n => ePhase ((h:ℝ) * roughTail 2 (windowJ N) n))‖
        ≤ C / Real.log N * ((N:ℝ)^2 * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖fullSiteMean N h j‖)

set_option maxHeartbeats 1000000 in
/-- **The reduction**: `ParityDiscrepancy h → SmoothRoughDecouplingAt h 2`. -/
theorem smoothRoughDecouplingAt_two_of_parity {h : ℤ} (hP : ParityDiscrepancy h) :
    SmoothRoughDecouplingAt h 2 := by
  classical
  obtain ⟨C, hev⟩ := hP
  set K : ℝ := 4 * Real.pi * |(h : ℝ)| with hK
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  refine ⟨2 * |C| + 2 * K * |C|, ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, K * |C| / Real.log N / 3 ≤ 1/2 := by
    have hlim : Tendsto (fun N : ℕ => K * |C| / Real.log N / 3) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have h0 := (this.inv_tendsto_atTop.const_mul (K * |C|)).div_const 3
      rw [mul_zero, zero_div] at h0
      exact h0.congr (fun N => by simp only [Pi.inv_apply]; ring)
    exact (hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))).mono
      (fun N hN => hN.le)
  filter_upwards [hev, hsmall, eventually_ge_atTop 3] with N hN hNsmall hN3
  set J := windowJ N with hJ
  have hN0 : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have hN3R : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
  have hlogN : (1:ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogpos : (0:ℝ) < Real.log N := by linarith
  set F : ℝ := ∏ j ∈ Finset.Icc 1 J, ‖fullSiteMean N h j‖ with hF
  have hFnn : 0 ≤ F := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hN2 : (0:ℝ) < (N:ℝ)^2 := by positivity
  have hNC2 : ‖((N:ℂ)^2)‖ = (N:ℝ)^2 := by rw [norm_pow, Complex.norm_natCast]
  -- upgrade the hypothesis constant to `|C|`
  have hsite : ∀ j, 1 ≤ j → ‖parityDisc N j (roughPhase h j)‖
      ≤ |C| / Real.log N * ((N:ℝ)^2 * ‖fullSiteMean N h j‖) := by
    intro j hj
    refine (hN.1 j hj).trans ?_
    have h1 : C / Real.log N ≤ |C| / Real.log N :=
      div_le_div_of_nonneg_right (le_abs_self C) hlogpos.le
    have h2 : (0:ℝ) ≤ (N:ℝ)^2 * ‖fullSiteMean N h j‖ := by positivity
    exact mul_le_mul_of_nonneg_right h1 h2
  have hwin : ‖parityDisc N 0 (fun n => ePhase ((h:ℝ) * roughTail 2 J n))‖
      ≤ |C| / Real.log N * ((N:ℝ)^2 * F) := by
    refine hN.2.trans ?_
    have h1 : C / Real.log N ≤ |C| / Real.log N :=
      div_le_div_of_nonneg_right (le_abs_self C) hlogpos.le
    have h2 : (0:ℝ) ≤ (N:ℝ)^2 * F := by positivity
    exact mul_le_mul_of_nonneg_right h1 h2
  constructor
  · -- window half
    rw [window_covariance_parityDisc N J h hN0, norm_div, norm_mul, hNC2]
    have hab : ‖ePhase ((h:ℝ) * tailEven J) - ePhase ((h:ℝ) * tailOdd J)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_ePhase, norm_ePhase]; norm_num
    have hdnn : (0:ℝ) ≤ ‖parityDisc N 0 (fun n => ePhase ((h:ℝ) * roughTail 2 J n))‖ :=
      norm_nonneg _
    rw [div_le_iff₀ hN2]
    have hstep : ‖ePhase ((h:ℝ) * tailEven J) - ePhase ((h:ℝ) * tailOdd J)‖
        * ‖parityDisc N 0 (fun n => ePhase ((h:ℝ) * roughTail 2 J n))‖
        ≤ 2 * (|C| / Real.log N * ((N:ℝ)^2 * F)) :=
      mul_le_mul hab hwin hdnn (by norm_num)
    have hfin : 2 * (|C| / Real.log N * ((N:ℝ)^2 * F))
        ≤ (2 * |C| + 2 * K * |C|) / Real.log N * F * (N:ℝ)^2 := by
      have hKC : (0:ℝ) ≤ 2 * K * |C| := by positivity
      rw [show 2 * (|C| / Real.log N * ((N:ℝ)^2 * F)) = (2 * |C| * ((N:ℝ)^2 * F)) / Real.log N
          from by ring,
        show (2 * |C| + 2 * K * |C|) / Real.log N * F * (N:ℝ)^2
          = ((2 * |C| + 2 * K * |C|) * ((N:ℝ)^2 * F)) / Real.log N from by ring]
      gcongr
      nlinarith [hFnn, hN2, hKC, abs_nonneg C]
    linarith [hstep, hfin]
  · -- site half
    set ε : ℕ → ℝ := fun j => K * ((1:ℝ)/4)^j * (|C| / Real.log N) with hε
    have hεnn : ∀ j, 0 ≤ ε j := by
      intro j; rw [hε]; positivity
    have hper : ∀ j ∈ Finset.Icc 1 J,
        ‖fullSiteMean N h j - smoothSiteMean N h j 2 * roughSiteMean N h j 2‖
          ≤ ε j * ‖fullSiteMean N h j‖ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [site_covariance_parityDisc N h j hj1 hN0, norm_div, norm_mul, hNC2, div_le_iff₀ hN2]
      have hz : ‖ePhase ((h:ℝ)/(4:ℝ)^j) - 1‖ ≤ K * ((1:ℝ)/4)^j := by
        have hd : ‖ePhase ((h : ℝ) / (4:ℝ)^j) - ePhase 0‖ ≤ 4 * Real.pi * |(h : ℝ) / (4:ℝ)^j - 0| :=
          norm_ePhase_sub _ _
        have h4 : (0 : ℝ) < (4:ℝ)^j := by positivity
        have habs2 : |(h : ℝ) / (4:ℝ)^j - 0| = |(h:ℝ)| * ((1:ℝ)/4)^j := by
          rw [sub_zero, abs_div, abs_of_pos h4, div_pow, one_pow]
          field_simp
        rw [ePhase_zero, habs2] at hd
        rw [hK]; linarith [hd]
      have hdnn : (0:ℝ) ≤ ‖parityDisc N j (roughPhase h j)‖ := norm_nonneg _
      have hstep : ‖ePhase ((h:ℝ)/(4:ℝ)^j) - 1‖ * ‖parityDisc N j (roughPhase h j)‖
          ≤ (K * ((1:ℝ)/4)^j) * (|C| / Real.log N * ((N:ℝ)^2 * ‖fullSiteMean N h j‖)) :=
        mul_le_mul hz (hsite j hj1) hdnn (by positivity)
      have : (K * ((1:ℝ)/4)^j) * (|C| / Real.log N * ((N:ℝ)^2 * ‖fullSiteMean N h j‖))
          = ε j * ‖fullSiteMean N h j‖ * (N:ℝ)^2 := by rw [hε]; ring
      linarith [hstep, this.le, this.ge]
    have hprodsplit : (∏ j ∈ Finset.Icc 1 J, smoothSiteMean N h j 2)
        * ∏ j ∈ Finset.Icc 1 J, roughSiteMean N h j 2
        = ∏ j ∈ Finset.Icc 1 J, (smoothSiteMean N h j 2 * roughSiteMean N h j 2) := by
      rw [Finset.prod_mul_distrib]
    rw [hprodsplit]
    have htel := norm_prod_sub_prod_rel (Finset.Icc 1 J) (fun j => fullSiteMean N h j)
      (fun j => smoothSiteMean N h j 2 * roughSiteMean N h j 2) ε hεnn hper
    have hsumε : ∑ j ∈ Finset.Icc 1 J, ε j ≤ K * |C| / Real.log N / 3 := by
      have hIcc : Finset.Icc 1 J = Finset.Ico 1 (J+1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hfac : ∑ j ∈ Finset.Icc 1 J, ε j
          = (K * (|C| / Real.log N)) * ∑ j ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^j := by
        rw [hIcc, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [hε]; ring)
      have hg := sum_quarter_pow_Ico_le 1 (J+1)
      have hcoef : (0:ℝ) ≤ K * (|C| / Real.log N) := by positivity
      have : (K * (|C| / Real.log N)) * ∑ j ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^j
          ≤ (K * (|C| / Real.log N)) * ((4/3) * ((1:ℝ)/4)^1) :=
        mul_le_mul_of_nonneg_left hg hcoef
      rw [hfac]
      calc (K * (|C| / Real.log N)) * ∑ j ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^j
          ≤ (K * (|C| / Real.log N)) * ((4/3) * ((1:ℝ)/4)^1) := this
        _ = K * |C| / Real.log N / 3 := by ring
    have hsum2 : ∑ j ∈ Finset.Icc 1 J, ε j ≤ 1/2 := le_trans hsumε hNsmall
    have hpr := prod_one_add_le (Finset.Icc 1 J) ε hεnn hsum2
    have hFeq : ∏ j ∈ Finset.Icc 1 J, ‖fullSiteMean N h j‖ = F := hF.symm
    have hfin : ((∏ j ∈ Finset.Icc 1 J, (1 + ε j)) - 1) * F
        ≤ (2 * |C| + 2 * K * |C|) / Real.log N * F := by
      have h1 : (∏ j ∈ Finset.Icc 1 J, (1 + ε j)) - 1 ≤ 2 * ∑ j ∈ Finset.Icc 1 J, ε j := by
        linarith [hpr]
      have h2 : 2 * ∑ j ∈ Finset.Icc 1 J, ε j ≤ 2 * (K * |C| / Real.log N / 3) := by
        linarith [hsumε]
      have h3 : 2 * (K * |C| / Real.log N / 3) ≤ (2 * |C| + 2 * K * |C|) / Real.log N := by
        rw [show 2 * (K * |C| / Real.log N / 3) = (2 * K * |C| / 3) / Real.log N from by ring]
        gcongr
        nlinarith [abs_nonneg C, hKnn]
      nlinarith [hFnn, h1, h2, h3]
    rw [hFeq] at htel
    linarith [htel, hfin]

/-- **Wiring, N1a discharged**: on the non-Chowla sector the only open inputs are
`RoughIndependenceAt h 2` and `SmoothRoughDecoupling h`. -/
theorem crtConstantSched_of_roughAt_notChowla {h : ℤ} (hh : h ≠ 0) (hc : ¬ ChowlaSector h)
    (hR : RoughIndependenceAt h 2) (hD : SmoothRoughDecoupling h) : CRTConstantSched h :=
  crtConstantSched_of_roughAt hR (smoothRoughDecouplingAt_of_decoupling hD le_rfl)
    (smoothNonvanishingAt_two hh hc)

/-- **Headline wiring with N1a discharged**: `SmoothNonvanishing` is gone from the hypotheses. -/
theorem isNormal_G4_of_roughAt
    (hSD : ∀ h : ℤ, h ≠ 0 → ¬ ChowlaSector h →
      RoughIndependenceAt h 2 ∧ SmoothRoughDecoupling h)
    (hCh : ∀ h : ℤ, h ≠ 0 → ChowlaSector h → WindowDecay h)
    (hSite : SiteDecayFull) : IsNormal 4 (primeLambertAtBase 4) := by
  refine isNormal_G4_of_windowDecay (fun h hh => ?_)
  by_cases hc : ChowlaSector h
  · exact hCh h hh hc
  · obtain ⟨hR, hD⟩ := hSD h hh hc
    exact fullWindowMean_tendsto_zero_of_sched
      (crtConstantSched_of_roughAt_notChowla hh hc hR hD) hSite hh

/-! ### `parityDisc` is a scale difference

`ω_{>2}` does not see the factor 2, so the rough phase satisfies `ρ(2m) = ρ(m)`: summing it over
the *even* arguments of a window is the same as summing it over a window at half the scale.  The
parity discrepancy is therefore not an oscillating sum at all — it measures how much the rough
mean changes when the scale is halved. -/

lemma omegaAbove_two_double (m : ℕ) (hm : m ≠ 0) : omegaAbove 2 (2 * m) = omegaAbove 2 m := by
  classical
  rw [omegaAbove, omegaAbove]
  congr 1
  rw [Nat.primeFactors_mul (by norm_num) hm, Finset.filter_union]
  have h2 : (Nat.primeFactors 2).filter (fun p => 2 < p) = ∅ := by
    rw [Nat.Prime.primeFactors Nat.prime_two]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    omega
  rw [h2, Finset.empty_union]

/-- Sum of `ρ(n+j)` over a window, reindexed to a sum over the shifted window. -/
lemma sum_shift (N j : ℕ) (ρ : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.Ico N (2*N)).filter (fun n => P (n+j)), ρ (n+j)
      = ∑ m ∈ (Finset.Ico (N+j) (2*N+j)).filter P, ρ m := by
  classical
  refine Finset.sum_nbij' (fun n => n + j) (fun m => m - j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : m - j + j = m := by omega
    rw [this]; exact hm.2
  · intro n hn; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    omega
  · intro n _; rfl

/-- The even arguments of a window are a window at half the scale. -/
lemma sum_even_eq_half (A B : ℕ) (hA : 1 ≤ A) (ρ : ℕ → ℂ)
    (hρ : ∀ m, m ≠ 0 → ρ (2*m) = ρ m) :
    ∑ m ∈ (Finset.Ico A B).filter (fun m => 2 ∣ m), ρ m
      = ∑ k ∈ Finset.Ico ((A+1)/2) ((B+1)/2), ρ k := by
  classical
  refine Finset.sum_nbij' (fun m => m / 2) (fun k => 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    obtain ⟨c, rfl⟩ := h3
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  · intro m hm
    simp only [Finset.mem_filter] at hm
    obtain ⟨c, rfl⟩ := hm.2
    omega
  · intro k _; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    obtain ⟨⟨h1, h2⟩, c, rfl⟩ := hm
    have hc : c ≠ 0 := by omega
    rw [show 2 * c / 2 = c from by omega]
    exact hρ c hc

/-- The rough sum over a window `[A,B)` at site `j`. -/
noncomputable def roughSum (h : ℤ) (j A B : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico A B, ePhase ((h:ℝ) * omegaAbove 2 m / (4:ℝ)^j)

lemma roughSiteMean_eq_roughSum (N : ℕ) (h : ℤ) (j : ℕ) :
    roughSiteMean N h j 2 = roughSum h j (N+j) (2*N+j) / N := by
  rw [roughSiteMean, roughSum]
  congr 1
  have := sum_shift N j (fun m => ePhase ((h:ℝ) * omegaAbove 2 m / (4:ℝ)^j)) (fun _ => True)
  simpa using this

/-- **`parityDisc` is a scale difference.**  With `T` the rough sum over the window and `Sₑ` the
rough sum over the window at half the scale, `parityDisc = N·Sₑ − cₑ·T`. -/
theorem parityDisc_eq_scale (N j : ℕ) (h : ℤ) (hj : 1 ≤ j) :
    parityDisc N j (roughPhase h j)
      = (N:ℂ) * roughSum h j ((N+j+1)/2) ((2*N+j+1)/2)
        - (((Finset.Ico N (2*N)).filter (fun n => 2 ∣ n + j)).card : ℂ)
          * roughSum h j (N+j) (2*N+j) := by
  classical
  set S : Finset ℕ := Finset.Ico N (2*N) with hS
  set ρ : ℕ → ℂ := fun m => ePhase ((h:ℝ) * omegaAbove 2 m / (4:ℝ)^j) with hρ
  have hrp : ∀ n, roughPhase h j n = ρ (n + j) := fun n => rfl
  set ce : ℂ := ((S.filter (fun n => 2 ∣ n + j)).card : ℂ) with hce
  set co : ℂ := ((S.filter (fun n => ¬ 2 ∣ n + j)).card : ℂ) with hco
  have hcard : ce + co = (N : ℂ) := by
    rw [hce, hco, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, hS, Nat.card_Ico]
    congr 1
    omega
  -- the even part is a half-scale rough sum
  have hSe : ∑ n ∈ S.filter (fun n => 2 ∣ n + j), roughPhase h j n
      = roughSum h j ((N+j+1)/2) ((2*N+j+1)/2) := by
    have h1 : ∑ n ∈ S.filter (fun n => 2 ∣ n + j), ρ (n + j)
        = ∑ m ∈ (Finset.Ico (N+j) (2*N+j)).filter (fun m => 2 ∣ m), ρ m :=
      sum_shift N j ρ (fun m => 2 ∣ m)
    have h2 : ∑ m ∈ (Finset.Ico (N+j) (2*N+j)).filter (fun m => 2 ∣ m), ρ m
        = ∑ k ∈ Finset.Ico ((N+j+1)/2) ((2*N+j+1)/2), ρ k := by
      refine sum_even_eq_half _ _ (by omega) ρ (fun m hm => ?_)
      rw [hρ]
      simp only
      rw [omegaAbove_two_double m hm]
    rw [Finset.sum_congr rfl (fun n _ => hrp n), h1, h2, roughSum]
  have hT : ∑ n ∈ S, roughPhase h j n = roughSum h j (N+j) (2*N+j) := by
    rw [Finset.sum_congr rfl (fun n _ => hrp n), roughSum]
    have := sum_shift N j ρ (fun _ => True)
    simpa using this
  have hSo : ∑ n ∈ S.filter (fun n => ¬ 2 ∣ n + j), roughPhase h j n
      = roughSum h j (N+j) (2*N+j) - roughSum h j ((N+j+1)/2) ((2*N+j+1)/2) := by
    have := Finset.sum_filter_add_sum_filter_not S (fun n => 2 ∣ n + j) (roughPhase h j)
    rw [hSe, hT] at this
    linear_combination this
  rw [parityDisc, hSe, hSo, ← hce, ← hco]
  linear_combination (roughSum h j ((N+j+1)/2) ((2*N+j+1)/2)) * hcard

/-! ### Decomposing the crux `RoughIndependenceAt h 2`

The window mean of a product of site phases differs from the product of the site means by an exact
telescoping sum of **prefix/site covariances**.  This names the sub-objects the crux is about: no
analysis is used, and nothing is assumed about the phases. -/

/-- The window average over `[N,2N)`. -/
noncomputable def winMean (N : ℕ) (g : ℕ → ℂ) : ℂ := (∑ n ∈ Finset.Ico N (2*N), g n) / N

lemma winMean_one (N : ℕ) (hN : 0 < N) : winMean N (fun _ => 1) = 1 := by
  rw [winMean, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [show 2 * N - N = N from by omega]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

lemma roughSiteMean_eq_winMean (N : ℕ) (h : ℤ) (j : ℕ) :
    roughSiteMean N h j 2 = winMean N (roughPhase h j) := rfl

/-- The rough window phase is the product of the rough site phases. -/
lemma ePhase_roughTail_prod (h : ℤ) (J n : ℕ) :
    ePhase ((h:ℝ) * roughTail 2 J n) = ∏ j ∈ Finset.Icc 1 J, roughPhase h j n := by
  induction J with
  | zero => simp [roughTail, ePhase_zero]
  | succ J ih =>
      have hIcc : Finset.Icc 1 (J+1) = insert (J+1) (Finset.Icc 1 J) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (J+1) ∉ Finset.Icc 1 J := by simp
      rw [hIcc, Finset.prod_insert hnot, ← ih]
      have htail : roughTail 2 (J+1) n
          = roughTail 2 J n + (omegaAbove 2 (n + J + 1) : ℝ) / (4:ℝ)^(J+1) := by
        rw [roughTail, roughTail, Finset.sum_range_succ]
      have hfac : ePhase ((h:ℝ) * ((omegaAbove 2 (n + J + 1) : ℝ) / (4:ℝ)^(J+1)))
          = roughPhase h (J+1) n := by
        rw [roughPhase, show n + (J+1) = n + J + 1 from by omega]
        congr 1
        ring
      rw [htail, mul_add, ePhase_add, hfac, mul_comm]

lemma roughWindowMean_eq_winMean (N J : ℕ) (h : ℤ) :
    roughWindowMean N J h 2 = winMean N (fun n => ∏ j ∈ Finset.Icc 1 J, roughPhase h j n) := by
  rw [roughWindowMean, winMean]
  congr 1
  exact Finset.sum_congr rfl (fun n _ => ePhase_roughTail_prod h J n)

/-- **Exact telescoping of the window/site discrepancy.**  Each term is the covariance of the
prefix product `∏_{j<k} f j` with the single site `f k`, weighted by the tail site means. -/
theorem winMean_prod_telescope (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ → ℂ) (J : ℕ) :
    winMean N (fun n => ∏ j ∈ Finset.Icc 1 J, f j n) - ∏ j ∈ Finset.Icc 1 J, winMean N (f j)
      = ∑ k ∈ Finset.Icc 1 J,
          (winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, f j n)
            - winMean N (fun n => ∏ j ∈ Finset.Icc 1 (k-1), f j n) * winMean N (f k))
          * ∏ j ∈ Finset.Icc (k+1) J, winMean N (f j) := by
  induction J with
  | zero => simp [winMean_one N hN]
  | succ J ih =>
      have hIcc : ∀ m : ℕ, Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
        intro m; ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : ∀ m : ℕ, (m+1) ∉ Finset.Icc 1 m := by intro m; simp
      have hprodf : ∀ n, ∏ j ∈ Finset.Icc 1 (J+1), f j n
          = f (J+1) n * ∏ j ∈ Finset.Icc 1 J, f j n := by
        intro n; rw [hIcc J, Finset.prod_insert (hnot J)]
      have hprodw : ∏ j ∈ Finset.Icc 1 (J+1), winMean N (f j)
          = winMean N (f (J+1)) * ∏ j ∈ Finset.Icc 1 J, winMean N (f j) := by
        rw [hIcc J, Finset.prod_insert (hnot J)]
      -- split off the top term of the sum
      have hsum : ∑ k ∈ Finset.Icc 1 (J+1),
          (winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, f j n)
            - winMean N (fun n => ∏ j ∈ Finset.Icc 1 (k-1), f j n) * winMean N (f k))
          * ∏ j ∈ Finset.Icc (k+1) (J+1), winMean N (f j)
        = (winMean N (fun n => ∏ j ∈ Finset.Icc 1 (J+1), f j n)
            - winMean N (fun n => ∏ j ∈ Finset.Icc 1 J, f j n) * winMean N (f (J+1)))
          + (∑ k ∈ Finset.Icc 1 J,
              (winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, f j n)
                - winMean N (fun n => ∏ j ∈ Finset.Icc 1 (k-1), f j n) * winMean N (f k))
              * ∏ j ∈ Finset.Icc (k+1) J, winMean N (f j)) * winMean N (f (J+1)) := by
        rw [hIcc J, Finset.sum_insert (hnot J)]
        congr 1
        · have hempty : Finset.Icc (J+1+1) (J+1) = (∅ : Finset ℕ) := by
            rw [Finset.Icc_eq_empty]; omega
          rw [hempty, Finset.prod_empty, mul_one, show J+1-1 = J from by omega, ← hIcc J]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk1 : k ≤ J := (Finset.mem_Icc.mp hk).2
          have hI : Finset.Icc (k+1) (J+1) = insert (J+1) (Finset.Icc (k+1) J) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn2 : (J+1) ∉ Finset.Icc (k+1) J := by simp
          rw [hI, Finset.prod_insert hn2]
          ring
      rw [hsum, ← ih, hprodw]
      have hA : winMean N (fun n => ∏ j ∈ Finset.Icc 1 (J+1), f j n)
          = winMean N (fun n => f (J+1) n * ∏ j ∈ Finset.Icc 1 J, f j n) := by
        congr 1; funext n; exact hprodf n
      rw [hA]
      ring

/-- The crux, decomposed: `roughWindowMean − ∏ roughSiteMean` is the telescoping sum of
prefix/site covariances of the rough phases. -/
theorem roughWindow_sub_prod_eq_covariances (N J : ℕ) (h : ℤ) (hN : 0 < N) :
    roughWindowMean N J h 2 - ∏ j ∈ Finset.Icc 1 J, roughSiteMean N h j 2
      = ∑ k ∈ Finset.Icc 1 J,
          (winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, roughPhase h j n)
            - winMean N (fun n => ∏ j ∈ Finset.Icc 1 (k-1), roughPhase h j n)
              * roughSiteMean N h k 2)
          * ∏ j ∈ Finset.Icc (k+1) J, roughSiteMean N h j 2 := by
  rw [roughWindowMean_eq_winMean]
  simpa [roughSiteMean_eq_winMean] using winMean_prod_telescope N hN (fun j => roughPhase h j) J

/-- The prefix/site covariance at index `k`: the object the crux is made of. -/
noncomputable def prefixCov (N : ℕ) (h : ℤ) (k : ℕ) : ℂ :=
  winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, roughPhase h j n)
    - winMean N (fun n => ∏ j ∈ Finset.Icc 1 (k-1), roughPhase h j n) * roughSiteMean N h k 2

/-- Triangle-inequality form of the decomposition: the crux is controlled by the covariances,
each weighted only by the *tail* site means. -/
theorem norm_roughWindow_sub_prod_le (N J : ℕ) (h : ℤ) (hN : 0 < N) :
    ‖roughWindowMean N J h 2 - ∏ j ∈ Finset.Icc 1 J, roughSiteMean N h j 2‖
      ≤ ∑ k ∈ Finset.Icc 1 J,
          ‖prefixCov N h k‖ * ∏ j ∈ Finset.Icc (k+1) J, ‖roughSiteMean N h j 2‖ := by
  rw [roughWindow_sub_prod_eq_covariances N J h hN]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_mul, norm_prod, prefixCov]

/-- Consequence: if the covariances are small **relative to the head product**, the crux holds
with constant `c = 1`.  This is the shape the node must take *only if* the sites genuinely
decorrelate; see `probes/prefix_covariance.py` for the measurement that decides it. -/
theorem roughIndependenceAt_two_of_prefixCov {h : ℤ}
    (hC : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Icc 1 (windowJ N),
          ‖prefixCov N h k‖ * ∏ j ∈ Finset.Icc (k+1) (windowJ N), ‖roughSiteMean N h j 2‖
        ≤ C / Real.log N * ∏ j ∈ Finset.Icc 1 (windowJ N), ‖roughSiteMean N h j 2‖) :
    RoughIndependenceAt h 2 := by
  obtain ⟨C, hev⟩ := hC
  refine ⟨fun _ => 1, 1, C, fun J => by simp, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  rw [one_mul]
  exact (norm_roughWindow_sub_prod_le N (windowJ N) h hN0).trans hN

/-! ### The crux in its true shape: a fixed sequence of prefix ratios

The measurement (`probes/prefix_covariance.py`) **refutes** the `c = 1` route: the relative prefix
correlations are `O(1)`, not `o(1)`, and `E[∏ r_j] / ∏ E[r_j]` settles near `1.14`, `0.69`, `2.32`
at `h = 1, 3, 5`.  What the data *does* show is that the relative correlation at step `k` tends to
a limit `ρ k` which decays geometrically in `k` (`h = 5`: `0, 0.82, 0.32, 0.032, 0.004`).  That is
the honest shape of the crux: the `J`-uniform constant `c(J)` is the partial product
`∏_{k≤J}(1+ρ k)`, bounded because `∑‖ρ k‖ < ∞`. -/

/-- `E[∏_{j≤k} r_j]`, the rough prefix mean. -/
noncomputable def roughPrefixMean (N : ℕ) (h : ℤ) (k : ℕ) : ℂ :=
  winMean N (fun n => ∏ j ∈ Finset.Icc 1 k, roughPhase h j n)

lemma roughPrefixMean_zero (N : ℕ) (h : ℤ) (hN : 0 < N) : roughPrefixMean N h 0 = 1 := by
  rw [roughPrefixMean]
  simpa using winMean_one N hN

/-- **The reshaped crux.**  Each step of the prefix product contributes a *fixed* relative factor
`1 + ρ k`, with `ρ k` geometrically small and approached at rate `1/log N`.  Strictly weaker than
a `J`-uniform statement: every clause is about a single, fixed `k`. -/
def PrefixLimit (h : ℤ) : Prop :=
  ∃ (ρ : ℕ → ℂ) (Cρ C : ℝ), 0 ≤ Cρ ∧ 0 ≤ C ∧ (∀ k, ‖ρ k‖ ≤ Cρ * ((1:ℝ)/4) ^ k) ∧
    ∀ᶠ N : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ windowJ N →
      ‖roughPrefixMean N h k - (1 + ρ k) * roughPrefixMean N h (k-1) * roughSiteMean N h k 2‖
        ≤ C * ((1:ℝ)/4) ^ k / Real.log N * ∏ j ∈ Finset.Icc 1 k, ‖roughSiteMean N h j 2‖

lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [ha i])
    (fun i _ => by linarith [Real.add_one_le_exp (a i)])

set_option maxHeartbeats 1000000 in
/-- **The reduction**: `PrefixLimit h → RoughIndependenceAt h 2`, with
`c J = ∏_{k ≤ J} (1 + ρ k)`. -/
theorem roughIndependenceAt_two_of_prefixLimit {h : ℤ} (hL : PrefixLimit h) :
    RoughIndependenceAt h 2 := by
  classical
  obtain ⟨ρ, Cρ, C, hCρ, hC, hρ, hev⟩ := hL
  set M : ℝ := Real.exp (Cρ / 3) with hM
  have hMpos : 0 < M := Real.exp_pos _
  have hρnn : ∀ k, 0 ≤ ‖ρ k‖ := fun k => norm_nonneg _
  -- a uniform bound on the partial products of `1 + ‖ρ k‖`
  have hprodbound : ∀ J : ℕ, ∏ k ∈ Finset.Icc 1 J, (1 + ‖ρ k‖) ≤ M := by
    intro J
    refine (prod_one_add_le_exp _ _ hρnn).trans ?_
    rw [hM]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ∑ k ∈ Finset.Icc 1 J, ‖ρ k‖ ≤ ∑ k ∈ Finset.Icc 1 J, Cρ * ((1:ℝ)/4)^k :=
      Finset.sum_le_sum (fun k _ => hρ k)
    have hIcc : Finset.Icc 1 J = Finset.Ico 1 (J+1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have h2 : ∑ k ∈ Finset.Icc 1 J, Cρ * ((1:ℝ)/4)^k ≤ Cρ / 3 := by
      rw [hIcc, ← Finset.mul_sum]
      have h3 := sum_quarter_pow_Ico_le 1 (J+1)
      nlinarith [h3, hCρ]
    linarith
  refine ⟨fun J => ∏ k ∈ Finset.Icc 1 J, (1 + ρ k), M, C * M / 3, ?_, ?_⟩
  · intro J
    rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
      (fun k _ => ?_)) (hprodbound J)
    exact (norm_add_le _ _).trans (by rw [norm_one])
  · filter_upwards [hev, eventually_ge_atTop 3] with N hN hN3
    set J := windowJ N with hJ
    have hN0 : 0 < N := by omega
    have hN3R : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have hlogN : (1:ℝ) ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hlogpos : (0:ℝ) < Real.log N := by linarith
    -- the induction on the prefix length
    have key : ∀ k, k ≤ J →
        ‖roughPrefixMean N h k - (∏ i ∈ Finset.Icc 1 k, (1 + ρ i))
            * ∏ j ∈ Finset.Icc 1 k, roughSiteMean N h j 2‖
          ≤ ((∑ i ∈ Finset.Icc 1 k, C * ((1:ℝ)/4)^i / Real.log N)
              * ∏ i ∈ Finset.Icc 1 k, (1 + ‖ρ i‖))
            * ∏ j ∈ Finset.Icc 1 k, ‖roughSiteMean N h j 2‖ := by
      intro k
      induction k with
      | zero => intro _; simp [roughPrefixMean_zero N h hN0]
      | succ k ih =>
          intro hk
          have hk' : k ≤ J := by omega
          have IH := ih hk'
          have hIcc : ∀ m : ℕ, Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
            intro m; ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : ∀ m : ℕ, (m+1) ∉ Finset.Icc 1 m := by intro m; simp
          set Ek : ℂ := roughSiteMean N h (k+1) 2 with hEk
          set Pk : ℂ := ∏ j ∈ Finset.Icc 1 k, roughSiteMean N h j 2 with hPk
          set Ck : ℂ := ∏ i ∈ Finset.Icc 1 k, (1 + ρ i) with hCk
          set Fk : ℝ := ∏ j ∈ Finset.Icc 1 k, ‖roughSiteMean N h j 2‖ with hFk
          set Rk : ℝ := ∏ i ∈ Finset.Icc 1 k, (1 + ‖ρ i‖) with hRk
          set Sk : ℝ := ∑ i ∈ Finset.Icc 1 k, C * ((1:ℝ)/4)^i / Real.log N with hSk
          have hFknn : 0 ≤ Fk := Finset.prod_nonneg (fun j _ => norm_nonneg _)
          have hRk1 : 1 ≤ Rk := by
            rw [hRk]
            calc (1:ℝ) = ∏ i ∈ Finset.Icc 1 k, (1:ℝ) := by simp
              _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => zero_le_one)
                    (fun i _ => by linarith [hρnn i])
          have hSknn : 0 ≤ Sk := by
            rw [hSk]
            refine Finset.sum_nonneg (fun i _ => ?_)
            positivity
          have hstep := hN (k+1) (by omega) hk
          have hsplit : roughPrefixMean N h (k+1)
              - (∏ i ∈ Finset.Icc 1 (k+1), (1 + ρ i))
                * ∏ j ∈ Finset.Icc 1 (k+1), roughSiteMean N h j 2
              = (roughPrefixMean N h (k+1) - (1 + ρ (k+1)) * roughPrefixMean N h k * Ek)
                + (1 + ρ (k+1)) * Ek * (roughPrefixMean N h k - Ck * Pk) := by
            rw [hIcc k, Finset.prod_insert (hnot k), Finset.prod_insert (hnot k), ← hCk, ← hPk,
              ← hEk]
            ring
          have hEknorm : ‖Ek‖ ≤ 1 := norm_roughSiteMean_le_one N h (k+1) 2
          have hcoef : ‖(1 + ρ (k+1)) * Ek‖ ≤ (1 + ‖ρ (k+1)‖) * ‖Ek‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((norm_add_le _ _).trans (by rw [norm_one])) (norm_nonneg _)
          have hterm2 : ‖(1 + ρ (k+1)) * Ek * (roughPrefixMean N h k - Ck * Pk)‖
              ≤ ((1 + ‖ρ (k+1)‖) * ‖Ek‖) * ((Sk * Rk) * Fk) := by
            rw [norm_mul]
            exact mul_le_mul hcoef IH (norm_nonneg _)
              (mul_nonneg (by linarith [hρnn (k+1)]) (norm_nonneg _))
          have hstep' : ‖roughPrefixMean N h (k+1)
              - (1 + ρ (k+1)) * roughPrefixMean N h k * Ek‖
              ≤ C * ((1:ℝ)/4)^(k+1) / Real.log N * (‖Ek‖ * Fk) := by
            have : (∏ j ∈ Finset.Icc 1 (k+1), ‖roughSiteMean N h j 2‖) = ‖Ek‖ * Fk := by
              rw [hIcc k, Finset.prod_insert (hnot k), ← hFk, ← hEk]
            have hstep2 := hstep
            rw [show k + 1 - 1 = k from by omega] at hstep2
            rw [← this]
            exact hstep2
          have hgoal : ‖roughPrefixMean N h (k+1)
              - (∏ i ∈ Finset.Icc 1 (k+1), (1 + ρ i))
                * ∏ j ∈ Finset.Icc 1 (k+1), roughSiteMean N h j 2‖
              ≤ C * ((1:ℝ)/4)^(k+1) / Real.log N * (‖Ek‖ * Fk)
                + ((1 + ‖ρ (k+1)‖) * ‖Ek‖) * ((Sk * Rk) * Fk) := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (add_le_add hstep' hterm2)
          refine hgoal.trans ?_
          rw [hIcc k, Finset.sum_insert (hnot k), Finset.prod_insert (hnot k),
            Finset.prod_insert (hnot k), ← hSk, ← hRk, ← hFk, ← hEk]
          have hEknn : 0 ≤ ‖Ek‖ := norm_nonneg _
          have hεnn : 0 ≤ C * ((1:ℝ)/4)^(k+1) / Real.log N := by positivity
          have hX : (0:ℝ) ≤ ‖Ek‖ * Fk := mul_nonneg hEknn hFknn
          have hrr : (1:ℝ) ≤ (1 + ‖ρ (k+1)‖) * Rk := by nlinarith [hρnn (k+1), hRk1]
          have hkey : (0:ℝ) ≤ (C * ((1:ℝ)/4)^(k+1) / Real.log N)
              * ((‖Ek‖ * Fk) * ((1 + ‖ρ (k+1)‖) * Rk - 1)) :=
            mul_nonneg hεnn (mul_nonneg hX (by linarith))
          nlinarith [hkey]
    -- from the induction to the statement
    have hfin := key J le_rfl
    rw [roughWindowMean_eq_winMean, ← roughPrefixMean]
    refine hfin.trans ?_
    have hF : 0 ≤ ∏ j ∈ Finset.Icc 1 J, ‖roughSiteMean N h j 2‖ :=
      Finset.prod_nonneg (fun j _ => norm_nonneg _)
    have hS : ∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N ≤ C / 3 / Real.log N := by
      have hIcc : Finset.Icc 1 J = Finset.Ico 1 (J+1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have heq : ∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N
          = (C / Real.log N) * ∑ i ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^i := by
        rw [hIcc, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [heq]
      have h3 := sum_quarter_pow_Ico_le 1 (J+1)
      have hCL : 0 ≤ C / Real.log N := by positivity
      have : (C / Real.log N) * ∑ i ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^i
          ≤ (C / Real.log N) * ((4/3) * ((1:ℝ)/4)^1) := mul_le_mul_of_nonneg_left h3 hCL
      calc (C / Real.log N) * ∑ i ∈ Finset.Ico 1 (J+1), ((1:ℝ)/4)^i
          ≤ (C / Real.log N) * ((4/3) * ((1:ℝ)/4)^1) := this
        _ = C / 3 / Real.log N := by ring
    have hR := hprodbound J
    have hRnn : 0 ≤ ∏ i ∈ Finset.Icc 1 J, (1 + ‖ρ i‖) :=
      Finset.prod_nonneg (fun i _ => by linarith [hρnn i])
    have hSnn : 0 ≤ ∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hCLnn : 0 ≤ C / 3 / Real.log N := by positivity
    have hmul : (∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N)
        * ∏ i ∈ Finset.Icc 1 J, (1 + ‖ρ i‖) ≤ C * M / 3 / Real.log N := by
      have h1 : (∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N)
          * ∏ i ∈ Finset.Icc 1 J, (1 + ‖ρ i‖) ≤ (C / 3 / Real.log N) * M :=
        mul_le_mul hS hR hRnn hCLnn
      calc (∑ i ∈ Finset.Icc 1 J, C * ((1:ℝ)/4)^i / Real.log N)
          * ∏ i ∈ Finset.Icc 1 J, (1 + ‖ρ i‖) ≤ (C / 3 / Real.log N) * M := h1
        _ = C * M / 3 / Real.log N := by ring
    exact mul_le_mul_of_nonneg_right hmul hF

/-! ### A per-site smooth lower bound, uniform in `j`

`smoothNonvanishingAt_two` bounds the *product* below.  Restating both surviving nodes purely in
terms of the rough means needs the per-site version: `‖smoothSiteMean N h j 2‖ ≥ δ` for every
`j ≥ 1`, with `δ` independent of `j` and `N`. -/

lemma norm_halfAvg_ge (h : ℤ) (j : ℕ) :
    1 - 2 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4) ^ j ≤ ‖halfAvg h j‖ := by
  have hd : ‖ePhase ((h : ℝ) / (4:ℝ)^j) - ePhase 0‖ ≤ 4 * Real.pi * |(h : ℝ) / (4:ℝ)^j - 0| :=
    norm_ePhase_sub _ _
  have h4 : (0 : ℝ) < (4:ℝ)^j := by positivity
  have habs2 : |(h : ℝ) / (4:ℝ)^j - 0| = |(h:ℝ)| * ((1:ℝ)/4)^j := by
    rw [sub_zero, abs_div, abs_of_pos h4, div_pow, one_pow]
    field_simp
  rw [ePhase_zero, habs2] at hd
  have hsplit : (1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j)
      = 2 + (ePhase ((h : ℝ) / (4:ℝ)^j) - 1) := by ring
  have hnorm : (2 : ℝ) - 4 * Real.pi * (|(h:ℝ)| * ((1:ℝ)/4)^j)
      ≤ ‖(1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j)‖ := by
    rw [hsplit]
    have hle := norm_sub_norm_le (2 : ℂ) (-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1))
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h3 : ‖-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1)‖ = ‖ePhase ((h : ℝ) / (4:ℝ)^j) - 1‖ := norm_neg _
    have h4' : (2 : ℂ) - (-(ePhase ((h : ℝ) / (4:ℝ)^j) - 1))
        = 2 + (ePhase ((h : ℝ) / (4:ℝ)^j) - 1) := by ring
    rw [h2, h3, h4'] at hle
    linarith [hle, hd]
  rw [halfAvg, norm_div, Complex.norm_ofNat]
  linarith [hnorm]

/-- **Uniform per-site lower bound on the period average.** -/
theorem exists_halfAvg_lower {h : ℤ} (hh : h ≠ 0) (hc : ¬ ChowlaSector h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 1 ≤ j → δ ≤ ‖halfAvg h j‖ := by
  classical
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have habs : (0 : ℝ) < |(h : ℝ)| := by
    have : ((h : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hh
    positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * Real.pi * |(h : ℝ)|) (by norm_num : (1:ℝ) < 4)
  set j₁ : ℕ := m + 1 with hj₁
  have hj₁1 : 1 ≤ j₁ := by omega
  have hcut : 4 * Real.pi * |(h : ℝ)| < (4 : ℝ) ^ j₁ :=
    hm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  -- for `j ≥ j₁` the tail bound already gives `1/2`
  have htail : ∀ j, j₁ ≤ j → (1:ℝ)/2 ≤ ‖halfAvg h j‖ := by
    intro j hj
    refine le_trans ?_ (norm_halfAvg_ge h j)
    have hmono : ((1:ℝ)/4)^j ≤ ((1:ℝ)/4)^j₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hq : ((1:ℝ)/4)^j₁ = 1 / (4:ℝ)^j₁ := by rw [div_pow, one_pow]
    have h4pos : (0:ℝ) < (4:ℝ)^j₁ := by positivity
    have hkey : 2 * Real.pi * |(h : ℝ)| * ((1:ℝ)/4)^j₁ ≤ 1/2 := by
      rw [hq, mul_one_div, div_le_div_iff₀ h4pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [hcut, hpi, habs]
    have hcoef : (0:ℝ) ≤ 2 * Real.pi * |(h : ℝ)| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono hcoef, hkey]
  -- the finitely many small `j` are handled by the (positive) head product
  have hApos : ∀ j, 1 ≤ j → 0 < ‖halfAvg h j‖ := by
    intro j hj
    rw [norm_pos_iff, halfAvg]
    intro hzero
    have h1 : (1 : ℂ) + ePhase ((h : ℝ) / (4:ℝ)^j) = 0 := by
      field_simp at hzero; linear_combination hzero
    exact ePhase_ne_neg_one_of_not_chowla hh hc hj (by linear_combination h1)
  set δ₀ : ℝ := ∏ j ∈ Finset.Ico 1 j₁, ‖halfAvg h j‖ with hδ₀
  have hδ₀pos : 0 < δ₀ :=
    Finset.prod_pos (fun j hj => hApos j (Finset.mem_Ico.mp hj).1)
  refine ⟨min ((1:ℝ)/2) δ₀, lt_min (by norm_num) hδ₀pos, fun j hj => ?_⟩
  by_cases hcase : j₁ ≤ j
  · exact le_trans (min_le_left _ _) (htail j hcase)
  · refine le_trans (min_le_right _ _) ?_
    push_neg at hcase
    have hmem : j ∈ Finset.Ico 1 j₁ := Finset.mem_Ico.mpr ⟨hj, hcase⟩
    rw [hδ₀, ← Finset.prod_erase_mul _ _ hmem]
    have h1 : (∏ i ∈ (Finset.Ico 1 j₁).erase j, ‖halfAvg h i‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => norm_halfAvg_le_one h i)
    nlinarith [norm_nonneg (halfAvg h j),
      Finset.prod_nonneg (fun i (_ : i ∈ (Finset.Ico 1 j₁).erase j) => norm_nonneg (halfAvg h i))]

/-- **Uniform per-site lower bound on the smooth site mean.** -/
theorem exists_smoothSiteMean_lower {h : ℤ} (hh : h ≠ 0) (hc : ¬ ChowlaSector h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ j, 1 ≤ j → δ ≤ ‖smoothSiteMean N h j 2‖ := by
  obtain ⟨δ, hδ, hlow⟩ := exists_halfAvg_lower hh hc
  refine ⟨δ / 2, by positivity, ?_⟩
  have hev : ∀ᶠ N : ℕ in atTop, (4:ℝ) / N ≤ δ / 2 := by
    have hlim : Tendsto (fun N : ℕ => (4:ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (hlim.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < δ / 2))).mono
      (fun N hN => hN.le)
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  intro j hj
  have hclose := smoothSiteMean_two_close h j hj N hN0
  have h1 := norm_sub_norm_le (halfAvg h j) (smoothSiteMean N h j 2)
  have h2 : ‖halfAvg h j - smoothSiteMean N h j 2‖ = ‖smoothSiteMean N h j 2 - halfAvg h j‖ :=
    norm_sub_rev _ _
  rw [h2] at h1
  linarith [hlow j hj, hclose, hN]

/-! ### Forced facts, and the `cpow` estimate any Selberg–Delange wiring needs -/

/-- `ρ 1 = 0` is forced: the prefix at `k = 1` is empty, so the first covariance vanishes. -/
theorem prefixCov_one (N : ℕ) (h : ℤ) (hN : 0 < N) : prefixCov N h 1 = 0 := by
  rw [prefixCov, roughSiteMean_eq_winMean]
  have h0 : Finset.Icc 1 (1-1) = (∅ : Finset ℕ) := by decide
  have h1 : (fun n => ∏ j ∈ Finset.Icc 1 1, roughPhase h j n) = roughPhase h 1 := by
    funext n; simp
  rw [h0, h1]
  simp only [Finset.prod_empty]
  rw [winMean_one N hN, one_mul, sub_self]

/-- Hence the `k = 1` clause of `PrefixLimit` is automatic. -/
theorem prefixLimit_clause_one (N : ℕ) (h : ℤ) (hN : 0 < N) :
    roughPrefixMean N h 1 - (1 + 0) * roughPrefixMean N h (1-1) * roughSiteMean N h 1 2 = 0 := by
  have := prefixCov_one N h hN
  rw [prefixCov, roughPrefixMean, roughPrefixMean] at *
  simpa using this

/-- **The `cpow` estimate.**  `‖(1+x)^κ − 1‖ ≤ 2‖κ‖x` for `0 ≤ x` with `‖κ‖x ≤ 1`.

This is the step every Selberg–Delange-style wiring in this campaign needs: both surviving nodes
compare a mean at scale `N` with one at scale `αN`, and the main terms differ by exactly
`(1 + log α / log N)^κ`.  With `x = log α / log N` the estimate gives the `O(1/log N)` relative
error that `ParityDiscrepancy` and `PrefixLimit` assert. -/
theorem norm_ofReal_one_add_cpow_sub_one_le (x : ℝ) (hx : 0 ≤ x) (κ : ℂ)
    (hκx : ‖κ‖ * x ≤ 1) : ‖(((1 + x : ℝ)) : ℂ) ^ κ - 1‖ ≤ 2 * (‖κ‖ * x) := by
  have h1x : (0:ℝ) < 1 + x := by linarith
  have hne : (((1 + x : ℝ)) : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr h1x.ne')
  rw [Complex.cpow_def_of_ne_zero hne]
  have hlog : Complex.log (((1 + x : ℝ)) : ℂ) = ((Real.log (1 + x) : ℝ) : ℂ) :=
    (Complex.ofReal_log h1x.le).symm
  rw [hlog]
  have hlognn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hlogle : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1x
    linarith
  have hw : ‖((Real.log (1 + x) : ℝ) : ℂ) * κ‖ ≤ ‖κ‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn, mul_comm]
    exact mul_le_mul_of_nonneg_left hlogle (norm_nonneg _)
  have hw1 : ‖((Real.log (1 + x) : ℝ) : ℂ) * κ‖ ≤ 1 := le_trans hw hκx
  refine (Complex.norm_exp_sub_one_le hw1).trans ?_
  linarith [hw]

/-- **Headline wiring on the two minimal nodes.**  On the non-Chowla sector the whole G₄ window
law rests on exactly two open statements: `RoughIndependenceAt h 2` (the rough window mean
factorises into its site means) and `ParityDiscrepancy h` (the rough phase has no parity bias
beyond `O(1/log N)`).  `SmoothNonvanishing` is proved (`smoothNonvanishingAt_two`) and
`SmoothRoughDecoupling` is *reduced* (`smoothRoughDecouplingAt_two_of_parity`) via the two exact
covariance identities. -/
theorem isNormal_G4_of_parity
    (hSD : ∀ h : ℤ, h ≠ 0 → ¬ ChowlaSector h →
      RoughIndependenceAt h 2 ∧ ParityDiscrepancy h)
    (hCh : ∀ h : ℤ, h ≠ 0 → ChowlaSector h → WindowDecay h)
    (hSite : SiteDecayFull) : IsNormal 4 (primeLambertAtBase 4) := by
  refine isNormal_G4_of_windowDecay (fun h hh => ?_)
  by_cases hc : ChowlaSector h
  · exact hCh h hh hc
  · obtain ⟨hR, hP⟩ := hSD h hh hc
    exact fullWindowMean_tendsto_zero_of_sched
      (crtConstantSched_of_roughAt hR (smoothRoughDecouplingAt_two_of_parity hP)
        (smoothNonvanishingAt_two hh hc)) hSite hh

/-- **Headline wiring on the reshaped nodes.**  Off the Chowla sector the G₄ window law follows
from `PrefixLimit h` (each step of the rough prefix product has a fixed limiting relative factor
`1 + ρ k`, geometrically small in `k`) and `ParityDiscrepancy h` (the rough mean is scale-smooth).
Both clauses of both nodes are statements about a *single fixed* index — no `J`-uniformity is
assumed anywhere; it is derived. -/
theorem isNormal_G4_of_prefixLimit
    (hSD : ∀ h : ℤ, h ≠ 0 → ¬ ChowlaSector h → PrefixLimit h ∧ ParityDiscrepancy h)
    (hCh : ∀ h : ℤ, h ≠ 0 → ChowlaSector h → WindowDecay h)
    (hSite : SiteDecayFull) : IsNormal 4 (primeLambertAtBase 4) := by
  refine isNormal_G4_of_parity (fun h hh hc => ?_) hCh hSite
  obtain ⟨hL, hP⟩ := hSD h hh hc
  exact ⟨roughIndependenceAt_two_of_prefixLimit hL, hP⟩

end NormalNumbers.G4
