/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.IntegerNormalScale
import NormalNumbers.CollatzMirror.DualSyracuseRate
import NormalNumbers.QSpanCriterion
import NormalNumbers.Counting

/-!
# Collatz mirrors of almost all integers are normal at logarithmic scale

Lane G, review lap 19.

`collatz_mirror_normal_scale` (lap 16) fixes the scale `L` first and then lets `K → ∞`: its `K₀`
depends on `L`.  Here the scale grows linearly with the height: for every base `b`, block `w` and
`ε, δ > 0` there are `L₀, K₀` such that for **all** `L ≥ L₀` and `K ≥ K₀ + 3⌈log₃ b⌉L`, at least a
`1 - δ` share of odd `N < 2^K` have the first `L` base-`b` digits of `mirrorNat N` `ε`-balanced on
`w` (`collatz_mirror_normal_log`).  So for almost all `N` the mirror is normal at scale `≍ log N`.

Route.
* Measure side: almost every mirror is normal in base `b` (`ae_absolutelyNormal_mirror_uncond`),
  so its Weyl means vanish (`weylAvg_tendsto_zero_of_isNormal`) and converge in measure:
  `μ{‖W_L(h)‖ ≥ η} → 0` (`tendsto_measure_weyl_large`).
* Transfer (`share_weyl_bad_le`): the first `n` valuations of a uniform odd `N < 2^K` follow the
  geometric law exactly on short words (`card_fiber`), the mirror lies in the word's cell
  (`mirror_mem_cell_prefix`, diameter `≤ 3^{-(n+1)}`), and `W_L(h)` is `2π|h|b^L`-Lipschitz
  (`norm_weylAvg_sub_le`).  So the bad share is at most `μ{‖W_L(h)‖ ≥ η/2}` plus the long-word
  mass `≤ 3^n(2/3)^K` (`longMass_le`) once `2π|h|b^L ≤ (η/2)3^{n+1}`.  With
  `n = ⌈log₃ b⌉L + m` and `K ≥ 3n + K₁` both errors are uniform in `L`.
* Digits from Weyl means: the finite Erdős–Turán inequality (`PrimeModel.Quant.visit_err`) and
  Wall's window/visit correspondence (`balancedAt_of_weyl`).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.QSpanCriterion

open private cell_diameter cell_disjoint cell_compact from NormalNumbers.CollatzMirror.MirrorMeasure
open private visitCount_eq_card_matchesAt from NormalNumbers.Wall

/-! ### The Weyl mean is Lipschitz in the point -/

/-- `x ↦ W_L(h)(x)` is `2π|h|b^L`-Lipschitz. -/
theorem norm_weylAvg_sub_le (b : ℕ) (hb : 1 ≤ b) (h : ℤ) (L : ℕ) (x y : ℝ) :
    ‖weylAvg b x h L - weylAvg b y h L‖ ≤ 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |x - y| := by
  have hR : 0 ≤ 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |x - y| := by positivity
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [weylAvg]; positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  unfold weylAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hLR]
  calc ‖∑ k ∈ range L, (DecayAeNormal.ee (h * (b : ℝ) ^ k * x) -
          DecayAeNormal.ee (h * (b : ℝ) ^ k * y))‖
      ≤ ∑ k ∈ range L, ‖DecayAeNormal.ee (h * (b : ℝ) ^ k * x) -
          DecayAeNormal.ee (h * (b : ℝ) ^ k * y)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range L, 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |x - y| := by
        refine sum_le_sum fun k hk => ?_
        refine (norm_ee_sub_le _ _).trans ?_
        have hk' : k ≤ L := (mem_range.mp hk).le
        have hpow : (b : ℝ) ^ k ≤ (b : ℝ) ^ L := pow_le_pow_right₀ hb1 hk'
        have he : (h : ℝ) * (b : ℝ) ^ k * x - (h : ℝ) * (b : ℝ) ^ k * y =
            (h : ℝ) * (b : ℝ) ^ k * (x - y) := by ring
        rw [he, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ k)]
        have : |(h : ℝ)| * (b : ℝ) ^ k * |x - y| ≤ |(h : ℝ)| * (b : ℝ) ^ L * |x - y| := by
          gcongr
        nlinarith [Real.pi_pos]
    _ = 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |x - y| * L := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Measure side -/

/-- The Weyl means of a mirror-measure point tend to `0` in measure. -/
theorem tendsto_measure_weyl_large {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsMirrorMeasure μ) (b : ℕ) (hb : 2 ≤ b) (h : ℤ) (hh : h ≠ 0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun L : ℕ => μ.real {x | η ≤ ‖weylAvg b x h L‖}) atTop (𝓝 0) := by
  have hae : ∀ᵐ x ∂μ, Tendsto (fun L => weylAvg b x h L) atTop (𝓝 0) := by
    filter_upwards [ae_absolutelyNormal_mirror_uncond hμ] with x hx
    exact weylAvg_tendsto_zero_of_isNormal b hb x (hx b hb) h hh
  have hmeas : ∀ L, AEStronglyMeasurable (fun x => weylAvg b x h L) μ := by
    intro L
    have hc : Continuous fun x : ℝ => weylAvg b x h L := by
      unfold weylAvg DecayAeNormal.ee; fun_prop
    exact hc.aestronglyMeasurable
  have hTIM := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℂ)) hmeas hae
  rw [tendstoInMeasure_iff_measureReal_norm] at hTIM
  simpa only [sub_zero] using hTIM η hη

/-! ### Transfer to integers -/

/-- **Transfer.**  The share of odd `N < 2^K` whose mirror has a large Weyl mean is at most the
mirror-measure probability of a half-as-large Weyl mean plus the long-word mass, provided the
cells of the first `n` valuations are fine enough for the Lipschitz constant. -/
theorem share_weyl_bad_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsMirrorMeasure μ)
    (b : ℕ) (hb : 1 ≤ b) (h : ℤ) (L n K : ℕ) (hK : 1 ≤ K) {η : ℝ}
    (hlip : 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L / 3 ^ (n + 1) ≤ η / 2) :
    (((Finset.range (2 ^ K)).filter fun N : ℕ =>
        Odd N ∧ η ≤ ‖weylAvg b (mirrorNat N) h L‖).card : ℝ) / 2 ^ (K - 1) ≤
      μ.real {x | η / 2 ≤ ‖weylAvg b x h L‖} + longMass n K := by
  classical
  set S := shortWords n K with hS
  set O := (Finset.range (2 ^ K)).filter Odd with hO
  set bad' : Set ℝ := {x | η / 2 ≤ ‖weylAvg b x h L‖} with hbad'
  set A := (Finset.range (2 ^ K)).filter (fun N : ℕ => Odd N ∧ η ≤ ‖weylAvg b (mirrorNat N) h L‖) with hA
  set fib : (Fin n → ℕ) → Finset ℕ := fun w =>
    (Finset.range (2 ^ K)).filter (fun N => Odd N ∧ valWordN n N = w) with hfib
  set wl : (Fin n → ℕ) → List ℕ := fun w => List.ofFn fun i : Fin n => w i + 1 with hwl
  set T := S.filter fun w => cell (wl w) ⊆ bad' with hT
  have hwlpos : ∀ w, ∀ a ∈ wl w, 1 ≤ a := by
    intro w a ha
    simp only [hwl, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    omega
  have hwlsum : ∀ w, (wl w).sum = ∑ i, (w i + 1) := by intro w; simp [hwl, List.sum_ofFn]
  -- a bad integer forces its whole cell into the bad set
  have hkey : ∀ N, Odd N → η ≤ ‖weylAvg b (mirrorNat N) h L‖ → cell (wl (valWordN n N)) ⊆ bad' := by
    intro N hN hbadN y hy
    have hmem : mirrorNat N ∈ cell (wl (valWordN n N)) := by
      have hc := mirror_mem_cell_prefix (vals N) (vals_pos N hN) n
      have heq : (List.ofFn fun i : Fin n => vals N i) = wl (valWordN n N) := by
        simp only [hwl]
        congr 1
        funext i
        unfold valWordN
        have := vals_pos N hN i
        omega
      rw [heq] at hc
      exact hc
    have hdiam := cell_diameter (wl (valWordN n N)) (hwlpos _) hmem hy
    have hlen : (wl (valWordN n N)).length = n := by simp [hwl]
    rw [hlen] at hdiam
    have hlipb := norm_weylAvg_sub_le b hb h L (mirrorNat N) y
    have h3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
    have hstep : 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |mirrorNat N - y| ≤ η / 2 := by
      calc 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * |mirrorNat N - y|
          ≤ 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L * (1 / 3 ^ (n + 1)) := by gcongr
        _ = 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L / 3 ^ (n + 1) := by ring
        _ ≤ η / 2 := hlip
    have htri := norm_sub_norm_le (weylAvg b (mirrorNat N) h L) (weylAvg b y h L)
    show η / 2 ≤ ‖weylAvg b y h L‖
    linarith
  -- covering of the bad integers
  have hcover : A ⊆ (T.biUnion fib) ∪ O.filter (fun N => valWordN n N ∉ S) := by
    intro N hN
    simp only [hA, mem_filter] at hN
    by_cases hSN : valWordN n N ∈ S
    · refine mem_union_left _ (mem_biUnion.mpr ⟨valWordN n N, ?_, ?_⟩)
      · simp only [hT, mem_filter]
        exact ⟨hSN, hkey N hN.2.1 hN.2.2⟩
      · simp only [hfib, mem_filter]
        exact ⟨hN.1, hN.2.1, trivial⟩
    · refine mem_union_right _ ?_
      simp only [hO, mem_filter]
      exact ⟨⟨hN.1, hN.2.1⟩, hSN⟩
  have hK1 : 1 ≤ K := hK
  have hfibcard : ∀ w ∈ S, ((fib w).card : ℝ) = 2 ^ (K - 1 - ∑ i, (w i + 1)) := by
    intro w hw
    simp only [hfib]
    rw [card_fiber n K w (mem_shortWords.mp hw)]
    push_cast
    ring
  have hmaps : ∀ N ∈ O.filter (fun N => valWordN n N ∈ S), valWordN n N ∈ S :=
    fun N hN => (mem_filter.mp hN).2
  have hfib' : ∀ w ∈ S, (O.filter (fun N => valWordN n N ∈ S)).filter
      (fun N => valWordN n N = w) = fib w := by
    intro w hw
    ext N
    simp only [hO, hfib, mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4⟩
      exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h4 ▸ hw⟩, h4⟩
  have hcardgood : ((O.filter (fun N => valWordN n N ∈ S)).card : ℝ) =
      ∑ w ∈ S, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1)) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    exact sum_congr rfl (fun w hw => by rw [hfib' w hw, hfibcard w hw])
  have hcard := Finset.card_filter_add_card_filter_not (s := O) (fun N => valWordN n N ∈ S)
  have hOc : (O.card : ℝ) = 2 ^ (K - 1) := by rw [hO, card_odd_range K hK1]; push_cast; ring
  have hrest : ((O.filter (fun N => valWordN n N ∉ S)).card : ℝ) =
      2 ^ (K - 1) - ∑ w ∈ S, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1)) := by
    rw [← hOc, ← hcardgood, ← hcard]; push_cast; ring
  have hTS : T ⊆ S := filter_subset _ _
  have hAcard : (A.card : ℝ) ≤ ∑ w ∈ T, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1)) +
      (2 ^ (K - 1) - ∑ w ∈ S, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1))) := by
    calc (A.card : ℝ) ≤ ((T.biUnion fib) ∪ O.filter (fun N => valWordN n N ∉ S)).card := by
          exact_mod_cast card_le_card hcover
      _ ≤ ((T.biUnion fib).card : ℝ) + (O.filter (fun N => valWordN n N ∉ S)).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ (∑ w ∈ T, ((fib w).card : ℝ)) + (O.filter (fun N => valWordN n N ∉ S)).card := by
          gcongr
          exact_mod_cast card_biUnion_le
      _ = _ := by
          rw [hrest]
          congr 1
          exact sum_congr rfl (fun w hw => hfibcard w (hTS hw))
  -- the good cells: measure of their union
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  have hweight : ∀ U ⊆ S, (∑ w ∈ U, (2 : ℝ) ^ (K - 1 - ∑ i, (w i + 1))) / 2 ^ (K - 1) =
      ∑ w ∈ U, (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) := by
    intro U hU
    rw [Finset.sum_div]
    refine sum_congr rfl (fun w hw => ?_)
    have hs := mem_shortWords.mp (hU hw)
    rw [two_pow_sub_div_real _ _ (by omega)]
  have hcellmass : ∀ w, μ.real (cell (wl w)) = (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) := by
    intro w
    rw [measureReal_def, mirror_cell_mass hμ (wl w) (hwlpos w), ENNReal.toReal_pow, hwlsum]
    norm_num [one_div]
  have hdisj : (↑T : Set (Fin n → ℕ)).PairwiseDisjoint (fun w => cell (wl w)) := by
    intro w _ w' _ hne
    refine cell_disjoint (by simp [hwl]) (hwlpos w) (hwlpos w') ?_
    intro heq
    apply hne
    funext i
    have := congrArg (fun l : List ℕ => l.getD i 0) heq
    simp only [hwl, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at this
    simpa using this
  have hunion : ∑ w ∈ T, (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) ≤ μ.real bad' := by
    rw [← sum_congr rfl (fun w _ => hcellmass w),
      ← measureReal_biUnion_finset hdisj (fun w _ => (cell_compact (wl w)).measurableSet)
        (fun w _ => measure_ne_top _ _)]
    refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    exact (mem_filter.mp hw).2 hyw
  have hlong : longMass n K = 1 - ∑ w ∈ S, (1 / 2 : ℝ) ^ (∑ i, (w i + 1)) := rfl
  rw [div_le_iff₀ hpos]
  have h1 := hweight T hTS
  have h2 := hweight S le_rfl
  rw [div_eq_iff hpos.ne'] at h1 h2
  rw [hlong]
  have h3 := mul_le_mul_of_nonneg_right hunion hpos.le
  nlinarith

/-- Odd integers below `2^K` split along any predicate. -/
theorem card_odd_split (K : ℕ) (hK : 1 ≤ K) (p : ℕ → Prop) [DecidablePred p] :
    (((Finset.range (2 ^ K)).filter fun N => Odd N ∧ p N).card : ℝ) +
      ((Finset.range (2 ^ K)).filter fun N => Odd N ∧ ¬ p N).card = 2 ^ (K - 1) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.range (2 ^ K)).filter Odd) p
  rw [filter_filter, filter_filter, card_odd_range K hK] at h
  exact_mod_cast h

/-- **Weyl form (leaf).**  For every base `b`, frequency `h ≠ 0` and `η, δ > 0`, uniformly in
`L ≥ L₀` and `K ≥ K₀ + 3⌈log₃ b⌉L`, all but a `δ` share of odd `N < 2^K` have
`‖(1/L) Σ_{k<L} e(h b^k mirrorNat N)‖ < η`. -/
theorem collatz_mirror_weyl_log (b : ℕ) (hb : 2 ≤ b) (h : ℤ) (hh : h ≠ 0) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ L₀ K₀ : ℕ, ∀ L K : ℕ, L₀ ≤ L → K₀ + 3 * Nat.clog 3 b * L ≤ K →
      1 - δ ≤ (((Finset.range (2 ^ K)).filter fun N : ℕ =>
          Odd N ∧ ‖weylAvg b (mirrorNat N) h L‖ < η).card : ℝ) / 2 ^ (K - 1) := by
  classical
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  have : IsProbabilityMeasure ν := hν.1
  have hhm : Measurable hMap := by unfold hMap; fun_prop
  let μ : Measure ℝ := ν.map hMap
  have : IsProbabilityMeasure μ := inferInstance
  have hμ : IsMirrorMeasure μ := ⟨ν, hν, rfl⟩
  have hη2 : 0 < η / 2 := by linarith
  have hT := tendsto_measure_weyl_large hμ b hb h hh hη2
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((tendsto_order.1 hT).2 (δ / 2) (by linarith))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * Real.pi * |(h : ℝ)| / η) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < δ / 2)
    (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨L₀, 3 * m + K₁ + 1, fun L K hL hK => ?_⟩
  set c := Nat.clog 3 b with hc
  set n := c * L + m with hn
  have hK1 : 1 ≤ K := by omega
  have hKn : 3 * n + K₁ ≤ K := by rw [hn]; nlinarith
  -- the cells are fine enough
  have hb3 : (b : ℝ) ≤ 3 ^ c := by exact_mod_cast Nat.le_pow_clog (by norm_num) b
  have hbL : (b : ℝ) ^ L ≤ 3 ^ (c * L) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hb3 L
  have hlip : 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L / 3 ^ (n + 1) ≤ η / 2 := by
    have h3 : (3 : ℝ) ^ (n + 1) = 3 ^ (c * L) * 3 ^ (m + 1) := by rw [hn, ← pow_add]; ring_nf
    have hpos : (0 : ℝ) < 3 ^ (c * L) := by positivity
    have hpos' : (0 : ℝ) < 3 ^ (m + 1) := by positivity
    rw [h3, div_le_iff₀ (by positivity)]
    have hm' : 4 * Real.pi * |(h : ℝ)| / η < 3 ^ (m + 1) :=
      hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
    rw [div_lt_iff₀ hη] at hm'
    have h0 : 0 ≤ 2 * Real.pi * |(h : ℝ)| := by positivity
    calc 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L ≤ 2 * Real.pi * |(h : ℝ)| * 3 ^ (c * L) := by gcongr
      _ ≤ η / 2 * (3 ^ (c * L) * 3 ^ (m + 1)) := by nlinarith
  have hbad := share_weyl_bad_le hμ b (by omega) h L n K hK1 hlip
  -- the long-word mass is small
  have hlong : longMass n K ≤ (2 / 3 : ℝ) ^ K₁ := by
    refine (longMass_le n K).trans ?_
    have h1 : (2 / 3 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ (3 * n + K₁) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
    have h2' : ∀ n' : ℕ, (3 : ℝ) ^ n' * (2 / 3 : ℝ) ^ (3 * n' + K₁) =
        (8 / 9 : ℝ) ^ n' * (2 / 3 : ℝ) ^ K₁ := by
      intro n'
      rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]; norm_num
    have h2 := h2' n
    have h3 : (8 / 9 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K₁ := by positivity
    calc (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ K ≤ (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ (3 * n + K₁) := by gcongr
      _ = (8 / 9 : ℝ) ^ n * (2 / 3 : ℝ) ^ K₁ := h2
      _ ≤ 1 * (2 / 3 : ℝ) ^ K₁ := by gcongr
      _ = (2 / 3 : ℝ) ^ K₁ := one_mul _
  have hμL := hL₀ L hL
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  have hsplit := card_odd_split K hK1 (fun N => ‖weylAvg b (mirrorNat N) h L‖ < η)
  have hbadeq : (Finset.range (2 ^ K)).filter
      (fun N => Odd N ∧ ¬ ‖weylAvg b (mirrorNat N) h L‖ < η) =
      (Finset.range (2 ^ K)).filter (fun N => Odd N ∧ η ≤ ‖weylAvg b (mirrorNat N) h L‖) := by
    apply filter_congr; intro N _; simp only [not_lt]
  rw [hbadeq] at hsplit
  rw [div_le_iff₀ hpos] at hbad
  rw [le_div_iff₀ hpos]
  have hsum : μ.real {x | η / 2 ≤ ‖weylAvg b x h L‖} + longMass n K ≤ δ := by linarith
  have := mul_le_mul_of_nonneg_right hsum hpos.le
  linarith

/-! ### Digits from Weyl means -/

/-- **Deterministic step.**  For `x ∈ [0, 1)`, if the first `H` Weyl means are below `η`, the
block count of `w` in the first `L` digits is within `|w|/L + 2δ' + 1/(4δ'²(H+1)) + Hη` of
`b^{-|w|}`. -/
theorem balanced_err_le (b : ℕ) (hb : 2 ≤ b) (w : List ℕ) (hw : w ≠ []) (hwb : ∀ d ∈ w, d < b)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (L H : ℕ) (hL : 0 < L) {δ' η : ℝ} (hδ' : 0 < δ')
    (hδ'2 : δ' ≤ 1 / 2) (hW : ∀ k ∈ Icc 1 H, ‖weylAvg b x (k : ℤ) L‖ ≤ η) :
    |(countOccurrences w ((List.range L).map (digitOf b x)) : ℝ) / L - ((b : ℝ) ^ w.length)⁻¹|
      ≤ w.length / L + 2 * δ' + 1 / (4 * δ' ^ 2 * (H + 1)) + H * η := by
  classical
  have hxI : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hP : (0 : ℝ) < (b : ℝ) ^ w.length := by positivity
  have hlt : (blockNatVal b w : ℝ) + 1 ≤ (b : ℝ) ^ w.length := by
    exact_mod_cast blockNatVal_lt b w hwb
  have ha : (0 : ℝ) ≤ (blockNatVal b w : ℝ) / (b : ℝ) ^ w.length := by positivity
  have hac : (blockNatVal b w : ℝ) / (b : ℝ) ^ w.length ≤
      ((blockNatVal b w : ℝ) + 1) / (b : ℝ) ^ w.length := by gcongr; linarith
  have hc : ((blockNatVal b w : ℝ) + 1) / (b : ℝ) ^ w.length ≤ 1 := by
    rw [div_le_one hP]; exact hlt
  have hca : ((blockNatVal b w : ℝ) + 1) / (b : ℝ) ^ w.length -
      (blockNatVal b w : ℝ) / (b : ℝ) ^ w.length = ((b : ℝ) ^ w.length)⁻¹ := by
    rw [← sub_div]; ring
  have hu : ∀ k, 0 ≤ orbit b x k ∧ orbit b x k < 1 :=
    fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hET := PrimeModel.Quant.visit_err H (orbit b x) hu hδ' hδ'2 ha hac hc L hL
  rw [hca] at hET
  have hV := visitCount_eq_card_matchesAt b hb hxI w hwb L
  obtain ⟨hc1, hc2⟩ := card_filter_matchesAt_le (digitOf b x) w hw L
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  set V := visitCount (orbit b x) ((blockNatVal b w : ℝ) / (b : ℝ) ^ w.length)
    (((blockNatVal b w : ℝ) + 1) / (b : ℝ) ^ w.length) L with hVdef
  set cnt := countOccurrences w ((List.range L).map (digitOf b x)) with hcnt
  have hd : |(cnt : ℝ) / L - (V : ℝ) / L| ≤ w.length / L := by
    rw [← sub_div, abs_div, abs_of_pos hLR]
    gcongr
    rw [hV, abs_le]
    have e1 : (cnt : ℝ) ≤ ((Finset.range L).filter (MatchesAt (digitOf b x) w)).card := by
      exact_mod_cast hc1
    have e2 : (((Finset.range L).filter (MatchesAt (digitOf b x) w)).card : ℝ) ≤
        cnt + w.length := by exact_mod_cast hc2
    constructor <;> linarith
  have hF : 2 * ∑ k ∈ Icc 1 H, ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) L‖ /
      (Real.pi * k) ≤ H * η := by
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simp
    have hη : 0 ≤ η := (norm_nonneg _).trans (hW 1 (by simp; omega))
    have hterm : ∀ k ∈ Icc 1 H, ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) L‖ /
        (Real.pi * k) ≤ η / 2 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
      rw [fourierMean_orbit_eq, div_le_iff₀ (by positivity)]
      have h1 := hW k hk
      have h2 : (2 : ℝ) ≤ Real.pi * k := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hη]
    calc 2 * ∑ k ∈ Icc 1 H, ‖NormalNumbers.fourierMean (orbit b x) (k : ℤ) L‖ / (Real.pi * k)
        ≤ 2 * ∑ _k ∈ Icc 1 H, η / 2 := by have := sum_le_sum hterm; linarith
      _ = H * η := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  calc |(cnt : ℝ) / L - ((b : ℝ) ^ w.length)⁻¹|
      ≤ |(cnt : ℝ) / L - (V : ℝ) / L| + |(V : ℝ) / L - ((b : ℝ) ^ w.length)⁻¹| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

open Classical in
/-- **FROZEN (lap 19).  Collatz mirrors of almost all integers are normal at logarithmic
scale.**  For every base `b ≥ 2`, nonempty block `w` over `{0, …, b-1}` and `ε, δ > 0` there are
`L₀, K₀` such that for every `L ≥ L₀` and every `K ≥ K₀ + 3⌈log₃ b⌉L`, at least a `1 - δ` share
of the odd `N < 2^K` have the first `L` base-`b` digits of `mirrorNat N` `ε`-balanced on `w`.

Compare `collatz_mirror_normal_scale` (lap 16), where `K₀` depends on `L`.
PROVED lap 19 (`collatz_mirror_weyl_log` for each `1 ≤ k ≤ H`, `balanced_err_le`, union bound). -/
@[blueprint (title := "Collatz integers: the mirrors of almost all odd N below 2^K are normal at scale proportional to log N")]
theorem collatz_mirror_normal_log (b : ℕ) (hb : 2 ≤ b) (w : List ℕ) (hw : w ≠ [])
    (hwb : ∀ d ∈ w, d < b) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L₀ K₀ : ℕ, ∀ L K : ℕ, L₀ ≤ L → K₀ + 3 * Nat.clog 3 b * L ≤ K →
      1 - δ ≤ (((Finset.range (2 ^ K)).filter fun N : ℕ => Odd N ∧
          BalancedAt b w ε L (Int.fract (mirrorNat N))).card : ℝ) / 2 ^ (K - 1) := by
  classical
  set δ' : ℝ := min (ε / 8) (1 / 2) with hδ'def
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'ε : δ' ≤ ε / 8 := min_le_left _ _
  obtain ⟨H, hH⟩ := exists_nat_gt (1 / (4 * δ' ^ 2 * (ε / 8)))
  set η : ℝ := ε / (8 * ((H : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hδH : 0 < δ / ((H : ℝ) + 1) := by positivity
  have hk : ∀ k ∈ Icc 1 H, ∃ L₀ K₀ : ℕ, ∀ L K : ℕ, L₀ ≤ L → K₀ + 3 * Nat.clog 3 b * L ≤ K →
      1 - δ / ((H : ℝ) + 1) ≤ (((Finset.range (2 ^ K)).filter fun N : ℕ =>
        Odd N ∧ ‖weylAvg b (mirrorNat N) (k : ℤ) L‖ < η).card : ℝ) / 2 ^ (K - 1) := by
    intro k hk
    have hk0 : (k : ℤ) ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    exact collatz_mirror_weyl_log b hb k hk0 η _ hη hδH
  choose! L0 K0 hLK using hk
  obtain ⟨Lw, hLw⟩ := exists_nat_gt (8 * (w.length : ℝ) / ε)
  refine ⟨∑ k ∈ Icc 1 H, L0 k + Lw + 1, ∑ k ∈ Icc 1 H, K0 k + 1, fun L K hL hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hL0 : 0 < L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  -- each frequency's bad set is small
  set badk : ℕ → Finset ℕ := fun k => (Finset.range (2 ^ K)).filter
    (fun N => Odd N ∧ ¬ ‖weylAvg b (mirrorNat N) (k : ℤ) L‖ < η) with hbadk
  have hbadk_le : ∀ k ∈ Icc 1 H, ((badk k).card : ℝ) ≤ δ / ((H : ℝ) + 1) * 2 ^ (K - 1) := by
    intro k hkm
    have hLk : L0 k ≤ L := by
      have := single_le_sum (f := L0) (fun _ _ => Nat.zero_le _) hkm; omega
    have hKk : K0 k + 3 * Nat.clog 3 b * L ≤ K := by
      have := single_le_sum (f := K0) (fun _ _ => Nat.zero_le _) hkm; omega
    have h1 := hLK k hkm L K hLk hKk
    rw [le_div_iff₀ hpos] at h1
    have h2 := card_odd_split K hK1 (fun N => ‖weylAvg b (mirrorNat N) (k : ℤ) L‖ < η)
    simp only [hbadk]
    nlinarith
  -- outside the bad sets the digits are balanced
  set D := (Finset.range (2 ^ K)).filter
    (fun N => Odd N ∧ ¬ BalancedAt b w ε L (Int.fract (mirrorNat N))) with hD
  have hDsub : D ⊆ (Icc 1 H).biUnion badk := by
    intro N hN
    simp only [hD, mem_filter] at hN
    obtain ⟨hNr, hNo, hNb⟩ := hN
    by_contra hcon
    apply hNb
    have hgood : ∀ k ∈ Icc 1 H, ‖weylAvg b (mirrorNat N) (k : ℤ) L‖ ≤ η := by
      intro k hkm
      by_contra hk'
      apply hcon
      rw [mem_biUnion]
      exact ⟨k, hkm, by simp only [hbadk, mem_filter]; exact ⟨hNr, hNo, by linarith⟩⟩
    have hx0 : 0 ≤ mirrorNat N := le_trans (by norm_num) (mirror_ge_one_third (vals N))
    have hx1 : mirrorNat N < 1 :=
      lt_of_le_of_lt (mirror_le_two_fifths (vals N) (vals_pos N hNo)) (by norm_num)
    have hfr : Int.fract (mirrorNat N) = mirrorNat N := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
    unfold BalancedAt
    rw [hfr]
    have herr := balanced_err_le b hb w hw hwb (mirrorNat N) hx0 hx1 L H hL0 hδ'0 hδ'2 hgood
    have e1 : (w.length : ℝ) / L < ε / 8 := by
      rw [div_lt_iff₀ hLR]
      have hLw' : (Lw : ℝ) < L := by exact_mod_cast (show Lw < L by omega)
      rw [div_lt_iff₀ hε] at hLw
      nlinarith
    have e2 : 1 / (4 * δ' ^ 2 * ((H : ℝ) + 1)) < ε / 8 := by
      have hq : 0 < 4 * δ' ^ 2 * (ε / 8) := by positivity
      rw [div_lt_iff₀ hq] at hH
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have e3 : (H : ℝ) * η < ε / 8 := by
      rw [hηdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hDcard : (D.card : ℝ) ≤ δ * 2 ^ (K - 1) := by
    calc (D.card : ℝ) ≤ ((Icc 1 H).biUnion badk).card := by exact_mod_cast card_le_card hDsub
      _ ≤ ∑ k ∈ Icc 1 H, ((badk k).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _k ∈ Icc 1 H, δ / ((H : ℝ) + 1) * 2 ^ (K - 1) := sum_le_sum hbadk_le
      _ = (H : ℝ) / ((H : ℝ) + 1) * δ * 2 ^ (K - 1) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
      _ ≤ 1 * δ * 2 ^ (K - 1) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = δ * 2 ^ (K - 1) := by ring
  have hsplit := card_odd_split K hK1 (fun N => BalancedAt b w ε L (Int.fract (mirrorNat N)))
  rw [le_div_iff₀ hpos]
  simp only [hD] at hDcard
  linarith

end NormalNumbers.CollatzMirror
