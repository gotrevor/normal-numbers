/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import Architect
import NormalNumbers.CollatzMirror.FourierLattice

/-!
# The Collatz-mirror Fourier input as a path statistic of the triangle, and its twists

Paper source: `docs/conjecture-pool/collatz-fourier.md` (pool row A3 through the Collatz-mirror
thread).  `ν` is a two-map measure (`IsTwoMapMeasure`) and `nuHat ν ξ = ∫ e(ξx) dν`.

* `nuHat_renewal_finite`, `hasSum_nuHat_renewal` (2.1): unrolling the `x/2` branch,
  `ν̂(ξ) = Σ_{g≥1} 2^{-g} e(ξ/(3·2^g)) ν̂(ξ/(3·2^g))`.
* `pathG ν c n j` (3.1): the twisted path recursion.  A step from `(n, j)` moves `g + 1` rows
  down and one column right.  It picks up the twisted site phase `e((c 2^m mod 3^l)/3^l)` at the
  landing site `(m, l)` when `m ≥ 0`.  The part of the walk that lands below row 0 is the
  c-independent real tail `tailG ν n j`.  The twisted axis value is `Ψ_c(x) = pathG ν c x 0`.
* `pathG_one` (2.2 / 3.1): `pathG ν 1 n j = ν̂(2^n / 3^j)`, so `Ψ_1(x) = ν̂(2^x)`.
* `pathG_congr` (3.1): `pathG ν c n j` depends only on `c mod 3^(n+j)`.
* `pathTriG`, `pathTriG_one` (3.5): the triangle twist, which twists only the sites in the
  triangle (`3^l ≤ 2^m`) and keeps the c = 1 value below it.  Again `= ν̂(2^n/3^j)` at c = 1.
* `sum_units_exp_eq_zero` (3.3, Ramanujan): for `m ≥ 2` and `3 ∤ a`,
  `Σ_{c < 3^m, 3 ∤ c} e(c a / 3^m) = 0`.
* `exists_twist_mul_two_pow` (3.2): every unit residue is `c · 2^x` for some unit twist `c`.
* `DualSyracuseUniform ν` (3.2, named, open): a summable bound on `‖Ψ_c(x)‖` uniform in the
  unit twist `c`.  `summable_axis_of_dualSyracuseUniform`: it gives the first conjunct of
  `AxisSummable`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Finset Filter Topology
open NormalNumbers.CollatzMirror

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp

theorem ex_nat_add (q : ℕ) (t : ℝ) : ex ((q : ℝ) + t) = ex t := by
  unfold ex
  push_cast
  rw [mul_add, Complex.exp_add]
  have : Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) = q * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I q
  rw [this, one_mul]

/-- `‖ν̂(ξ)‖ ≤ 1` for a two-map measure. -/
theorem norm_nuHat_le_one {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    ‖nuHat ν ξ‖ ≤ 1 := by
  have := hν.1
  unfold nuHat
  have h1 : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * ξ * x)‖ = 1 := fun x => by
    rw [Complex.norm_exp]
    simp
  calc ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν‖
      ≤ 1 * ν.real Set.univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (h1 x).le)
    _ = 1 := by simp

/-! ## The renewal identity -/

/-- **Renewal identity, finite form.**  Unrolling the `x/2` branch `G` times. -/
theorem nuHat_renewal_finite {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) (G : ℕ) :
    nuHat ν ξ = (∑ g ∈ range G, (1 / 2 : ℂ) ^ (g + 1) * ex (ξ / (3 * 2 ^ (g + 1))) *
        nuHat ν (ξ / (3 * 2 ^ (g + 1)))) + (1 / 2 : ℂ) ^ G * nuHat ν (ξ / 2 ^ G) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [ih, sum_range_succ, nuHat_selfSimilar hν (ξ / 2 ^ G)]
    have h1 : ξ / 2 ^ G / 2 = ξ / 2 ^ (G + 1) := by rw [pow_succ]; field_simp
    have h2 : ξ / 2 ^ G / 6 = ξ / (3 * 2 ^ (G + 1)) := by rw [pow_succ]; field_simp; ring
    rw [h1, h2]
    unfold ex
    ring

/-- **Renewal identity.**  `ν̂(ξ) = Σ_{g≥0} 2^{-(g+1)} e(ξ/(3·2^(g+1))) ν̂(ξ/(3·2^(g+1)))`: the law
identity `X = (1 + X')/(3·2^g)` with `g` geometric. -/
@[blueprint (title := "Collatz mirror: the renewal identity for the two-map Fourier transform")]
theorem hasSum_nuHat_renewal {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    HasSum (fun g : ℕ => (1 / 2 : ℂ) ^ (g + 1) * ex (ξ / (3 * 2 ^ (g + 1))) *
      nuHat ν (ξ / (3 * 2 ^ (g + 1)))) (nuHat ν ξ) := by
  set f : ℕ → ℂ := fun g => (1 / 2 : ℂ) ^ (g + 1) * ex (ξ / (3 * 2 ^ (g + 1))) *
      nuHat ν (ξ / (3 * 2 ^ (g + 1))) with hfdef
  have hf : ∀ g, ‖f g‖ ≤ (1 / 2 : ℝ) ^ (g + 1) := fun g => by
    simp only [hfdef, norm_mul, norm_pow, norm_ex, mul_one]
    calc ‖(1 / 2 : ℂ)‖ ^ (g + 1) * ‖nuHat ν (ξ / (3 * 2 ^ (g + 1)))‖
        ≤ ‖(1 / 2 : ℂ)‖ ^ (g + 1) * 1 := by gcongr; exact norm_nuHat_le_one hν _
      _ = (1 / 2 : ℝ) ^ (g + 1) := by simp
  have hs : Summable fun g => ‖f g‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf
      ((summable_nat_add_iff 1).2 summable_geometric_two)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs]
  have hrem : Tendsto (fun G : ℕ => (1 / 2 : ℂ) ^ G * nuHat ν (ξ / 2 ^ G)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun G : ℕ => (1 / 2 : ℝ) ^ G)
    · intro G
      rw [norm_mul, norm_pow]
      calc ‖(1 / 2 : ℂ)‖ ^ G * ‖nuHat ν (ξ / 2 ^ G)‖ ≤ ‖(1 / 2 : ℂ)‖ ^ G * 1 := by
            gcongr; exact norm_nuHat_le_one hν _
        _ = (1 / 2 : ℝ) ^ G := by simp
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun G : ℕ => ∑ g ∈ range G, f g) =
      fun G => nuHat ν ξ - (1 / 2 : ℂ) ^ G * nuHat ν (ξ / 2 ^ G) := by
    funext G
    rw [nuHat_renewal_finite hν ξ G]
    ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := nuHat ν ξ)).sub hrem

/-! ## Site phases -/

/-- The twisted site point `(c 2^m mod 3^l) / 3^l`. -/
noncomputable def sitePhase (c m l : ℕ) : ℝ := ((c * 2 ^ m % 3 ^ l : ℕ) : ℝ) / 3 ^ l

/-- The phase only sees the residue: `e(c 2^m / 3^l) = e(sitePhase c m l)`. -/
theorem ex_eq_ex_sitePhase (c m l : ℕ) :
    ex ((c * 2 ^ m : ℕ) / 3 ^ l) = ex (sitePhase c m l) := by
  unfold sitePhase
  have h := Nat.div_add_mod (c * 2 ^ m) (3 ^ l)
  have hpos : (3 : ℝ) ^ l ≠ 0 := by positivity
  have : ((c * 2 ^ m : ℕ) : ℝ) / 3 ^ l =
      ((c * 2 ^ m / 3 ^ l : ℕ) : ℝ) + ((c * 2 ^ m % 3 ^ l : ℕ) : ℝ) / 3 ^ l := by
    conv_lhs => rw [← h]
    push_cast
    field_simp
  rw [this, ex_nat_add]

/-! ## The twisted path recursion -/

/-- The c-independent tail: the steps from `(n, j)` that land below row 0, each continued by the
real transform at the small frequency `2^n / (3^(j+1) 2^(n+g+1))`. -/
noncomputable def tailG (ν : Measure ℝ) (n j : ℕ) : ℂ :=
  ∑' g : ℕ, (1 / 2 : ℂ) ^ (n + g + 1) *
    ex ((2 : ℝ) ^ n / (3 ^ (j + 1) * 2 ^ (n + g + 1))) *
      nuHat ν ((2 : ℝ) ^ n / (3 ^ (j + 1) * 2 ^ (n + g + 1)))

/-- **The twisted path recursion** `G_c(n, j)`.  A step of `g + 1` rows lands at
`(n - g - 1, j + 1)` with the twisted site phase.  `Ψ_c(x) = pathG ν c x 0`. -/
noncomputable def pathG (ν : Measure ℝ) (c : ℕ) : ℕ → ℕ → ℂ
  | n, j => (∑ g : Fin n, (1 / 2 : ℂ) ^ (g.1 + 1) * ex (sitePhase c (n - g.1 - 1) (j + 1)) *
      pathG ν c (n - g.1 - 1) (j + 1)) + tailG ν n j
termination_by n => n
decreasing_by have := g.2; omega

/-- **`Ψ_1 = ν̂`.**  At `c = 1` the twisted path recursion is the Fourier transform:
`pathG ν 1 n j = ν̂(2^n / 3^j)`.  In particular `Ψ_1(x) = ν̂(2^x)`. -/
@[blueprint (title := "Collatz mirror: the axis transform is the untwisted path phase statistic")]
theorem pathG_one {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (n j : ℕ) :
    pathG ν 1 n j = nuHat ν ((2 : ℝ) ^ n / 3 ^ j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rw [pathG]
    have hS := hasSum_nuHat_renewal hν ((2 : ℝ) ^ n / 3 ^ j)
    rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n]
    rw [← Fin.sum_univ_eq_sum_range (fun g => (1 / 2 : ℂ) ^ (g + 1) *
      ex ((2 : ℝ) ^ n / 3 ^ j / (3 * 2 ^ (g + 1))) *
        nuHat ν ((2 : ℝ) ^ n / 3 ^ j / (3 * 2 ^ (g + 1)))) n]
    -- v4.36 port: `congrArg₂` instead of `congr 1` (which whnf-unfolds `ℂ`/`ℝ` arithmetic).
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun g _ => ?_
      have hg := g.2
      have key : (2 : ℝ) ^ n / 3 ^ j / (3 * 2 ^ (g.1 + 1)) = (2 : ℝ) ^ (n - g.1 - 1) / 3 ^ (j + 1) := by
        have hn : (2 : ℝ) ^ n = 2 ^ (n - g.1 - 1) * 2 ^ (g.1 + 1) := by
          -- v4.36 port: rewrite the exponent instead of `congr 1`.
          rw [← pow_add, show n - g.1 - 1 + (g.1 + 1) = n by omega]
        rw [hn, pow_succ (3 : ℝ) j]
        field_simp
      rw [ih (n - g.1 - 1) (by omega), ← ex_eq_ex_sitePhase, key]
      simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat]
    · unfold tailG
      -- v4.36 port: `tsum_congr` instead of `congr 1; funext` (same reason).
      refine tsum_congr fun g => ?_
      have key : (2 : ℝ) ^ n / 3 ^ j / (3 * 2 ^ (g + n + 1)) =
          (2 : ℝ) ^ n / (3 ^ (j + 1) * 2 ^ (n + g + 1)) := by
        rw [pow_succ (3 : ℝ) j, show g + n + 1 = n + g + 1 by ring]
        field_simp
      rw [key, show g + n + 1 = n + g + 1 by ring]

theorem pathG_one_axis {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (x : ℕ) :
    pathG ν 1 x 0 = nuHat ν ((2 : ℝ) ^ x) := by
  rw [pathG_one hν]
  simp

/-- **Locality.**  `pathG ν c n j` depends only on `c mod 3^(n+j)`: the walk from `(n, j)` lands
only at sites `(m, l)` with `m + l ≤ n + j`. -/
theorem pathG_congr (ν : Measure ℝ) {c c' n j : ℕ} (h : c % 3 ^ (n + j) = c' % 3 ^ (n + j)) :
    pathG ν c n j = pathG ν c' n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rw [pathG, pathG]
    -- v4.36 port: `congrArg` instead of `congr 1` (which whnf-unfolds `ℂ`/`ℝ` arithmetic).
    refine congrArg (· + tailG ν n j) ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    have hg := g.2
    have hmod : c ≡ c' [MOD 3 ^ (n + j)] := h
    have h1 : c * 2 ^ (n - g.1 - 1) % 3 ^ (j + 1) = c' * 2 ^ (n - g.1 - 1) % 3 ^ (j + 1) :=
      ((hmod.of_dvd (pow_dvd_pow 3 (by omega))).mul_right _)
    have h2 : c % 3 ^ (n - g.1 - 1 + (j + 1)) = c' % 3 ^ (n - g.1 - 1 + (j + 1)) :=
      hmod.of_dvd (pow_dvd_pow 3 (by omega))
    unfold sitePhase
    rw [h1, ih (n - g.1 - 1) (by omega) h2]

/-! ## The triangle twist -/

/-- The triangle-twist phase: twisted inside the triangle (`3^l ≤ 2^m`), the c = 1 value below. -/
noncomputable def triPhase (c m l : ℕ) : ℝ :=
  if 3 ^ l ≤ 2 ^ m then sitePhase c m l else sitePhase 1 m l

/-- **The triangle-twist path recursion** (paper 3.5). -/
noncomputable def pathTriG (ν : Measure ℝ) (c : ℕ) : ℕ → ℕ → ℂ
  | n, j => (∑ g : Fin n, (1 / 2 : ℂ) ^ (g.1 + 1) * ex (triPhase c (n - g.1 - 1) (j + 1)) *
      pathTriG ν c (n - g.1 - 1) (j + 1)) + tailG ν n j
termination_by n => n
decreasing_by have := g.2; omega

/-- At `c = 1` the triangle twist is the Fourier transform too. -/
theorem pathTriG_one {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (n j : ℕ) :
    pathTriG ν 1 n j = nuHat ν ((2 : ℝ) ^ n / 3 ^ j) := by
  rw [← pathG_one hν]
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rw [pathTriG, pathG]
    -- v4.36 port: `congrArg` instead of `congr 1` (which whnf-unfolds `ℂ`/`ℝ` arithmetic).
    refine congrArg (· + tailG ν n j) ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    have hg := g.2
    have : triPhase 1 (n - g.1 - 1) (j + 1) = sitePhase 1 (n - g.1 - 1) (j + 1) := by
      unfold triPhase; split_ifs <;> rfl
    rw [this, ih (n - g.1 - 1) (by omega)]

/-! ## Twists realize every unit frequency; Ramanujan sums -/

/-- **Every unit residue is a twisted axis frequency.**  For `3 ∤ u` there is a unit twist
`c < 3^M` with `c · 2^x ≡ u (mod 3^M)`. -/
@[blueprint (title := "Collatz mirror: the twists realize every unit frequency on the 2^x axis")]
theorem exists_twist_mul_two_pow (x M u : ℕ) (hM : 1 ≤ M) (hu : ¬ 3 ∣ u) :
    ∃ c < 3 ^ M, ¬ 3 ∣ c ∧ c * 2 ^ x % 3 ^ M = u % 3 ^ M := by
  have : NeZero (3 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
  have hcop : Nat.Coprime (2 ^ x) (3 ^ M) := Nat.Coprime.pow x M (by decide)
  set v := ZMod.unitOfCoprime (2 ^ x) hcop
  set c := ((u : ZMod (3 ^ M)) * ((v⁻¹ : (ZMod (3 ^ M))ˣ) : ZMod (3 ^ M))).val with hc
  have hcz : ((c * 2 ^ x : ℕ) : ZMod (3 ^ M)) = (u : ZMod (3 ^ M)) := by
    push_cast
    rw [hc, ZMod.natCast_zmod_val]
    have : ((2 : ZMod (3 ^ M)) ^ x) = (v : ZMod (3 ^ M)) := by
      simp [v, ZMod.coe_unitOfCoprime]
    rw [this, mul_assoc, Units.inv_mul, mul_one]
  have hmod : c * 2 ^ x % 3 ^ M = u % 3 ^ M := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcz
  refine ⟨c, ZMod.val_lt _, ?_, hmod⟩
  intro h3
  apply hu
  have h3' : 3 ∣ c * 2 ^ x % 3 ^ M := by
    rw [Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))]
    exact dvd_mul_of_dvd_left h3 _
  rw [hmod, Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))] at h3'
  exact h3'

/-- **Ramanujan sum over the units mod `3^m`**, `m ≥ 2`: `Σ_{c<3^m, 3∤c} e(ca/3^m) = 0` for
`3 ∤ a`.  This is the averaging step of the second-moment bound (paper 3.3). -/
@[blueprint (title := "Collatz mirror: unit Ramanujan sums mod 3^m vanish for m ≥ 2")]
theorem sum_units_exp_eq_zero {m a : ℕ} (hm : 2 ≤ m) (ha : ¬ 3 ∣ a) :
    ∑ c ∈ (range (3 ^ m)).filter (fun c => ¬ 3 ∣ c), ex ((c * a : ℕ) / 3 ^ m) = 0 := by
  set N := 3 ^ m with hN
  have hN0 : N ≠ 0 := pow_ne_zero m (by norm_num)
  have hcop : a.Coprime N :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ha).symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a / N)) with hζ
  have hprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp_of_coprime a N hN0 hcop
  have hpow : ∀ c : ℕ, ex ((c * a : ℕ) / 3 ^ m) = ζ ^ c := fun c => by
    unfold ex
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [hN]
    push_cast
    ring
  simp_rw [hpow]
  have hm1 : N = 3 * 3 ^ (m - 1) := by
    rw [hN, ← pow_succ']; congr 1; omega
  have hall : ∑ c ∈ range N, ζ ^ c = 0 := hprim.geom_sum_eq_zero (by
    rw [hm1]; have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num); omega)
  have hprim3 : IsPrimitiveRoot (ζ ^ 3) (3 ^ (m - 1)) := hprim.pow (by omega) hm1
  have hthree : ∑ d ∈ range (3 ^ (m - 1)), (ζ ^ 3) ^ d = 0 := hprim3.geom_sum_eq_zero (by
    have : 3 ≤ 3 ^ (m - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have hdvd : ∑ c ∈ (range N).filter (fun c => 3 ∣ c), ζ ^ c =
      ∑ d ∈ range (3 ^ (m - 1)), (ζ ^ 3) ^ d := by
    apply Finset.sum_nbij' (fun c => c / 3) (fun d => 3 * d)
    · intro c hc
      simp only [mem_filter, mem_range] at hc ⊢
      omega
    · intro d hd
      simp only [mem_filter, mem_range] at hd ⊢
      omega
    · intro c hc
      simp only [mem_filter, mem_range] at hc
      omega
    · intro d _
      omega
    · intro c hc
      simp only [mem_filter, mem_range] at hc
      rw [← pow_mul]
      congr 1
      omega
  have := Finset.sum_filter_not_add_sum_filter (range N) (fun c => 3 ∣ c) (fun c => ζ ^ c)
  rw [hdvd, hthree, add_zero, hall] at this
  exact this

/-! ## The uniform question -/

/-- **DualSyracuseUniform** (paper 3.2, named, open): the twisted axis values have a summable
bound that is uniform over all unit twists.  It is the Tao-type estimate for the dual Syracuse
variable (multiplier `+2`); this is the crux. -/
def DualSyracuseUniform (ν : Measure ℝ) : Prop :=
  ∃ B : ℕ → ℝ, Summable B ∧ ∀ x c : ℕ, ¬ 3 ∣ c → ‖pathG ν c x 0‖ ≤ B x

/-- The uniform bound gives the first conjunct of `AxisSummable`. -/
theorem summable_axis_of_dualSyracuseUniform {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (h : DualSyracuseUniform ν) : Summable fun x : ℕ => ‖nuHat ν ((2 : ℝ) ^ x)‖ := by
  obtain ⟨B, hB, hle⟩ := h
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hB
  rw [← pathG_one_axis hν]
  exact hle x 1 (by norm_num)

end NormalNumbers.ConjecturePoolCollatzFourier
