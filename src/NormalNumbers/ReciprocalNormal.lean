/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtCantorAbs
import NormalNumbers.CantorSelfSimilar
import NormalNumbers.ExplicitOmegaK

/-!
# Bugeaud Problems 10.17 / 10.18 (Rivoal): computable `ξ` normal with `1/ξ` not normal

Audit: `docs/BAD-NORMAL-AUDIT-2026-10-03.md` §B (sweep `docs/OPEN-PROBLEMS-SWEEP-2026-10-03b.md` §4).

**Target.**  Bugeaud, *Distribution modulo one and Diophantine approximation* (2012), Ch. 10:
"Problem 10.17.  Let `b ≥ 2` be an integer.  To give an explicit example of a positive real number
`ξ` which is simply normal (resp., normal) to base `b` and for which `1/ξ` is not simply normal
(resp., not normal) to base `b`.  Problem 10.18.  To give an explicit example of a positive real
number `ξ` which is absolutely normal and for which `1/ξ` does not share this property."
Also Bergelson–Downarowicz 2506.12929 §8.6 Q1 ("Is the reciprocal of a normal number always
normal?").  **Existence** (non-constructive): Manai 2609.24665 Thm 1.2 (`thm:2`), whose proof sends
a.e. point of a non-normal self-similar measure through a local inverse of a non-affine `C²` map.

**Mechanism** (the `ExplicitSquare` row-3 pipeline with `F = 1/t` in place of `√`): `F(t) = 1/t`
is `C²` on `(0, ∞)` with `F'' = 2/t³ ∈ [2, 16]` on `[1/2, 1]`, so Baker–Banaji gives polynomial
decay of the law of `1/cantorReal ω`; the all-bases derandomizer gives a computable `e` with
`ξ = 1/cantorReal e` absolutely normal, while `1/ξ = cantorReal e` never contains the block `11`.

* `exists_computable_absNormal_recip_not_normal`: 10.18, and 10.17 (normal version) for `b = 2`,
  on the refereed `BakerBanajiQuarterCantor` only.
* `exists_computable_absNormal_recip_not_simplyNormal`: 10.17 in both versions for **every**
  `b ≥ 2`, via the sparse base-`b` Cantor point `ySparse b e` (digit `0` has frequency `≥ 2/3`),
  on the cited `Literature.BakerBanajiSparse` (same Baker–Banaji corollary, another self-similar
  measure; refereed 2026-10-03, 93%).

⚠️ Same seam as `ExplicitSquare` / `ExplicitPQ`: corollary-sized, harvest it inside a note.
-/

open MeasureTheory Filter Topology

namespace NormalNumbers.ReciprocalNormal

open ExplicitSquare Derandomize SqrtCantorAbs ExplicitOmegaK

/-! ## `1/t` meets the Baker–Banaji hypotheses -/

/-- `t ↦ 1/t` is `C²` on `(0, ∞)` and has `(1/t)'' = 2/t³ ≠ 0` on `[1/2, 1]`.

Proved: `one_div` turns it into `Inv.inv`; `contDiffAt_inv` off `0`; `deriv_inv'` gives
`deriv (·⁻¹) = fun x => -(x²)⁻¹`, whose derivative at `t ≠ 0` is `2t/(t²)² ≠ 0`
(`HasDerivAt.inv` of `hasDerivAt_pow`, negated). -/
theorem inv_bakerBanaji_hyp :
    ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (1 / 2 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 2 (fun t : ℝ => 1 / t) U ∧
      ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, deriv (deriv fun t : ℝ => 1 / t) t ≠ 0 := by
  have hf : (fun t : ℝ => 1 / t) = fun t => t⁻¹ := funext fun t => one_div t
  refine ⟨Set.Ioi 0, isOpen_Ioi,
    fun t ht => show t ∈ Set.Ioi 0 from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht.1, ?_, ?_⟩
  · intro x hx
    rw [hf]
    exact (contDiffAt_inv ℝ (ne_of_gt (Set.mem_Ioi.1 hx))).contDiffWithinAt
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1)
    rw [hf, deriv_inv']
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (-(-(2 * t) / (t ^ 2) ^ 2)) t :=
      (h1.inv (pow_ne_zero 2 ht0)).neg
    rw [h2.deriv]
    have : 0 < 2 * t / (t ^ 2) ^ 2 := by
      have htp : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      positivity
    simpa [neg_div, neg_neg] using this.ne'

/-- **Polynomial decay of the law of `1/cantorReal`**, from the refereed Baker–Banaji input. -/
theorem polyDecay_inv (hBB : BakerBanajiQuarterCantor) : PolyDecay fun t : ℝ => 1 / t := by
  obtain ⟨U, hU, hsub, hC2, hF''⟩ := inv_bakerBanaji_hyp
  exact hBB _ U hU hsub hC2 hF''

/-! ## Exact lower approximations of `1/cantorReal` -/

/-- Lower approximation of `1/y` from a prefix `p` of length `D`: `3/2` for `D ≤ 1`, else
`4^D/(Y + 1)` with `Y = ⌊y·4^D⌋` (`Yp`, read from `p`). -/
noncomputable def Ainv (p : List Bool) : ℝ :=
  if p.length ≤ 1 then 3 / 2 else (4 : ℝ) ^ p.length / ((Yp p : ℝ) + 1)

/-- Its base-`b` floors. -/
def PsiInv (b m : ℕ) (p : List Bool) : ℕ :=
  if p.length ≤ 1 then 3 * b ^ m / 2 else b ^ m * 4 ^ p.length / (Yp p + 1)

theorem Ainv_nonneg (p : List Bool) : 0 ≤ Ainv p := by
  unfold Ainv; split_ifs <;> positivity

/-- **Leaf: exact floors.**  Confidence 92%.  Proof: `⌊(3/2)·bᵐ⌋₊ = 3bᵐ/2` and
`⌊4^D bᵐ/(Y+1)⌋₊ = bᵐ4^D/(Y+1)` by `Nat.floor_div_eq_div` after `push_cast`. -/
theorem PsiInv_eq (b m : ℕ) (p : List Bool) : PsiInv b m p = ⌊Ainv p * (b : ℝ) ^ m⌋₊ := by
  unfold PsiInv Ainv
  split_ifs
  · rw [show (3 / 2 : ℝ) * (b : ℝ) ^ m = ((3 * b ^ m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_div_eq_div]
  · rw [show (4 : ℝ) ^ p.length / ((Yp p : ℝ) + 1) * (b : ℝ) ^ m =
      ((b ^ m * 4 ^ p.length : ℕ) : ℝ) / ((Yp p + 1 : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_div_eq_div]

/-- **Leaf: primitive recursive floors.**  Confidence 92%.  Proof: `primrec_Yp`, `primrec_pow`,
`nat_mul`, `nat_div`, `Primrec.ite` on `p.length ≤ 1` (as in `SqrtCantorAbs.primrec_Psi`). -/
theorem primrec_PsiInv : Primrec fun x : ℕ × ℕ × List Bool => PsiInv x.1 x.2.1 x.2.2 := by
  have hL := Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool)))
  have hY := primrec_Yp.comp (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool)))
  have hB := ComputableNormal.primrec_pow.comp (Primrec.fst (α := ℕ) (β := ℕ × List Bool))
    (Primrec.fst.comp Primrec.snd)
  have hD := ComputableNormal.primrec_pow.comp (Primrec.const 4) hL
  have h1 := Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.const 3) hB) (Primrec.const 2)
  have h2 := Primrec.nat_div.comp (Primrec.nat_mul.comp hB hD)
    (Primrec.succ.comp hY)
  exact (Primrec.ite (PrimrecRel.comp Primrec.nat_le hL (Primrec.const 1)) h1 h2).of_eq
    fun x => rfl

/-- **Leaf: the sandwich `Ainv (pre ω D) ≤ 1/y ≤ Ainv (pre ω D) + 2^{-D}`**, `y = cantorReal ω`.

Confidence 88%.  Proof: `y ∈ [1/2, 2/3]` (digit `0` is `1`; the free digits sum to at most
`Σ_k 2^{-(2k+3)} = 1/6`), so `1/y ∈ [3/2, 2]`, which settles `D ≤ 1` (`3/2 + 1/2 = 2`).  For
`D ≥ 2`, `Y/4^D ≤ y < (Y+1)/4^D` (`Yp_pre`), so `4^D/(Y+1) < 1/y` and
`1/y − 4^D/(Y+1) = ((Y+1)/4^D − y)/(y·(Y+1)/4^D) ≤ 4^{-D}/y² ≤ 4·4^{-D} ≤ 2^{-D}`. -/
theorem Ainv_bounds (ω : ℕ → Bool) (D : ℕ) :
    Ainv (pre ω D) ≤ 1 / cantorReal ω ∧ 1 / cantorReal ω ≤ Ainv (pre ω D) + (1 / 2 : ℝ) ^ D := by
  have hlo := OmegaKApprox.one_half_le_cantorReal ω
  have hhi := OmegaKApprox.cantorReal_le_two_thirds ω
  set y := cantorReal ω with hydef
  have hy0 : 0 < y := by linarith
  unfold Ainv
  rw [length_pre]
  split_ifs with hD
  · have hp : (1 / 2 : ℝ) ≤ (1 / 2) ^ D := by
      calc (1 / 2 : ℝ) = (1 / 2) ^ 1 := by norm_num
        _ ≤ (1 / 2) ^ D := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
    constructor
    · rw [le_div_iff₀ hy0]; linarith
    · rw [div_le_iff₀ hy0]; nlinarith
  · have hY := Yp_pre ω D
    have hfl := Nat.floor_le (show 0 ≤ y * 2 ^ (2 * D) by positivity)
    have hlt := Nat.lt_floor_add_one (y * 2 ^ (2 * D))
    rw [← hY] at hfl hlt
    set t : ℝ := 2 ^ D with ht
    have e4 : (2 : ℝ) ^ (2 * D) = t ^ 2 := by rw [ht, ← pow_mul, mul_comm]
    have e4' : (4 : ℝ) ^ D = t ^ 2 := by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num
    have eh : (1 / 2 : ℝ) ^ D = 1 / t := by rw [ht, one_div_pow]
    rw [e4] at hfl hlt
    rw [e4', eh]
    have ht4 : (4 : ℝ) ≤ t := by
      rw [ht]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (by omega)
    set Y : ℝ := (Yp (pre ω D) : ℝ)
    have hq : 0 < Y + 1 := by positivity
    constructor
    · rw [div_le_div_iff₀ hq hy0]; linarith
    · rw [div_add_div _ _ hq.ne' (by positivity), div_le_div_iff₀ hy0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ht4 (by positivity : (0:ℝ) ≤ t)]

theorem measurable_inv_cantorReal : Measurable fun ω => 1 / cantorReal ω := by
  simp only [one_div]
  exact CantorSelfSimilar.measurable_cantorReal.inv

/-! ## Headline, `b = 2` and absolute (Problem 10.18) -/

/-- **Bugeaud 10.18, and 10.17 (normal version) for `b = 2`, computably**: a computable coin
sequence `e` with `ξ = 1/cantorReal e` absolutely normal while `1/ξ` is not normal to base `2`
(hence not absolutely normal).  Wired from the refereed Baker–Banaji input, the proved engine and
the approximation leaves. -/
theorem exists_computable_absNormal_recip_not_normal (hBB : BakerBanajiQuarterCantor) :
    ∃ e : ℕ → Bool, Computable e ∧ IsAbsNormal (1 / cantorReal e) ∧
      ¬ IsNormal 2 (1 / (1 / cantorReal e)) := by
  obtain ⟨C, δ, hC, hδ, hdec⟩ := polyDecay_inv hBB
  obtain ⟨e, hce, hn⟩ := ComputableNormalB.exists_computable_absNormal PsiInv primrec_PsiInv Ainv
    PsiInv_eq Ainv_nonneg (fun ω => 1 / cantorReal ω) measurable_inv_cantorReal Ainv_bounds hC hδ
    (fun ξ hξ => hdec ξ hξ)
  refine ⟨e, hce, hn, ?_⟩
  rw [one_div_one_div]
  exact not_isNormal_cantorReal e

/-! ## Every base `b`, simple normality (Problem 10.17 in full) -/

/-- Simple normality to base `b`: each digit has asymptotic frequency `1/b`. -/
def IsSimplyNormal (b : ℕ) (x : ℝ) : Prop :=
  ∀ d < b, Tendsto
    (fun n => (countOccurrences [d] ((List.range n).map (digitOf b (Int.fract x))) : ℝ) / n)
    atTop (nhds (b : ℝ)⁻¹)

theorem isSimplyNormal_of_isNormal {b : ℕ} {x : ℝ} (h : IsNormal b x) : IsSimplyNormal b x := by
  intro d hd
  have := h [d] (by simp) (by simpa using hd)
  simpa using this

/-- Base-`b` digits of the sparse Cantor point: digit `0` is `⌈b/2⌉ = (b+1)/2` (so the point lies
in `[1/2, 1)`), digit `3k+2` is the coin `e k`, all others `0`. -/
def sparseDigits (b : ℕ) (e : ℕ → Bool) (i : ℕ) : ℕ :=
  if i = 0 then (b + 1) / 2 else if i % 3 = 2 then (if e (i / 3) then 1 else 0) else 0

/-- The sparse base-`b` Cantor point coded by `e`. -/
noncomputable def ySparse (b : ℕ) (e : ℕ → Bool) : ℝ := realOfDigits b (sparseDigits b e)

/-- Pushforward Fourier transform of the law of `F (ySparse b ω)` under fair coins. -/
noncomputable def sparsePushFourier (b : ℕ) (F : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ((ξ * F (ySparse b ω) : ℝ) : ℂ)) ∂coinMeasure

namespace Literature

/-- **Cited input: Baker–Banaji, *Polynomial Fourier decay for fractal measures and their
pushforwards*, Math. Ann. 392 (2025) (arXiv 2401.01241v2), Corollary 1.5, "In particular" clause** (`t:self-similar`),
as quoted in Manai 2609.24665 `thm:BB`: for a non-atomic self-similar probability measure `μ`
supported in `[0,1]` and `F` `C²` on a neighbourhood of `[0,1]` with `F'' ≠ 0` on `[0,1]`,
`|∫ e(ξF) dμ| ≤ C|ξ|^{-δ}`.

**Hypothesis check** (instance `μ_b` = law of `ySparse b ω`, `b ≥ 2`):
* `ySparse b ω = ⌈b/2⌉/b + z`, `z = Σ_k ω_k b^{-(3k+3)}`; `z` is the self-similar measure of the
  IFS `{t ↦ t/b³, t ↦ (t+1)/b³}` with weights `1/2` (homogeneous ratio `b⁻³`; the images of the
  hull `[0, 1/(b³−1)]` are `[0, b⁻³/(b³−1)]` and `[b⁻³, b⁻³ + b⁻³/(b³−1)]`, disjoint since
  `b³ ≥ 8`), so non-atomic; a translate is again self-similar.
* Support: `ySparse b ω ∈ [⌈b/2⌉/b, ⌈b/2⌉/b + 1/(b³ − 1)] ⊆ [1/2, 1)`.
* Window: `s = 2y − 1` gives the IFS `ψ_ω(s) = s/b³ + a(1 − b⁻³) + 2ω/b³`,
  `a = 2⌊(b+1)/2⌋/b − 1 ∈ [0, 1/b]`, with `ψ_ω[0,1] ⊆ [0, 7/8]` and distinct fixed points
  `a ≠ a + 2/(b³−1)`; `F` becomes `F((s+1)/2)`, `C²` near `[0,1]` with second derivative `F''/4 ≠ 0`.
* For `b = 2` this measure differs from the refereed quarter-Cantor law only in the gap pattern.

**Faithful-or-weaker:** specialisation of BB Cor 1.5 to the measures `μ_b`.  Refereed 2026-10-03, implied
(93%): `docs/BAD-NORMAL-REFEREE-2026-10-03.md`.  No `κ/η` monotonicity issue: the existential
`C_{F,μ}` clause is used directly. -/
def BakerBanajiSparse : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ F : ℝ → ℝ, ∀ U : Set ℝ, IsOpen U → Set.Icc (1 / 2 : ℝ) 1 ⊆ U →
    ContDiffOn ℝ 2 F U → (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, deriv (deriv F) t ≠ 0) →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ξ : ℝ, ξ ≠ 0 → ‖sparsePushFourier b F ξ‖ ≤ C * |ξ| ^ (-δ)

end Literature

/-- **Leaf: `ySparse b e` is never simply normal to base `b`** (digit `0` occupies positions
`3k` and `3k+1` for `k ≥ 1`, frequency `≥ 2/3 > 1/b`).

Confidence 90%.  Proof: `ySparse b e ∈ [1/2, 1)` so `Int.fract` is the identity; the digits are
proper (`ProperDigits`: infinitely many digits `< b − 1`, e.g. every `3k+1`), so
`digitOf b (ySparse b e) = sparseDigits b e` (as `digitOf_cantorReal`); among the first `n` digits
at least `2(n − 3)/3` are `0`, so the frequency of `0` has `liminf ≥ 2/3 > 1/2 ≥ 1/b`. -/
theorem not_isSimplyNormal_ySparse (b : ℕ) (hb : 2 ≤ b) (e : ℕ → Bool) :
    ¬ IsSimplyNormal b (ySparse b e) := by
  intro h
  have hlt : ∀ i, sparseDigits b e i < b := by
    intro i; unfold sparseDigits; split_ifs <;> omega
  have hp : ProperDigits b (sparseDigits b e) := by
    intro N
    refine ⟨3 * N + 1, by omega, ?_⟩
    have : sparseDigits b e (3 * N + 1) = 0 := by
      have h1 : (3 * N + 1) % 3 = 1 := by omega
      simp [sparseDigits, h1]
    omega
  have hmem := realOfDigits_mem_Ico b hb _ hlt hp
  rw [Set.mem_Ico] at hmem
  have ht := h 0 (by omega)
  unfold ySparse at ht
  rw [Int.fract_eq_self.mpr hmem, digitOf_realOfDigits b hb _ hlt hp] at ht
  -- lower bound on the count of `0`
  have hcnt : ∀ n, n - 1 - n / 3 ≤
      countOccurrences [0] ((List.range n).map (sparseDigits b e)) := by
    intro n
    have hf : ∀ n, ((Finset.range n).filter (fun i => i ≠ 0 ∧ i % 3 ≠ 2)).card =
        n - 1 - n / 3 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hk
        · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
        · rw [ih]; omega
    rw [countOccurrences_eq, ← hf n]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range, List.length_singleton, List.range'_one,
      List.map_cons, List.map_nil, List.cons.injEq, and_true] at hi ⊢
    refine ⟨by omega, by omega, ?_⟩
    simp [sparseDigits, hi.2.1, hi.2.2]
  have hb' : ((b : ℝ))⁻¹ < 3 / 5 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hev := (ht.eventually (gt_mem_nhds hb'))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set n := max N 60
  have h1 := hN n (le_max_left _ _)
  have hn60 : 60 ≤ n := le_max_right _ _
  have hc := hcnt n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_lt_iff₀ hnpos] at h1
  have : ((n - 1 - n / 3 : ℕ) : ℝ) ≤
      (countOccurrences [0] ((List.range n).map (sparseDigits b e)) : ℝ) := by exact_mod_cast hc
  have h3 : 3 * (n - 1 - n / 3) + 5 ≥ 2 * n := by omega
  have h3' : (3 : ℝ) * ((n - 1 - n / 3 : ℕ) : ℝ) + 5 ≥ 2 * n := by exact_mod_cast h3
  have : (60 : ℝ) ≤ n := by exact_mod_cast hn60
  linarith

/-- Sparse digit `k` read from a coin prefix `p`. -/
def sdL (b k : ℕ) (p : List Bool) : ℕ :=
  if k = 0 then (b + 1) / 2 else if k % 3 = 2 then (if p.getD (k / 3) false = true then 1 else 0)
    else 0

/-- `⌊ySparse b ω · b^{3D+2}⌋` read from a prefix of length `D`. -/
def sYp (b : ℕ) (p : List Bool) : ℕ :=
  ((List.range (3 * p.length + 2)).map fun k => sdL b k p * b ^ (3 * p.length + 1 - k)).sum

/-- Lower approximation `b^{3D+2}/(Y+1)` of `1/ySparse`. -/
noncomputable def Asp (b : ℕ) (p : List Bool) : ℝ := (b : ℝ) ^ (3 * p.length + 2) / ((sYp b p : ℝ) + 1)

/-- Its base-`b'` floors. -/
def PsiSp (b b' m : ℕ) (p : List Bool) : ℕ := b' ^ m * b ^ (3 * p.length + 2) / (sYp b p + 1)

theorem PsiSp_eq (b b' m : ℕ) (p : List Bool) : PsiSp b b' m p = ⌊Asp b p * (b' : ℝ) ^ m⌋₊ := by
  unfold PsiSp Asp
  rw [show (b : ℝ) ^ (3 * p.length + 2) / ((sYp b p : ℝ) + 1) * (b' : ℝ) ^ m =
    ((b' ^ m * b ^ (3 * p.length + 2) : ℕ) : ℝ) / ((sYp b p + 1 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

theorem primrec_sdL (b : ℕ) : Primrec₂ (sdL b) := by
  have hk : Primrec fun x : ℕ × List Bool => x.1 := Primrec.fst
  have hp : Primrec fun x : ℕ × List Bool => x.2 := Primrec.snd
  have hget : Primrec fun x : ℕ × List Bool => x.2.getD (x.1 / 3) false :=
    (Primrec.list_getD false).comp hp (Primrec.nat_div.comp hk (Primrec.const 3))
  have hb : Primrec fun x : ℕ × List Bool =>
      if x.2.getD (x.1 / 3) false = true then 1 else 0 :=
    Primrec.ite (Primrec.eq.comp hget (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  have hev : Primrec fun x : ℕ × List Bool =>
      if x.1 % 3 = 2 then (if x.2.getD (x.1 / 3) false = true then 1 else 0) else 0 :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 3)) (Primrec.const 2))
      hb (Primrec.const 0)
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.const ((b + 1) / 2))
    hev).of_eq fun x => rfl

theorem primrec_sYp (b : ℕ) : Primrec (sYp b) := by
  have hL : Primrec fun p : List Bool => 3 * p.length :=
    Primrec.nat_mul.comp (Primrec.const 3) Primrec.list_length
  have hf : Primrec fun p : List Bool => List.range (3 * p.length + 2) :=
    Primrec.list_range.comp (Primrec.nat_add.comp hL (Primrec.const 2))
  have hg : Primrec fun y : List Bool × ℕ => sdL b y.2 y.1 * b ^ (3 * y.1.length + 1 - y.2) :=
    Primrec.nat_mul.comp ((primrec_sdL b).comp Primrec.snd Primrec.fst)
      (ComputableNormal.primrec_pow.comp (Primrec.const b)
        (Primrec.nat_sub.comp (Primrec.nat_add.comp (hL.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact (primrec_sum_map hf hg.to₂).of_eq fun p => rfl

theorem primrec_PsiSp (b : ℕ) :
    Primrec fun x : ℕ × ℕ × List Bool => PsiSp b x.1 x.2.1 x.2.2 := by
  have hp := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List Bool))
  have hY := (primrec_sYp b).comp hp
  have hB := ComputableNormal.primrec_pow.comp (Primrec.fst (α := ℕ) (β := ℕ × List Bool))
    (Primrec.fst.comp Primrec.snd)
  have hD := ComputableNormal.primrec_pow.comp (Primrec.const b)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.list_length.comp hp))
      (Primrec.const 2))
  exact (Primrec.nat_div.comp (Primrec.nat_mul.comp hB hD) (Primrec.succ.comp hY)).of_eq
    fun x => rfl

theorem sparseDigits_lt (b : ℕ) (hb : 2 ≤ b) (e : ℕ → Bool) (i : ℕ) : sparseDigits b e i < b := by
  unfold sparseDigits; split_ifs <;> omega

theorem sparseDigits_proper (b : ℕ) (hb : 2 ≤ b) (e : ℕ → Bool) :
    ProperDigits b (sparseDigits b e) := by
  intro N
  refine ⟨3 * N + 1, by omega, ?_⟩
  have h1 : (3 * N + 1) % 3 = 1 := by omega
  have : sparseDigits b e (3 * N + 1) = 0 := by simp [sparseDigits, h1]
  omega

theorem sYp_pre (b : ℕ) (hb : 2 ≤ b) (ω : ℕ → Bool) (D : ℕ) :
    ⌊ySparse b ω * (b : ℝ) ^ (3 * D + 2)⌋ = (sYp b (pre ω D) : ℤ) := by
  have h := floor_realOfDigits_mul_pow b hb _ (sparseDigits_lt b hb ω)
    (sparseDigits_proper b hb ω) (3 * D + 1)
  unfold ySparse
  rw [show 3 * D + 2 = 3 * D + 1 + 1 by ring, h, sYp, length_pre]
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  congr 1
  · unfold sdL sparseDigits pre
    split_ifs with h0 h2 h3 h3 <;> try rfl
    all_goals
      rw [List.getD_eq_getElem _ _ (by simp; omega)] at *
      simp_all

/-- **Leaf: engine inputs for `1/ySparse b`** (measurability and exact lower approximations).

Confidence 88%.  Proof: measurability as `CantorSelfSimilar.measurable_cantorReal` (each digit is a
measurable function of one coin), then `.inv`.  For the approximation, a prefix of `D` coins fixes
the base-`b` digits through position `3D + 1`; with `Y = ⌊y·b^{3D+2}⌋` (a primitive recursive sum
of those digits), `Y/b^{3D+2} ≤ y < (Y+1)/b^{3D+2}`, and since `y ≥ 1/2`,
`A p = b^{3D+2}/(Y+1)` satisfies `A ≤ 1/y ≤ A + 4·b^{-(3D+2)} ≤ A + 2^{-D}` for all `D`
(`4 b^{-(3D+2)} ≤ 4·2^{-(3D+2)} = 2^{-3D} ≤ 2^{-D}`); floors `⌊A·b'^m⌋₊ = b'^m b^{3D+2}/(Y+1)`. -/
theorem sparse_engine_inputs (b : ℕ) (hb : 2 ≤ b) :
    Measurable (fun ω => 1 / ySparse b ω) ∧
    ∃ (Ψ : ℕ → ℕ → List Bool → ℕ) (A : List Bool → ℝ),
      Primrec (fun x : ℕ × ℕ × List Bool => Ψ x.1 x.2.1 x.2.2) ∧
      (∀ b' m p, Ψ b' m p = ⌊A p * (b' : ℝ) ^ m⌋₊) ∧ (∀ p, 0 ≤ A p) ∧
      ∀ ω D, A (pre ω D) ≤ 1 / ySparse b ω ∧ 1 / ySparse b ω ≤ A (pre ω D) + (1 / 2 : ℝ) ^ D := by
  refine ⟨?_, PsiSp b, Asp b, primrec_PsiSp b, PsiSp_eq b, fun p => by unfold Asp; positivity, ?_⟩
  · simp only [one_div]
    refine Measurable.inv (f := fun ω => ySparse b ω) ?_
    unfold ySparse realOfDigits
    refine Measurable.tsum fun i => Measurable.div_const ?_ _
    refine Measurable.comp (measurable_of_countable (fun n : ℕ => (n : ℝ))) ?_
    exact (measurable_of_countable (fun c : Bool =>
      if i = 0 then (b + 1) / 2 else if i % 3 = 2 then (if c then 1 else 0) else 0)).comp
      (measurable_pi_apply (i / 3))
  · intro ω D
    have hfl := sYp_pre b hb ω D
    have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    set y := ySparse b ω
    set N : ℝ := (b : ℝ) ^ (3 * D + 2) with hN
    have hNpos : 0 < N := by positivity
    have hlo := Int.floor_le (y * N)
    have hhi := Int.lt_floor_add_one (y * N)
    rw [hfl] at hlo hhi
    push_cast at hlo hhi
    set Y : ℝ := (sYp b (pre ω D) : ℝ)
    -- `Y ≥ s₀ b^{3D+1}` (the `k = 0` term), so `y ≥ Y/N ≥ s₀/b ≥ 1/2`
    have hY0 : ((b + 1) / 2 * b ^ (3 * D + 1) : ℕ) ≤ sYp b (pre ω D) := by
      unfold sYp
      rw [length_pre, List.range_succ_eq_map, List.map_cons, List.sum_cons]
      have : sdL b 0 (pre ω D) = (b + 1) / 2 := by simp [sdL]
      rw [this, Nat.sub_zero]; omega
    have hY0' : (b : ℝ) ^ (3 * D + 1) * b ≤ 2 * Y := by
      have h2 : b ≤ 2 * ((b + 1) / 2) := by omega
      have h4 : b * b ^ (3 * D + 1) ≤ 2 * sYp b (pre ω D) :=
        calc b * b ^ (3 * D + 1) ≤ 2 * ((b + 1) / 2) * b ^ (3 * D + 1) :=
              Nat.mul_le_mul_right _ h2
          _ = 2 * ((b + 1) / 2 * b ^ (3 * D + 1)) := by ring
          _ ≤ 2 * sYp b (pre ω D) := by omega
      have := (Nat.cast_le (α := ℝ)).2 h4
      push_cast at this; linarith
    have hNb : N = (b : ℝ) ^ (3 * D + 1) * b := by rw [hN, pow_succ]
    have hy2 : N ≤ 2 * y * N := by rw [hNb] at hlo ⊢; nlinarith
    have hyh : (1 / 2 : ℝ) ≤ y := by
      by_contra hc; push_neg at hc; nlinarith
    have hy0 : 0 < y := by linarith
    set t : ℝ := 2 ^ D with ht
    have htpos : 0 < t := by positivity
    have hNt : 4 * t ≤ N := by
      have : (2 : ℝ) ^ (3 * D + 2) ≤ N := pow_le_pow_left₀ (by norm_num) hb1 _
      have e : (2 : ℝ) ^ (3 * D + 2) = 4 * (t * t * t) := by rw [ht]; ring
      have : t ≤ t * t * t := by
        have : 1 ≤ t := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have eh : (1 / 2 : ℝ) ^ D = 1 / t := by rw [ht, one_div_pow]
    have hq : 0 < Y + 1 := by positivity
    unfold Asp
    rw [length_pre, ← hN, eh]
    constructor
    · rw [div_le_div_iff₀ hq hy0]; linarith
    · rw [div_add_div _ _ hq.ne' htpos.ne', div_le_div_iff₀ hy0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hlo htpos.le]

/-- **Bugeaud 10.17 for every base `b ≥ 2`, both versions, computably**: `ξ = 1/ySparse b e`
is absolutely normal (so normal and simply normal to base `b`) while `1/ξ` is not simply normal
(so not normal) to base `b`.  Conditional on the cited `Literature.BakerBanajiSparse`. -/
theorem exists_computable_absNormal_recip_not_simplyNormal (hBB : Literature.BakerBanajiSparse)
    (b : ℕ) (hb : 2 ≤ b) :
    ∃ e : ℕ → Bool, Computable e ∧ IsAbsNormal (1 / ySparse b e) ∧
      ¬ IsSimplyNormal b (1 / (1 / ySparse b e)) := by
  obtain ⟨U, hU, hsub, hC2, hF''⟩ := inv_bakerBanaji_hyp
  obtain ⟨C, δ, hC, hδ, hdec⟩ := hBB b hb _ U hU hsub hC2 hF''
  obtain ⟨hm, Ψ, A, hΨp, hΨ, hA0, hAG⟩ := sparse_engine_inputs b hb
  obtain ⟨e, hce, hn⟩ := ComputableNormalB.exists_computable_absNormal Ψ hΨp A hΨ hA0
    (fun ω => 1 / ySparse b ω) hm hAG hC hδ (fun ξ hξ => hdec ξ hξ)
  refine ⟨e, hce, hn, ?_⟩
  rw [one_div_one_div]
  exact not_isSimplyNormal_ySparse b hb e

end NormalNumbers.ReciprocalNormal
