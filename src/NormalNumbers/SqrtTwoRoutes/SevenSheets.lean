/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenSheetGraph

/-!
# Sheet averaging: the summed penalty of the `M` translates `(x + j) / M`

The seven-sheet idea.  For odd `M` the translates
`z_j = (x + j) / M`, `j < M`, all multiply back to `x` modulo one.  At every start `n` their
`k`-bit codes are EXACTLY the `M` lifts `floor((2^k s + r) / M)`, `s < M`, of the `k`-bit code
`r` of `x` at `n`, each once: doubling permutes the `M` sheets because `M` is odd.

* `digits_of_code`, `top_code`: a window floor spells its digits; the top Walsh sign of a
  window is `sgnk` of its code.
* `code_sheet`: the code of `z_j` at `n` is `(2^k s_j + r_n) / M`, `s_j` the sheet index `sh`.
* `sheet_sum`: summing over `j < M` is summing over the `M` lifts (`sh_inj`).
* **`pen_sum`** (every real `x`): `sum_j Pen_v(z_j, N) = sum_(n<N) (M + sg(v) Tsh(r_n))
  - 2^k sum_j occ_v(z_j, N)`, with `Tsh r = sum_(s<M) sgnk k ((2^k s + r) / M)`.
* **`occ_sheets_le`**: if `M <= 2^k` and `v` is an all-carry code sending `W`, the occurrences
  of `v` in the `M` translates are disjoint in `n`, and each is an occurrence of `W` in `x`
  itself: `sum_j occ_v(z_j, N) <= F_W(x, N)`.
* **`sheet_lower`**: any path bound `a N - b <= c sum (M + sg(v) Tsh(r_n))` turns into
  `a N - b - c sum_j Pen_v(z_j, N) <= c 2^k F_W(x, N)`.
* **`occ_sum_eq`, `sheet_collapse`**: at each `n` the translates hold `v` once or never,
  according to whether some lift of `r_n` is `v` (`hit`).  So the summed signed penalty is
  `sum_(n<N) (M + sg(v) Tsh(r_n) - 2^k hit(r_n))`, ONE explicit function of the codes of `x`.

At `M = 7`, `k = 8` the path bound is `SevenSheetGraph.path_bounds` (slopes `22/5`
and `4`, both sharp); the codes of `x` walk its graph (`rc_step`).  Every real `x`:
`seven_pos`, `seven_neg`, `seven_any`, and `seven_all32` (all 32 five-bit words, codes `b7` of
`MultPhase.cert7`): `4 N - 5 - sum_j Pen <= 256 F_W`.  `seven_freq`: a linear saving gives
positive frequency.  Irrational `x` (`SevenSheetGraph.irrational_surplus`, `surplus_four`):
`seven_recur`, an additive bound `sum_j Pen <= 4 N + C` at arbitrarily late `N` gives
recurrence; `seven_pos_freq`: at a positive code the same bound already forces frequency
`1/640 - O(1/N)`, so it is a frequency-strength premise.  `sqrt_two_sheets`: every five-bit
word of `sqrt 2` under the OPEN `SheetSmall`.

Weight.  This is exact bookkeeping on ONE real number: the seven translates share `x`, so the
average is not seven independent samples.  No lag input, no algebraicity.  By the collapse the
premise is a linear inequality on the empirical `8`-bit code counts of `x` itself: weight `256`
on the `7` codes having `v` as a lift, against the graph function `7 + sg(v) votes`.  It is a
weighted frequency lower bound for `W` in `x`.  Under uniform codes the per-step mean is `0`, a
margin of `4` per step; on a `W`-free orbit the premise fails by the surplus.  Compared with
`MultPhase.ProperSmall8` (all proper sums of `sqrt 2 / 7` at linear scale) and
`SqrtThirdWords.SmallPen` (one signed sum of one number at `o(sqrt N)`), it is a different
premise, and no implication between them is claimed.  It is OPEN for `x = sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SevenSheets

open NormalNumbers TriplePin TwoFrequency EightBridge TripleParity ParityWords MenuCount
open SqrtThirdLag SqrtThirdWords SevenPhase MultPhase CarrySound ExemptCancel

/-! ## A window spells its digits -/

/-- The floor of a window of `z` at `n` reads back the digits, via `wk`. -/
theorem digits_of_code {z : ℝ} {n k v : ℕ} (h : ⌊(2 : ℝ) ^ k * orb z n⌋ = (v : ℤ)) :
    ∀ i < k, dg z (n + i) = wk k v i := by
  intro i hi
  have hs := floor_pow_split z n (i + 1) (k - 1 - i)
  rw [show i + 1 + (k - 1 - i) = k by omega, h] at hs
  have hs2 := floor_pow_split z n i 1
  have hd := floor_pow_orb z (n + i) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.sub_self, pow_zero,
    one_mul, add_zero] at hd
  simp only [pow_one] at hs2
  rw [hd] at hs2
  have hA := floor_pow_nonneg z n i
  have hR := floor_pow_nonneg z (n + (i + 1)) (k - 1 - i)
  have hR2 := floor_pow_lt z (n + (i + 1)) (k - 1 - i)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hA
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hR
  rw [ha] at hs2
  rw [hs2, hr] at hs
  rw [hr] at hR2
  have hv : v = 2 ^ (k - 1 - i) * (2 * a + dg z (n + i)) + r := by exact_mod_cast hs
  have hr' : r < 2 ^ (k - 1 - i) := by exact_mod_cast hR2
  have hdl := dg_lt z (n + i)
  unfold wk
  rw [hv, Nat.add_comm (2 ^ (k - 1 - i) * _) r, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hr']
  omega

/-- The top Walsh sign of the `k`-window at `n` is `sgnk` of its code. -/
theorem top_code (z : ℝ) (k n : ℕ) :
    ∏ i ∈ Finset.range k, sg (dg z (n + i)) = sgnk k (⌊(2 : ℝ) ^ k * orb z n⌋.toNat) := by
  unfold sgnk
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [digits_of_code (Int.toNat_of_nonneg (floor_pow_nonneg z n k)).symm i
    (Finset.mem_range.mp hi)]

/-! ## The sheets -/

/-- The sheet of the translate `(x + j) / M` at time `n`. -/
noncomputable def sh (M : ℕ) (x : ℝ) (n j : ℕ) : ℕ :=
  ((⌊(2 : ℝ) ^ n * x⌋ + 2 ^ n * (j : ℤ)) % (M : ℤ)).toNat

/-- The `k`-bit code of `x` at `n`, as a natural number. -/
noncomputable def rc (x : ℝ) (k n : ℕ) : ℕ := (⌊(2 : ℝ) ^ k * orb x n⌋).toNat

theorem rc_cast (x : ℝ) (k n : ℕ) : ((rc x k n : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * orb x n⌋ :=
  Int.toNat_of_nonneg (floor_pow_nonneg x n k)

theorem rc_lt (x : ℝ) (k n : ℕ) : rc x k n < 2 ^ k := by
  have h := floor_pow_lt x n k
  rw [← rc_cast] at h
  exact_mod_cast h

theorem sh_lt {M : ℕ} (hM : 0 < M) (x : ℝ) (n j : ℕ) : sh M x n j < M := by
  unfold sh
  have h1 := Int.emod_nonneg (⌊(2 : ℝ) ^ n * x⌋ + 2 ^ n * (j : ℤ)) (by omega : (M : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (⌊(2 : ℝ) ^ n * x⌋ + 2 ^ n * (j : ℤ)) (by omega : (0 : ℤ) < M)
  omega

/-- **The sheet identity**: the `k`-bit code of `(x + j) / M` at `n` is the lift
`(2^k s + r) / M` of the code `r` of `x`, with `s` the sheet. -/
theorem code_sheet (x : ℝ) {M : ℕ} (hM : 0 < M) (k n j : ℕ) :
    ⌊(2 : ℝ) ^ k * orb ((x + j) / M) n⌋ =
      (((2 ^ k * sh M x n j + rc x k n) / M : ℕ) : ℤ) := by
  set a : ℤ := ⌊(2 : ℝ) ^ n * x⌋
  set A : ℤ := a + 2 ^ n * (j : ℤ)
  set f : ℝ := orb x n
  have hf : (2 : ℝ) ^ n * x = a + f := (Int.floor_add_fract _).symm
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMz : (M : ℤ) ≠ 0 := by omega
  have hsA : ((sh M x n j : ℕ) : ℤ) = A % M :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
  have hdiv : A = M * (A / M) + A % M := (Int.mul_ediv_add_emod A M).symm
  have hsl : ((sh M x n j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast sh_lt hM x n j
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have horb : orb ((x + j) / M) n = ((sh M x n j : ℕ) + f) / M := by
    unfold orb
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, by rw [div_lt_one hM0]; linarith, A / M, ?_⟩
    have hAr : (A : ℝ) = M * ((A / M : ℤ) : ℝ) + ((sh M x n j : ℕ) : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hdiv
      push_cast at this
      rw [this, ← hsA]; push_cast; ring
    have hAa : (A : ℝ) = a + 2 ^ n * (j : ℝ) := by simp only [A]; push_cast; ring
    rw [show (2 : ℝ) ^ n * ((x + j) / M) - ((sh M x n j : ℕ) + f) / M =
      ((2 : ℝ) ^ n * x + 2 ^ n * j - ((sh M x n j : ℕ) + f)) / M by ring, hf,
      div_eq_iff hM0.ne']
    linear_combination hAr - hAa
  rw [horb]
  have hr := rc_cast x k n
  set r := rc x k n
  rw [eq_comm, Int.floor_eq_iff] at hr
  set D := 2 ^ k * sh M x n j + r
  have hDq := Nat.div_add_mod D M
  have hRM := Nat.mod_lt D hM
  set q := D / M
  set R := D % M
  have hD : (D : ℝ) = (2 : ℝ) ^ k * (sh M x n j : ℕ) + r := by simp only [D]; push_cast; ring
  have hqR : (D : ℝ) = M * q + R := by
    have : ((M * q + R : ℕ) : ℝ) = (D : ℝ) := by rw [hDq]
    push_cast at this; linarith
  have hR1 : (R : ℝ) + 1 ≤ M := by exact_mod_cast hRM
  have hR0 : (0 : ℝ) ≤ R := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hr1 : (r : ℝ) ≤ 2 ^ k * f := hr.1
  have hr2 : 2 ^ k * f < (r : ℝ) + 1 := hr.2
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hM0]
    nlinarith
  · rw [mul_div_assoc', div_lt_iff₀ hM0]
    nlinarith

/-- Distinct sheets: `j ↦ sh M x n j` is injective on `range M` for odd `M`. -/
theorem sh_inj {M : ℕ} (hM : Odd M) (x : ℝ) (n : ℕ) :
    Set.InjOn (sh M x n) (Finset.range M : Set ℕ) := by
  intro j hj j' hj' h
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  have hM0 : 0 < M := hM.pos
  have hMz : (M : ℤ) ≠ 0 := by omega
  unfold sh at h
  have h' := congrArg (fun t : ℕ => (t : ℤ)) h
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)] at h'
  have hd : (M : ℤ) ∣ 2 ^ n * ((j : ℤ) - j') := by
    have := (Int.ModEq.dvd (show Int.ModEq M _ _ from h'.symm))
    rw [show ⌊(2 : ℝ) ^ n * x⌋ + 2 ^ n * (j : ℤ) - (⌊(2 : ℝ) ^ n * x⌋ + 2 ^ n * (j' : ℤ)) =
      2 ^ n * ((j : ℤ) - j') by ring] at this
    exact this
  have hc : IsCoprime (M : ℤ) (2 ^ n) := by
    have : Nat.Coprime M (2 ^ n) :=
      Nat.Coprime.pow_right n (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr hM))
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  have h2 := hc.dvd_of_dvd_mul_left hd
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Summing over the translates is summing over the lifts. -/
theorem sheet_sum {M : ℕ} (hM : Odd M) (x : ℝ) (n : ℕ) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range M, g (sh M x n j) = ∑ s ∈ Finset.range M, g s := by
  have hM0 : 0 < M := hM.pos
  rw [← Finset.sum_image (sh_inj hM x n)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_range.mpr (sh_lt hM0 x n j)
  · rw [Finset.card_image_of_injOn (sh_inj hM x n)]

/-! ## The summed penalty -/

/-- The summed top sign of the `M` lifts of the code `r`. -/
def Tsh (M k r : ℕ) : ℤ := ∑ s ∈ Finset.range M, sgnk k ((2 ^ k * s + r) / M)

/-- **The summed top moment** of the `M` translates is a function of the codes of `x`. -/
theorem top_sum (x : ℝ) {M : ℕ} (hM : Odd M) (k N : ℕ) :
    ∑ j ∈ Finset.range M, S (dg ((x + j) / M)) (Finset.range k) N =
      ∑ n ∈ Finset.range N, Tsh M k (rc x k n) := by
  have hM0 := hM.pos
  unfold S
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ j : ℕ, ∏ i ∈ Finset.range k, sg (dg ((x + j) / M) (n + i)) =
      sgnk k ((2 ^ k * sh M x n j + rc x k n) / M) := by
    intro j
    rw [top_code, code_sheet x hM0, Int.toNat_natCast]
  simp only [e]
  exact sheet_sum hM x n (fun s => sgnk k ((2 ^ k * s + rc x k n) / M))

/-- **The summed penalty** (every real `x`, every code `v`). -/
theorem pen_sum (x : ℝ) {M : ℕ} (hM : Odd M) {k : ℕ} (hk : 1 ≤ k) (v N : ℕ) :
    ∑ j ∈ Finset.range M, Pen (dg ((x + j) / M)) k (wk k v) N =
      ∑ n ∈ Finset.range N, ((M : ℤ) + sgnk k v * Tsh M k (rc x k n)) -
        2 ^ k * ∑ j ∈ Finset.range M, (occW (dg ((x + j) / M)) k (wk k v) N : ℤ) := by
  have e : ∀ j ∈ Finset.range M, Pen (dg ((x + j) / M)) k (wk k v) N =
      N + sgnk k v * S (dg ((x + j) / M)) (Finset.range k) N -
        2 ^ k * (occW (dg ((x + j) / M)) k (wk k v) N : ℤ) :=
    fun j _ => pen_eq _ (dg_lt _) hk _ (wk_lt k v) N
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, top_sum x hM, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ## The occurrences are disjoint, and each is an occurrence in `x` -/

/-- Starts `n < N` where the `m`-bit window of `x` is `W`. -/
noncomputable def FX (x : ℝ) (m W N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => code m ((2 : ℝ) ^ n * x) = W).card

theorem code_add_nat (y : ℝ) (m n j : ℕ) :
    code m ((2 : ℝ) ^ n * (y + j)) = code m ((2 : ℝ) ^ n * y) := by
  unfold MenuCount.code
  rw [show (2 : ℝ) ^ n * (y + j) = (2 : ℝ) ^ n * y + ((2 ^ n * j : ℕ) : ℤ) by push_cast; ring,
    Int.fract_add_intCast]

/-- Distinct sheets give distinct lifts when `M ≤ 2^k`. -/
theorem lift_inj {M k r s s' : ℕ} (hM : 0 < M) (hMk : M ≤ 2 ^ k)
    (h : (2 ^ k * s + r) / M = (2 ^ k * s' + r) / M) : s = s' := by
  have key : ∀ a b : ℕ, a < b → (2 ^ k * a + r) / M < (2 ^ k * b + r) / M := by
    intro a b hab
    have h1 : 2 ^ k * (a + 1) ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hab
    rw [mul_add, mul_one] at h1
    have h2 : (2 ^ k * a + r) / M + 1 ≤ (2 ^ k * b + r) / M := by
      rw [← Nat.add_div_right _ hM]
      exact Nat.div_le_div_right (by omega)
    omega
  rcases lt_trichotomy s s' with hl | hl | hl
  · exact absurd h (key _ _ hl).ne
  · exact hl
  · exact absurd h (key _ _ hl).ne'

/-- **Disjoint occurrences**: the codes of the `M` translates at one start are distinct, and an
occurrence of a sending code `v` in any translate is an occurrence of `W` in `x`. -/
theorem occ_sheets_le (x : ℝ) {M : ℕ} (hM : Odd M) {k m v W : ℕ} (hMk : M ≤ 2 ^ k)
    (hm : m ≤ k) (hv : v < 2 ^ k) (hs : SendsG M v k m W) (N : ℕ) :
    ∑ j ∈ Finset.range M, occW (dg ((x + j) / M)) k (wk k v) N ≤ FX x m W N := by
  have hM0 := hM.pos
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  unfold occW
  rw [← Finset.card_biUnion]
  · unfold FX
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨j, _, hn⟩ := Finset.mem_biUnion.mp hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨c, hc, hcode⟩ := code_mult_m ((x + j) / M) n (M := M) (by omega) hm
      (window_of_digits _ hn.2 (valk k v hv))
    rw [show (M : ℝ) * ((x + j) / M) = x + j by field_simp, code_add_nat] at hcode
    rw [hcode, hs c hc]
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have e1 := window_of_digits _ h1.2 (valk k v hv)
    have e2 := window_of_digits _ h2.2 (valk k v hv)
    rw [code_sheet x hM0] at e1 e2
    have e3 : (2 ^ k * sh M x n j + rc x k n) / M = (2 ^ k * sh M x n j' + rc x k n) / M := by
      exact_mod_cast e1.trans e2.symm
    exact hne (sh_inj hM x n hj hj' (lift_inj hM0 hMk e3))

/-- **The sheet lower bound**: any path bound on the summed top signs turns into a lower bound
for the occurrences of `W` in `x`. -/
theorem sheet_lower (x : ℝ) {M : ℕ} (hM : Odd M) {k m v W : ℕ} (hk : 1 ≤ k)
    (hMk : M ≤ 2 ^ k) (hm : m ≤ k) (hv : v < 2 ^ k) (hs : SendsG M v k m W) {a b c : ℤ}
    (hc : 0 ≤ c) (N : ℕ)
    (hpath : a * N - b ≤ c * ∑ n ∈ Finset.range N, ((M : ℤ) + sgnk k v * Tsh M k (rc x k n))) :
    a * N - b - c * ∑ j ∈ Finset.range M, Pen (dg ((x + j) / M)) k (wk k v) N ≤
      c * 2 ^ k * FX x m W N := by
  have o := occ_sheets_le x hM hMk hm hv hs N
  have o' : (∑ j ∈ Finset.range M, (occW (dg ((x + j) / M)) k (wk k v) N : ℤ)) ≤
      FX x m W N := by exact_mod_cast o
  have hck : (0 : ℤ) ≤ c * 2 ^ k := mul_nonneg hc (by positivity)
  have := mul_le_mul_of_nonneg_left o' hck
  rw [pen_sum x hM hk v N]
  nlinarith

/-- Unboundedly many occurrences give occurrences at arbitrarily late starts. -/
theorem recur_of_FX {x : ℝ} {m W : ℕ} (h : ∀ L, ∃ N, L < FX x m W N) :
    ∀ L, ∃ n ≥ L, code m ((2 : ℝ) ^ n * x) = W := by
  intro L
  obtain ⟨N, hN⟩ := h L
  set F := (Finset.range N).filter fun n => code m ((2 : ℝ) ^ n * x) = W
  have hF : FX x m W N = F.card := rfl
  have : ¬ F ⊆ Finset.range L := fun hsub => by
    have := Finset.card_le_card hsub; simp only [Finset.card_range] at this
    omega
  obtain ⟨n, hn, hnL⟩ := Finset.not_subset.mp this
  exact ⟨n, by simpa using hnL, (Finset.mem_filter.mp hn).2⟩

/-! ## The collapse: the summed penalty is a statistic of the codes of `x` alone -/

/-- `1` if some lift of the code `r` is `v`. -/
def hit (M k v r : ℕ) : ℤ := if ∃ s ∈ Finset.range M, (2 ^ k * s + r) / M = v then 1 else 0

theorem occW_eq_sum (z : ℝ) {k v : ℕ} (hv : v < 2 ^ k) (N : ℕ) :
    (occW (dg z) k (wk k v) N : ℤ) =
      ∑ n ∈ Finset.range N, if ⌊(2 : ℝ) ^ k * orb z n⌋ = (v : ℤ) then 1 else 0 := by
  unfold occW
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : ∀ i < k, dg z (n + i) = wk k v i
  · rw [if_pos h, if_pos (window_of_digits z h (valk k v hv))]
  · rw [if_neg h, if_neg fun h' => h (digits_of_code h')]

/-- **Exact occurrence count**: the occurrences of `v` in the `M` translates at `n` are one or
none, according to whether some lift of the code of `x` at `n` is `v`. -/
theorem occ_sum_eq (x : ℝ) {M : ℕ} (hM : Odd M) {k v : ℕ} (hMk : M ≤ 2 ^ k) (hv : v < 2 ^ k)
    (N : ℕ) :
    ∑ j ∈ Finset.range M, (occW (dg ((x + j) / M)) k (wk k v) N : ℤ) =
      ∑ n ∈ Finset.range N, hit M k v (rc x k n) := by
  have hM0 := hM.pos
  simp only [occW_eq_sum _ hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [code_sheet x hM0, Nat.cast_inj]
  rw [sheet_sum hM x n (fun s => if (2 ^ k * s + rc x k n) / M = v then 1 else 0),
    Finset.sum_boole]
  unfold hit
  set F := (Finset.range M).filter fun s => (2 ^ k * s + rc x k n) / M = v
  have h1 : F.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [F, Finset.mem_filter] at ha hb
    exact lift_inj hM0 hMk (ha.2.trans hb.2.symm)
  by_cases h : ∃ s ∈ Finset.range M, (2 ^ k * s + rc x k n) / M = v
  · rw [if_pos h]
    obtain ⟨s, hs, hsv⟩ := h
    have : 0 < F.card := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hsv⟩⟩
    omega
  · rw [if_neg h]
    have : F = ∅ := Finset.filter_eq_empty_iff.mpr fun s hs hsv => h ⟨s, hs, hsv⟩
    rw [this]; rfl

/-- **The collapse** (every real `x`): the summed signed penalty of the `M` translates is a
sum over `n < N` of ONE explicit function of the `k`-bit code of `x` at `n`. -/
theorem sheet_collapse (x : ℝ) {M : ℕ} (hM : Odd M) {k v : ℕ} (hk : 1 ≤ k) (hMk : M ≤ 2 ^ k)
    (hv : v < 2 ^ k) (N : ℕ) :
    ∑ j ∈ Finset.range M, Pen (dg ((x + j) / M)) k (wk k v) N =
      ∑ n ∈ Finset.range N,
        ((M : ℤ) + sgnk k v * Tsh M k (rc x k n) - 2 ^ k * hit M k v (rc x k n)) := by
  rw [pen_sum x hM hk v N, occ_sum_eq x hM hMk hv N, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-! ## Seven sheets at width eight -/

open SevenSheetGraph PowThreeBridge

theorem rc_cellQ (x : ℝ) (n : ℕ) : rc x 8 n = cellQ 256 x n := by
  unfold rc cellQ
  rw [Int.floor_toNat]
  norm_num

theorem Tsh_votes (r : ℕ) : Tsh 7 8 r = votes r := by
  unfold Tsh votes
  norm_num

theorem rc_step (x : ℝ) (n : ℕ) : Step (rc x 8 n) (rc x 8 (n + 1)) := by
  rw [rc_cellQ, rc_cellQ]
  exact cellQ_step (by norm_num) x n

/-- The summed top signs of the seven translates along the codes of `x`. -/
theorem votes_sum (x : ℝ) (σ : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((7 : ℕ) + σ * Tsh 7 8 (rc x 8 n) : ℤ) =
      ∑ n ∈ Finset.range N, (7 + σ * votes (rc x 8 n)) := by
  simp only [Tsh_votes]; push_cast; rfl

/-- **Sharp, positive sign** (every real `x`): `22 N - 26 - 5 Σ_j Pen ≤ 1280 F_W`. -/
theorem seven_pos (x : ℝ) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256) (hs : SendsG 7 v 8 m W)
    (hσ : sgnk 8 v = 1) (N : ℕ) :
    22 * (N : ℤ) - 26 - 5 * ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N ≤
      1280 * FX x m W N := by
  have hp := (path_bounds (rc x 8) (fun n => rc_lt x 8 n) (rc_step x) N).1
  have := sheet_lower x (M := 7) (by decide) (by norm_num) (by norm_num) hm hv hs
    (a := 22) (b := 26) (c := 5) (by norm_num) N
    (by rw [hσ, votes_sum]; simpa using hp)
  push_cast at this ⊢
  linarith

/-- **Sharp, negative sign** (every real `x`): `4 N - 4 - Σ_j Pen ≤ 256 F_W`. -/
theorem seven_neg (x : ℝ) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256) (hs : SendsG 7 v 8 m W)
    (hσ : sgnk 8 v = -1) (N : ℕ) :
    4 * (N : ℤ) - 4 - ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N ≤
      256 * FX x m W N := by
  have hp := (path_bounds (rc x 8) (fun n => rc_lt x 8 n) (rc_step x) N).2
  have := sheet_lower x (M := 7) (by decide) (by norm_num) (by norm_num) hm hv hs
    (a := 4) (b := 4) (c := 1) (by norm_num) N
    (by rw [hσ, votes_sum]; simpa [sub_eq_add_neg] using hp)
  push_cast at this ⊢
  linarith

/-- Either sign: `4 N - 5 - Σ_j Pen ≤ 256 F_W` (every real `x`). -/
theorem seven_any (x : ℝ) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256) (hs : SendsG 7 v 8 m W)
    (N : ℕ) :
    4 * (N : ℤ) - 5 - ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N ≤
      256 * FX x m W N := by
  rcases sgnk_pm 8 v with h | h
  · have := seven_pos x hm hv hs h N
    have h0 : (0 : ℤ) ≤ FX x m W N := by positivity
    omega
  · have := seven_neg x hm hv hs h N
    omega

/-- **All 32 five-bit words, every real `x`**, with the codes `b7` of `MultPhase.cert7`. -/
theorem seven_all32 (x : ℝ) {W : ℕ} (hW : W < 32) (N : ℕ) :
    4 * (N : ℤ) - 5 - ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 (b7 W)) N ≤
      256 * FX x 5 W N := by
  obtain ⟨hb, -, hs, -⟩ := cert7 W hW
  exact seven_any x (by norm_num) hb hs N

/-! ## Irrational `x`: an additive constant over the baseline suffices -/

/-- For irrational `x` the summed top signs beat `4 N` by an unbounded amount, either sign. -/
theorem surplus_four (x : ℝ) (hx : Irrational x) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 4 * (N : ℤ) + B ≤ ∑ n ∈ Finset.range N, (7 + σ * votes (rc x 8 n)) := by
  obtain ⟨N₀, h⟩ := irrational_surplus x hx (5 * B)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := h N hN
  simp only [← rc_cellQ] at h1 h2
  push_cast at h1 h2
  rcases hσ with rfl | rfl
  · simp only [one_mul]; omega
  · simp only [neg_one_mul, ← sub_eq_add_neg]; omega

/-- **Recurrence from an additive penalty bound** (irrational `x`, any sending code): if at
arbitrarily late `N` the summed signed penalty of the seven translates is at most
`4 N + C`, then `W` recurs in `x`. -/
theorem seven_recur (x : ℝ) (hx : Irrational x) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256)
    (hs : SendsG 7 v 8 m W) (C : ℕ)
    (h : ∀ L, ∃ N ≥ L, ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N ≤ 4 * N + C) :
    ∀ L, ∃ n ≥ L, code m ((2 : ℝ) ^ n * x) = W := by
  apply recur_of_FX
  intro L
  obtain ⟨N₀, hN₀⟩ := surplus_four x hx (sgnk_pm 8 v) (C + 256 * L + 1)
  obtain ⟨N, hN, hP⟩ := h N₀
  refine ⟨N, ?_⟩
  have := sheet_lower x (M := 7) (by decide) (by norm_num) (by norm_num) hm hv hs
    (a := 4) (b := -(C + 256 * L + 1 : ℕ)) (c := 1) (by norm_num) N
    (by rw [votes_sum]; have := hN₀ N hN; push_cast at this ⊢; linarith)
  push_cast at this
  have : (L : ℤ) < FX x m W N := by linarith
  exact_mod_cast this

/-- **Positive frequency from a linear saving** (every real `x`): if at arbitrarily late `N`
`q (Σ_j Pen + 5) ≤ (4 q - 1) N`, then `N ≤ 256 q F_W(x, N)` there. -/
theorem seven_freq (x : ℝ) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256) (hs : SendsG 7 v 8 m W)
    {q : ℕ} (N : ℕ)
    (h : (q : ℤ) * (∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N + 5) ≤
      (4 * q - 1) * N) :
    N ≤ 256 * q * FX x m W N := by
  have := seven_any x hm hv hs N
  have hq := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℤ) ≤ q)
  have : (N : ℤ) ≤ 256 * q * FX x m W N := by nlinarith
  exact_mod_cast this

/-- **Weight of the premise, positive sign** (every real `x`): `Σ_j Pen ≤ 4 N + C` at a
positive code already forces LINEAR frequency, `2 N - 26 - 5 C ≤ 1280 F_W`. -/
theorem seven_pos_freq (x : ℝ) {m v W : ℕ} (hm : m ≤ 8) (hv : v < 256) (hs : SendsG 7 v 8 m W)
    (hσ : sgnk 8 v = 1) {C N : ℕ}
    (h : ∑ j ∈ Finset.range 7, Pen (dg ((x + j) / 7)) 8 (wk 8 v) N ≤ 4 * N + C) :
    2 * (N : ℤ) - 26 - 5 * C ≤ 1280 * FX x m W N := by
  have := seven_pos x hm hv hs hσ N
  linarith

/-! ## `√2` -/

/-- **OPEN premise** for `√2` and the code `v`: at arbitrarily late `N` the summed signed
penalty of the seven translates `(√2 + j) / 7` is at most `4 N + C`. -/
def SheetSmall (v C : ℕ) : Prop :=
  ∀ L, ∃ N ≥ L, ∑ j ∈ Finset.range 7, Pen (dg ((Real.sqrt 2 + j) / 7)) 8 (wk 8 v) N ≤ 4 * N + C

/-- Under `SheetSmall` for the code `b7 W`, the five-bit word `W` recurs in `√2`. -/
theorem sqrt_two_sheets {W : ℕ} (hW : W < 32) {C : ℕ} (h : SheetSmall (b7 W) C) :
    ∀ L, ∃ n ≥ L, code 5 ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  obtain ⟨hb, -, hs, -⟩ := cert7 W hW
  exact seven_recur _ irrational_sqrt_two (by norm_num) hb hs C h

end NormalNumbers.SqrtTwoRoutes.SevenSheets
