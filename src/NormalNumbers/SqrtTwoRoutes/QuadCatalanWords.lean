/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadCatalan
import NormalNumbers.SqrtTwoRoutes.MenuCoverWord

/-!
# Every binary word occurs in `(2^L - √(4^L - 4)) / 2` for every large `L`

Read `../../../MAZE.md` (row "Universal quadratic first-hit (tail height)").

The family-language target.  `x_L = (q - √(q² - 4)) / 2`, `q = 2^L`, is
`Σ Cₕ q^(-2h-1)` (Catalan numbers).  **POSITIVE** (`eventually_occurs`): for every finite binary
word `w` there is `L₀` such that `w` occurs in `x_L` for **every** `L ≥ L₀`; uniformly, every
word of a given length (`eventually_all_words`).  The parameter `L`
varies; for no single fixed `L` does this assert disjunctivity, recurrence, or anything beyond one
occurrence of each word chosen in advance.

**Mechanism.**
* `trunc_nonneg`, `trunc_shift_neg` (Catalan convolution `catalan_succ'`): with
  `y = Σ_{h ≤ j} Cₕ zʰ`, `z y² - y + 1 ≥ 0`, and `z (y + zʲ)² - (y + zʲ) + 1 < 0` once
  `z (M + 1)² < 1`, `M = Σ_{h ≤ j} Cₕ`.  Quadratic signs then give the isolated block
  `⌊2^((2j+1)L) x_L⌋ = Σ_{h ≤ j} Cₕ 4^(L(j-h))` (`floor_block`), whose low `2L` bits are `Cⱼ`.
* `catalan_leading`: every positive integer `v` is a leading-bit prefix `⌊Cⱼ / 2^e⌋ = v` of some
  Catalan number with `j` arbitrarily large.  `uⱼ = Cⱼ / 4ʲ ≤ 1/(j+1)` decreases to `0` with
  `u_{j+1} / uⱼ = (2j+1)/(2j+4) → 1`, so it cannot jump over a dyadic window `[v, v+1) 2^(-s)`.
  No equidistribution, no transcendence.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadCatalanWords

open NormalNumbers QuadHeight QuadCatalan MenuCount MenuCoverWord Finset

/-! ## Truncated Catalan series -/

/-- `y = Σ_{h ≤ j} Cₕ zʰ`. -/
noncomputable def cs (j : ℕ) (z : ℝ) : ℝ := ∑ h ∈ range (j + 1), (catalan h : ℝ) * z ^ h

noncomputable def term (z : ℝ) (p : ℕ × ℕ) : ℝ :=
  (catalan p.1 : ℝ) * catalan p.2 * z ^ (p.1 + p.2 + 1)

/-- `M = Σ_{h ≤ j} Cₕ`. -/
def M (j : ℕ) : ℕ := ∑ h ∈ range (j + 1), catalan h

theorem sq_expand (j : ℕ) (z : ℝ) :
    z * cs j z ^ 2 = ∑ p ∈ range (j + 1) ×ˢ range (j + 1), term z p := by
  rw [sq, cs, sum_mul_sum, ← sum_product', mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [term]; ring

theorem pred_expand (j : ℕ) (z : ℝ) :
    cs j z - 1 = ∑ p ∈ (range (j + 1) ×ˢ range (j + 1)).filter (fun p => p.1 + p.2 < j),
      term z p := by
  rw [cs, sum_range_succ', catalan_zero]
  simp only [Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range j)
    (fun p hp => by simp only [mem_filter] at hp; exact mem_range.2 hp.2)]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rw [catalan_succ', Nat.cast_sum, sum_mul]
  have hset : ((range (j + 1) ×ˢ range (j + 1)).filter (fun p => p.1 + p.2 < j)).filter
      (fun p => p.1 + p.2 = m) = antidiagonal m := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
    omega
  rw [hset]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  simp only [term, Nat.cast_mul, hp]

theorem G_eq (j : ℕ) (z : ℝ) :
    z * cs j z ^ 2 - cs j z + 1 =
      ∑ p ∈ (range (j + 1) ×ˢ range (j + 1)).filter (fun p => ¬ p.1 + p.2 < j), term z p := by
  have h := sum_filter_add_sum_filter_not (range (j + 1) ×ˢ range (j + 1))
    (fun p : ℕ × ℕ => p.1 + p.2 < j) (term z)
  rw [sq_expand, ← h, ← pred_expand]; ring

/-- **The truncation lies below the root.** -/
theorem trunc_nonneg (j : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z * cs j z ^ 2 - cs j z + 1 := by
  rw [G_eq]; exact sum_nonneg fun p _ => by unfold term; positivity

theorem cs_le (j : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : cs j z ≤ M j := by
  rw [cs, M, Nat.cast_sum]
  refine sum_le_sum fun h _ => ?_
  have := pow_le_one₀ hz0 hz1 (n := h)
  have : (0 : ℝ) ≤ catalan h := by positivity
  nlinarith

theorem cs_nonneg (j : ℕ) (z : ℝ) (hz0 : 0 ≤ z) : 0 ≤ cs j z :=
  sum_nonneg fun h _ => by positivity

theorem G_le (j : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z * cs j z ^ 2 - cs j z + 1 ≤ z ^ (j + 1) * (M j : ℝ) ^ 2 := by
  rw [G_eq]
  calc ∑ p ∈ (range (j + 1) ×ˢ range (j + 1)).filter (fun p => ¬ p.1 + p.2 < j), term z p
      ≤ ∑ p ∈ (range (j + 1) ×ˢ range (j + 1)).filter (fun p => ¬ p.1 + p.2 < j),
          (catalan p.1 : ℝ) * catalan p.2 * z ^ (j + 1) := by
        refine sum_le_sum fun p hp => ?_
        simp only [mem_filter] at hp
        unfold term
        have : z ^ (p.1 + p.2 + 1) ≤ z ^ (j + 1) := pow_le_pow_of_le_one hz0 hz1 (by omega)
        have : (0 : ℝ) ≤ catalan p.1 * catalan p.2 := by positivity
        nlinarith
    _ ≤ ∑ p ∈ range (j + 1) ×ˢ range (j + 1), (catalan p.1 : ℝ) * catalan p.2 * z ^ (j + 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity
    _ = z ^ (j + 1) * (M j : ℝ) ^ 2 := by
        rw [M, Nat.cast_sum, sq, sum_mul_sum, ← sum_product', mul_sum]
        refine sum_congr rfl fun p _ => ?_
        ring

/-- **The truncation plus `zʲ` lies above the root.** -/
theorem trunc_shift_neg (j : ℕ) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hM : z * ((M j : ℝ) + 1) ^ 2 < 1) :
    z * (cs j z + z ^ j) ^ 2 - (cs j z + z ^ j) + 1 < 0 := by
  have hG := G_le j z hz0.le hz1
  have hc := cs_le j z hz0.le hz1
  have hc0 := cs_nonneg j z hz0.le
  have hzj : 0 < z ^ j := pow_pos hz0 j
  have h2 : z ^ (2 * j + 1) ≤ z ^ (j + 1) := pow_le_pow_of_le_one hz0.le hz1 (by omega)
  have e1 : z * (cs j z + z ^ j) ^ 2 - (cs j z + z ^ j) + 1
      = (z * cs j z ^ 2 - cs j z + 1) + z ^ j * (2 * z * cs j z - 1) + z ^ (2 * j + 1) := by
    ring
  have e2 : z ^ (j + 1) = z ^ j * z := pow_succ z j
  rw [e1]
  have : z ^ j * (2 * z * cs j z) ≤ z ^ j * (2 * z * M j) := by
    apply mul_le_mul_of_nonneg_left _ hzj.le; nlinarith
  nlinarith

/-! ## The isolated block -/

/-- The floor of `2^((2j+1)L) x_L`: the first `j+1` Catalan blocks at stride `2L`. -/
def P (j L : ℕ) : ℕ := ∑ h ∈ range (j + 1), catalan h * 4 ^ (L * (j - h))

theorem P_real (j L : ℕ) : (P j L : ℝ) = (4 : ℝ) ^ (L * j) * cs j (1 / 4 ^ L) := by
  rw [P, cs, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  have e : (4 : ℝ) ^ (L * j) = 4 ^ (L * (j - h)) * (4 ^ L) ^ h := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  push_cast
  rw [e, div_pow, one_pow]
  field_simp

/-- Sign test at the smaller root `x = (q - r)/2` of `t² - q t + 1`. -/
theorem le_root (q r t : ℝ) (hr2 : r ^ 2 = q ^ 2 - 4) (hrpos : 0 < r)
    (ht : t ≤ q / 2) (hg : 0 ≤ t ^ 2 - q * t + 1) : t ≤ (q - r) / 2 := by
  have hf : t ^ 2 - q * t + 1 = (t - (q - r) / 2) * (t - (q + r) / 2) := by nlinarith
  by_contra h
  push Not at h
  have : t - (q + r) / 2 < 0 := by linarith
  nlinarith

theorem root_lt (q r t : ℝ) (hr0 : 0 ≤ r) (hr2 : r ^ 2 = q ^ 2 - 4)
    (hg : t ^ 2 - q * t + 1 < 0) : (q - r) / 2 < t := by
  have hf : t ^ 2 - q * t + 1 = (t - (q - r) / 2) * (t - (q + r) / 2) := by nlinarith
  by_contra h
  push Not at h
  have : t - (q + r) / 2 ≤ 0 := by linarith
  nlinarith

/-- **Isolated-block floor.**  Once `(M_j + 1)² < 4^L`,
`⌊2^((2j+1)L) x_L⌋ = Σ_{h ≤ j} Cₕ 4^(L(j-h))`. -/
theorem floor_block (j L : ℕ) (hL : ((M j : ℝ) + 1) ^ 2 < 4 ^ L) :
    ⌊(2 : ℝ) ^ ((2 * j + 1) * L) * x L⌋ = P j L := by
  set q : ℝ := 2 ^ L with hq
  have h4 : (4 : ℝ) ^ L = q ^ 2 := by rw [hq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hM0 : (0 : ℝ) ≤ M j := by positivity
  have hq0 : 0 < q := by positivity
  have hM1 : (1 : ℝ) ≤ M j := by
    have : 1 ≤ M j := by
      rw [M]; exact le_trans (by simp [catalan_zero]) (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_range.2 (show 0 < j + 1 by omega)))
    exact_mod_cast this
  have hq2 : 4 < q ^ 2 := by rw [← h4]; nlinarith
  set z : ℝ := 1 / 4 ^ L with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hzq : z * q ^ 2 = 1 := by rw [hz, h4]; field_simp
  have hM : z * ((M j : ℝ) + 1) ^ 2 < 1 := by
    rw [hz, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; exact hL
  set r := Real.sqrt (q ^ 2 - 4) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = q ^ 2 - 4 := Real.sq_sqrt (by linarith)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hxr : x L = (q - r) / 2 := by rw [x, ← hq, ← hr]
  set y := cs j z with hy
  have hy0 : 0 ≤ y := cs_nonneg j z hz0.le
  have hyM : y ≤ M j := cs_le j z hz0.le hz1
  have hQ : (2 : ℝ) ^ ((2 * j + 1) * L) = q * (q ^ 2) ^ j := by
    rw [hq, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hPy : (P j L : ℝ) = (q ^ 2) ^ j * y := by rw [P_real, ← hy, pow_mul, h4]
  have hzj : (q ^ 2) ^ j * z ^ j = 1 := by rw [← mul_pow, mul_comm, hzq, one_pow]
  rw [Int.floor_eq_iff, hQ, hxr]
  push_cast
  rw [hPy]
  -- the truncation `t = y / q` and `t' = (y + zʲ) / q`
  have hMq : (M j : ℝ) ≤ q ^ 2 / 2 := by nlinarith
  have hz' : z = 1 / q ^ 2 := by rw [eq_div_iff (by positivity)]; exact hzq
  constructor
  · have hg := trunc_nonneg j z hz0.le
    rw [← hy] at hg
    have ht : y / q ≤ q / 2 := by
      rw [div_le_div_iff₀ hq0 (by norm_num)]; nlinarith
    have hg' : 0 ≤ (y / q) ^ 2 - q * (y / q) + 1 := by
      have : (y / q) ^ 2 - q * (y / q) + 1 = z * y ^ 2 - y + 1 := by
        rw [hz']; field_simp
      rw [this]; exact hg
    have := le_root q r (y / q) hr2 hrpos ht hg'
    have hqq : 0 < q * (q ^ 2) ^ j := by positivity
    calc (q ^ 2) ^ j * y = q * (q ^ 2) ^ j * (y / q) := by field_simp
      _ ≤ q * (q ^ 2) ^ j * ((q - r) / 2) := mul_le_mul_of_nonneg_left this hqq.le
  · have hg := trunc_shift_neg j z hz0 hz1 hM
    rw [← hy] at hg
    have hg' : ((y + z ^ j) / q) ^ 2 - q * ((y + z ^ j) / q) + 1 < 0 := by
      have : ((y + z ^ j) / q) ^ 2 - q * ((y + z ^ j) / q) + 1
          = z * (y + z ^ j) ^ 2 - (y + z ^ j) + 1 := by
        rw [hz']; field_simp
      rw [this]; exact hg
    have := root_lt q r _ hr0 hr2 hg'
    have hqq : 0 < q * (q ^ 2) ^ j := by positivity
    calc q * (q ^ 2) ^ j * ((q - r) / 2) < q * (q ^ 2) ^ j * ((y + z ^ j) / q) :=
          mul_lt_mul_of_pos_left this hqq
      _ = (q ^ 2) ^ j * y + 1 := by rw [← hzj]; field_simp; try ring

/-! ## Reading a word out of the block -/

theorem P_mod (j L : ℕ) : ∃ K, P j L = 4 ^ L * K + catalan j := by
  rw [P, sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one]
  have : 4 ^ L ∣ ∑ h ∈ range j, catalan h * 4 ^ (L * (j - h)) := by
    refine dvd_sum fun h hh => ?_
    rw [mem_range] at hh
    refine Dvd.dvd.mul_left (pow_dvd_pow 4 ?_) _
    nlinarith [Nat.sub_pos_of_lt hh]
  obtain ⟨K, hK⟩ := this
  exact ⟨K, by rw [hK]⟩

/-- The code of length `ℓ` at `n` is `⌊2^(n+ℓ) x⌋ mod 2^ℓ`. -/
theorem code_eq_floor_mod (ℓ n : ℕ) (y : ℝ) :
    code ℓ ((2 : ℝ) ^ n * y) = ⌊(2 : ℝ) ^ (n + ℓ) * y⌋ % 2 ^ ℓ := by
  have h0 := code_nonneg ℓ ((2 : ℝ) ^ n * y)
  have h1 := code_lt ℓ ((2 : ℝ) ^ n * y)
  have e : code ℓ ((2 : ℝ) ^ n * y) = ⌊(2 : ℝ) ^ (n + ℓ) * y⌋ - 2 ^ ℓ * ⌊(2 : ℝ) ^ n * y⌋ := by
    unfold MenuCount.code
    rw [Int.fract, show (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ n * y - ⌊(2 : ℝ) ^ n * y⌋)
      = (2 : ℝ) ^ (n + ℓ) * y - ((2 ^ ℓ * ⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  rw [e] at h0 h1 ⊢
  have hm : (⌊(2 : ℝ) ^ (n + ℓ) * y⌋ - 2 ^ ℓ * ⌊(2 : ℝ) ^ n * y⌋) % 2 ^ ℓ
      = ⌊(2 : ℝ) ^ (n + ℓ) * y⌋ % 2 ^ ℓ := by
    rw [show ⌊(2 : ℝ) ^ (n + ℓ) * y⌋ - 2 ^ ℓ * ⌊(2 : ℝ) ^ n * y⌋
      = ⌊(2 : ℝ) ^ (n + ℓ) * y⌋ + (-⌊(2 : ℝ) ^ n * y⌋) * 2 ^ ℓ by ring, Int.add_mul_emod_self_right]
  rw [← hm, Int.emod_eq_of_lt h0 h1]

/-- **A word in the leading bits of `Cⱼ` is a word of `x_L`**, once the block is isolated. -/
theorem occurs_of_block (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j L e : ℕ)
    (hL : ((M j : ℝ) + 1) ^ 2 < 4 ^ L) (hC : catalan j < 4 ^ L)
    (hv : catalan j / 2 ^ e = 2 ^ w.length + blockNatVal 2 w) :
    OccursAt 2 (x L) w ((2 * j + 1) * L - (e + w.length)) := by
  set ℓ := w.length
  have hval : blockNatVal 2 w < 2 ^ ℓ := blockNatVal_lt 2 w hw
  -- `2^(e+ℓ) ≤ Cⱼ < 4^L = 2^(2L)`, so `e + ℓ < 2L`
  have hge : 2 ^ (e + ℓ) ≤ catalan j := by
    have := Nat.div_mul_le_self (catalan j) (2 ^ e)
    rw [hv] at this
    calc 2 ^ (e + ℓ) = 2 ^ ℓ * 2 ^ e := by rw [pow_add, mul_comm]
      _ ≤ (2 ^ ℓ + blockNatVal 2 w) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ ≤ catalan j := this
  have h4L : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  have hel : e + ℓ < 2 * L := by
    have : 2 ^ (e + ℓ) < 2 ^ (2 * L) := lt_of_le_of_lt hge (by rw [← h4L]; exact hC)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  set n := (2 * j + 1) * L - (e + ℓ)
  have hjL : e + ℓ ≤ (2 * j + 1) * L := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [catalan_zero] at hge
      have : e + ℓ = 0 := by
        by_contra hc
        have := Nat.one_lt_two_pow (n := e + ℓ) hc
        omega
      omega
    · have := Nat.mul_le_mul_right L (show 2 ≤ 2 * j + 1 by omega)
      omega
  have hn : n + ℓ + e = (2 * j + 1) * L := by omega
  rw [occursAt_iff_code (x L) w hw n, code_eq_floor_mod]
  -- `⌊2^(n+ℓ) x⌋ = P / 2^e`
  have hfl : ⌊(2 : ℝ) ^ (n + ℓ) * x L⌋ = ((P j L / 2 ^ e : ℕ) : ℤ) := by
    have e1 : (2 : ℝ) ^ (n + ℓ) * x L
        = (2 ^ ((2 * j + 1) * L) * x L) / ((2 ^ e : ℕ) : ℝ) := by
      rw [← hn]; push_cast; field_simp; ring
    rw [e1, Int.floor_div_natCast, floor_block j L hL, Int.natCast_div]
  rw [hfl]
  obtain ⟨K, hK⟩ := P_mod j L
  have hsplit : P j L / 2 ^ e = 2 ^ (2 * L - e) * K + catalan j / 2 ^ e := by
    rw [hK, h4L, show 2 ^ (2 * L) * K = 2 ^ e * (2 ^ (2 * L - e) * K) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)],
      Nat.mul_add_div (by positivity)]
  have hmod : P j L / 2 ^ e % 2 ^ ℓ = blockNatVal 2 w := by
    rw [hsplit, hv, Nat.add_mod, show 2 ^ (2 * L - e) * K % 2 ^ ℓ = 0 by
      apply Nat.mod_eq_zero_of_dvd
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _]
    simp [Nat.mod_eq_of_lt hval]
  have : ((P j L / 2 ^ e : ℕ) : ℤ) % 2 ^ ℓ = ((P j L / 2 ^ e % 2 ^ ℓ : ℕ) : ℤ) := by
    push_cast; rfl
  rw [this, hmod]

/-! ## Leading bits of the Catalan numbers -/

theorem catalan_ratio (j : ℕ) : (j + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
  have h1 := succ_mul_catalan_eq_centralBinom (j + 1)
  have h2 := Nat.succ_mul_centralBinom_succ j
  have h3 := succ_mul_catalan_eq_centralBinom j
  apply Nat.eq_of_mul_eq_mul_left (show 0 < j + 1 by omega)
  calc (j + 1) * ((j + 2) * catalan (j + 1)) = (j + 1) * (j + 1).centralBinom := by rw [← h1]
    _ = 2 * (2 * j + 1) * j.centralBinom := h2
    _ = (j + 1) * (2 * (2 * j + 1) * catalan j) := by rw [← h3]; ring

theorem catalan_ge (j : ℕ) (hj : 1 ≤ j) : j ≤ catalan j := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_or_ge i 1 with h | h
    · interval_cases i; simp [catalan_one]
    · have := ih h
      have hr := catalan_ratio i
      nlinarith

noncomputable def u (j : ℕ) : ℝ := (catalan j : ℝ) / 4 ^ j

theorem u_pos (j : ℕ) : 0 < u j := by
  unfold u
  have : 0 < catalan j := by
    have h := succ_mul_catalan_eq_centralBinom j
    have h2 := Nat.centralBinom_pos j
    rcases Nat.eq_zero_or_pos (catalan j) with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  positivity

theorem u_le (j : ℕ) : u j ≤ 1 / (j + 1) := by
  unfold u
  have h := succ_mul_catalan_eq_centralBinom j
  have h4 := Nat.centralBinom_le_four_pow j
  have : ((j + 1 : ℕ) : ℝ) * catalan j ≤ 4 ^ j := by
    rw [← Nat.cast_mul, h]; exact_mod_cast h4
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at this; linarith

theorem u_succ (j : ℕ) : u (j + 1) = u j * ((2 * j + 1) / (2 * j + 4)) := by
  unfold u
  have h : ((j + 2 : ℕ) : ℝ) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    exact_mod_cast catalan_ratio j
  push_cast at h
  have hc : (catalan (j + 1) : ℝ) = 2 * (2 * j + 1) * catalan j / (j + 2) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hc, pow_succ]
  field_simp
  ring

/-- **First downcrossing.**  If `u j0 > (v+1)/2^s` with `j0 ≥ 2v+1`, and some `jw ≥ j0` has
`u jw < (v+1)/2^s`, then some `j ∈ [j0, jw]` has `v` as a leading-bit prefix of `Cⱼ`. -/
theorem leading_core (v : ℕ) (hv : 1 ≤ v) (j0 : ℕ) (hj0 : 2 * v + 1 ≤ j0) (s : ℕ)
    (hj0T : ((v : ℝ) + 1) / 2 ^ s < u j0) (jw : ℕ) (hjw : j0 ≤ jw)
    (hujw : u jw < ((v : ℝ) + 1) / 2 ^ s) :
    ∃ j, j0 ≤ j ∧ j ≤ jw ∧ ∃ e, catalan j / 2 ^ e = v := by
  classical
  set T := ((v : ℝ) + 1) / 2 ^ s with hT
  have hex : ∃ j, j0 ≤ j ∧ u j < T := ⟨jw, hjw, hujw⟩
  obtain ⟨j1, ⟨hj1, hu1⟩, hmin, hjw1⟩ : ∃ j1, (j0 ≤ j1 ∧ u j1 < T) ∧
      (∀ i < j1, ¬ (j0 ≤ i ∧ u i < T)) ∧ j1 ≤ jw :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi,
      Nat.find_min' hex ⟨hjw, hujw⟩⟩
  have hne : j1 ≠ j0 := fun h => by rw [h] at hu1; linarith
  obtain ⟨i, hi⟩ : ∃ i, j1 = i + 1 := ⟨j1 - 1, by omega⟩
  have hi0 : j0 ≤ i := by omega
  have hui : T ≤ u i := by
    by_contra hc
    push Not at hc
    exact hmin i (by omega) ⟨hi0, hc⟩
  -- `v / 2^s ≤ u j1 < (v + 1) / 2^s`
  have hlow : (v : ℝ) / 2 ^ s ≤ u j1 := by
    rw [hi, u_succ]
    have hr : (v : ℝ) / ((v : ℝ) + 1) ≤ (2 * i + 1) / (2 * i + 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 * v + 1 : ℝ) ≤ i := by
        have : 2 * v + 1 ≤ i := by omega
        exact_mod_cast this
      nlinarith
    calc (v : ℝ) / 2 ^ s = T * ((v : ℝ) / ((v : ℝ) + 1)) := by
          rw [hT]; field_simp
      _ ≤ u i * ((2 * i + 1) / (2 * i + 4)) := by
          apply mul_le_mul hui hr (by positivity) (u_pos i).le
  set C := catalan j1
  have hCv : v < C := by
    have := catalan_ge j1 (by omega)
    omega
  have hA : (v : ℝ) * 4 ^ j1 ≤ C * 2 ^ s := by
    unfold u at hlow
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hlow; linarith
  have hB : (C : ℝ) * 2 ^ s < (v + 1) * 4 ^ j1 := by
    unfold u at hu1
    rw [hT, div_lt_div_iff₀ (by positivity) (by positivity)] at hu1; linarith
  have h4 : (4 : ℕ) ^ j1 = 2 ^ (2 * j1) := by rw [pow_mul]; norm_num
  have hA' : v * 2 ^ (2 * j1) ≤ C * 2 ^ s := by rw [← h4]; exact_mod_cast hA
  have hB' : C * 2 ^ s < (v + 1) * 2 ^ (2 * j1) := by rw [← h4]; exact_mod_cast hB
  have hs2 : s ≤ 2 * j1 := by
    by_contra hc
    push Not at hc
    have hsplit : 2 ^ s = 2 ^ (s - 2 * j1) * 2 ^ (2 * j1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, ← mul_assoc] at hA' hB'
    have hp : 0 < 2 ^ (2 * j1) := by positivity
    have h1 := Nat.le_of_mul_le_mul_right hA' hp
    have h2 := Nat.lt_of_mul_lt_mul_right hB'
    have h3 : C ≤ C * 2 ^ (s - 2 * j1) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨j1, hj1, hjw1, 2 * j1 - s, ?_⟩
  have hsplit : 2 ^ (2 * j1) = 2 ^ (2 * j1 - s) * 2 ^ s := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← mul_assoc] at hA' hB'
  have hp : 0 < 2 ^ s := by positivity
  have h1 := Nat.le_of_mul_le_mul_right hA' hp
  have h2 := Nat.lt_of_mul_lt_mul_right hB'
  rw [Nat.div_eq_iff (by positivity)]
  constructor
  · exact h1
  · have : C < (v + 1) * 2 ^ (2 * j1 - s) := h2
    have : C < v * 2 ^ (2 * j1 - s) + 2 ^ (2 * j1 - s) := by
      rw [add_mul, one_mul] at this; exact this
    omega

/-- **Every positive integer is a leading-bit prefix of a Catalan number**, arbitrarily far out. -/
theorem catalan_leading (v : ℕ) (hv : 1 ≤ v) (J : ℕ) :
    ∃ j, J ≤ j ∧ ∃ e, catalan j / 2 ^ e = v := by
  set j0 := J + 2 * v + 1
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (((v : ℝ) + 1) / u j0) (by norm_num : (1 : ℝ) < 2)
  have hT0 : 0 < ((v : ℝ) + 1) / 2 ^ s := by positivity
  have hj0T : ((v : ℝ) + 1) / 2 ^ s < u j0 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (u_pos j0)] at hs; linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hT0
  obtain ⟨j, hj, -, he⟩ := leading_core v hv j0 (by omega) s hj0T (max j0 m) (le_max_left _ _)
    (lt_of_le_of_lt (u_le _) (lt_of_le_of_lt (by gcongr; exact_mod_cast le_max_right _ _) hm))
  exact ⟨j, by omega, he⟩

/-- `(k+1) uₖ` is nonincreasing (a telescoping ratio). -/
theorem tele (j0 : ℕ) : ∀ d, ((j0 + d : ℕ) + 1 : ℝ) * u (j0 + d) ≤ ((j0 : ℝ) + 1) * u j0
  | 0 => by simp
  | d + 1 => by
    have ih := tele j0 d
    have hu := u_pos (j0 + d)
    rw [show j0 + (d + 1) = (j0 + d) + 1 by ring, u_succ]
    push_cast at ih ⊢
    have : ((j0 : ℝ) + d + 1 + 1) *
        (u (j0 + d) * ((2 * ((j0 : ℝ) + d) + 1) / (2 * ((j0 : ℝ) + d) + 4)))
        = u (j0 + d) * ((2 * ((j0 : ℝ) + d) + 1) / 2) := by
      field_simp; ring
    rw [this]
    nlinarith

/-- **Explicit index.**  Every `v ≥ 1` is a leading-bit prefix of some `Cⱼ` with `j ≤ 4v + 4`. -/
theorem catalan_leading_le (v : ℕ) (hv : 1 ≤ v) :
    ∃ j, j ≤ 4 * v + 4 ∧ ∃ e, catalan j / 2 ^ e = v := by
  classical
  set j0 := 2 * v + 1
  have hex : ∃ s : ℕ, ((v : ℝ) + 1) / 2 ^ s < u j0 := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (((v : ℝ) + 1) / u j0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨s, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (u_pos j0)] at hs; linarith
  set s := Nat.find hex
  have hs : ((v : ℝ) + 1) / 2 ^ s < u j0 := Nat.find_spec hex
  have hu1 : u j0 ≤ 1 := le_trans (u_le j0) (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j0 : (0 : ℝ) ≤ j0)])
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, pow_zero, div_one] at hs
    have : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  -- minimality: `(v+1)/2^s ≥ u j0 / 2`
  have hTlo : u j0 / 2 ≤ ((v : ℝ) + 1) / 2 ^ s := by
    have hfail := Nat.find_min hex (show s - 1 < s by omega)
    push Not at hfail
    have e : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, show ((v : ℝ) + 1) / (2 * 2 ^ (s - 1)) = (((v : ℝ) + 1) / 2 ^ (s - 1)) / 2 by ring]
    linarith
  -- telescoping: `u (2 j0 + 2) < u j0 / 2`
  have htel := tele j0 (j0 + 2)
  have hlt : u (j0 + (j0 + 2)) < u j0 / 2 := by
    have hpos := u_pos j0
    push_cast at htel
    have : (0 : ℝ) < (j0 : ℝ) + (j0 + 2) + 1 := by positivity
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  obtain ⟨j, -, hj, he⟩ := leading_core v hv j0 le_rfl s hs (j0 + (j0 + 2)) (by omega)
    (lt_of_lt_of_le hlt hTlo)
  exact ⟨j, by omega, he⟩

/-! ## The family theorem -/

/-- **POSITIVE (family language).**  Every finite binary word `w` occurs in
`x_L = (2^L - √(4^L - 4)) / 2` for **every** sufficiently large `L`. -/
theorem eventually_occurs (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    ∃ L₀, ∀ L, L₀ ≤ L → ∃ n, OccursAt 2 (x L) w n := by
  obtain ⟨j, -, e, he⟩ := catalan_leading (2 ^ w.length + blockNatVal 2 w)
    (by have := Nat.one_le_two_pow (n := w.length); omega) 0
  refine ⟨(M j + 1) ^ 2, fun L hL => ⟨_, occurs_of_block w hw j L e ?_ ?_ he⟩⟩
  · have h1 : L < 4 ^ L := Nat.lt_pow_self (by norm_num)
    have : (M j + 1) ^ 2 < 4 ^ L := by omega
    exact_mod_cast this
  · have hCM : catalan j ≤ M j := by
      rw [M]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    have h1 : L < 4 ^ L := Nat.lt_pow_self (by norm_num)
    nlinarith

/-- **POSITIVE (uniform length).**  For every `ℓ`, every `x_L` with `L` large contains **every**
binary word of length `ℓ`: the length-`ℓ` factor complexity of `x_L` is eventually full. -/
theorem eventually_all_words (ℓ : ℕ) :
    ∃ L₀, ∀ L, L₀ ≤ L → ∀ w : List ℕ, w.length = ℓ → (∀ d ∈ w, d < 2) →
      ∃ n, OccursAt 2 (x L) w n := by
  classical
  have hw : ∀ f : Fin ℓ → Fin 2, ∀ d ∈ List.ofFn (fun i => (f i : ℕ)), d < 2 := by
    intro f d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact (f i).isLt
  choose L₀ hL₀ using fun f : Fin ℓ → Fin 2 => eventually_occurs _ (hw f)
  refine ⟨Finset.univ.sup L₀, fun L hL w hlen hbin => ?_⟩
  set f : Fin ℓ → Fin 2 := fun i => ⟨w.get ⟨i, by rw [hlen]; exact i.isLt⟩,
    hbin _ (List.get_mem _ _)⟩
  have hwf : List.ofFn (fun i => (f i : ℕ)) = w := by
    apply List.ext_get
    · simp [hlen]
    · intro n h1 h2; simp [f]
  have := hL₀ f L (le_trans (Finset.le_sup (Finset.mem_univ f)) hL)
  rwa [hwf] at this

/-! ## An index fixed by the word length alone -/

theorem catalan_le_four_pow (h : ℕ) : catalan h ≤ 4 ^ h := by
  have h1 := succ_mul_catalan_eq_centralBinom h
  have h2 := Nat.centralBinom_le_four_pow h
  nlinarith

theorem M_le (j : ℕ) : M j + 1 ≤ 4 ^ (j + 1) := by
  induction j with
  | zero => simp [M, catalan_zero]
  | succ i ih =>
    have hs : M (i + 1) = M i + catalan (i + 1) := by rw [M, M, sum_range_succ]
    have := catalan_le_four_pow (i + 1)
    rw [hs, pow_succ 4 (i + 1)]
    omega

/-- **POSITIVE (explicit, length only).**  Every `x_L` with `L ≥ 2^(m+5)` contains **every**
binary word of length `m`, starting at some `n ≤ (2^(m+4) + 1) L`.  At `L = 2^(m+5)` this is one
explicit quadratic irrational for all `2^m` words at once, each by position `O(4^m)`. -/
theorem all_words_explicit (m L : ℕ) (hL : 2 ^ (m + 5) ≤ L) (w : List ℕ) (hlen : w.length = m)
    (hw : ∀ d ∈ w, d < 2) :
    ∃ n, n ≤ (2 ^ (m + 4) + 1) * L ∧ OccursAt 2 (x L) w n := by
  have hval : blockNatVal 2 w < 2 ^ m := hlen ▸ blockNatVal_lt 2 w hw
  set v := 2 ^ w.length + blockNatVal 2 w with hv
  have hv1 : 1 ≤ v := by have := Nat.one_le_two_pow (n := w.length); omega
  obtain ⟨j, hj, e, he⟩ := catalan_leading_le v hv1
  have p1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have p4 : 2 ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
  have p5 : 2 ^ (m + 5) = 32 * 2 ^ m := by rw [pow_add]; ring
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [hlen] at hv
  have hjm : 2 * j + 1 ≤ 2 ^ (m + 4) + 1 := by omega
  have hjL : 2 * j + 2 < L := by omega
  have hML : (M j + 1) ^ 2 < 4 ^ L := by
    calc (M j + 1) ^ 2 ≤ (4 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left (M_le j) 2
      _ = 4 ^ (2 * j + 2) := by rw [← pow_mul]; ring_nf
      _ < 4 ^ L := Nat.pow_lt_pow_right (by norm_num) hjL
  have hCM : catalan j ≤ M j := by
    rw [M]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have hC : catalan j < 4 ^ L := by nlinarith
  refine ⟨_, ?_, occurs_of_block w hw j L e (by exact_mod_cast hML) hC he⟩
  calc (2 * j + 1) * L - (e + w.length) ≤ (2 * j + 1) * L := Nat.sub_le _ _
    _ ≤ (2 ^ (m + 4) + 1) * L := Nat.mul_le_mul_right _ hjm

end NormalNumbers.SqrtTwoRoutes.QuadCatalanWords
