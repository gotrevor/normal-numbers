/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangeTransfer

/-!
# Every one bit of `H x` forces `k` consecutive ones in an odd multiple of `x` 1️⃣

The signed variant.  Notation of `ChangeTransfer`: `L = 2^k`, `H = L!`
(`cH k`), the odd menu `o < 3L` (`menu k`), the delay `C = 4H + 2k + 1` (`cC k`), and
`ones k = [1, …, 1]` (length `k`).

* `ones_of_fract`: if `fract (2^p y) ≥ 1 - 2^(-k)`, the word `ones k` starts at `p` in `y`.
* **`hit_of_one`**: for irrational `x`, if the binary digit of `H x` at `n` is `1`, some odd
  `o < 3L` has `ones k` at a start `p ∈ [n, n + C]` in `o x`.  Proof:
  `LinearCapWindow.reduced_approx` at `y = 2^n x` gives `D ≤ L`, `e = D y - j`, `0 < |e| < 1/L`.
  - `e < 0`: `fract (D y) = 1 + e ≥ 1 - 1/L`.  Writing `D = 2^v o`, `o` odd, `fract (D y)` is the
    orbit point of `o x` at `n + v`, so `ones k` starts there; `o ≤ L`, `v ≤ k`.
  - `e > 0`: with `K = H / D`, `K e = H y - K j > 0`, so `K e ≥ fract (K e) = fract (H y) ≥ 1/2`
    (the bit is `1`), hence `e ≥ 1/(2H)`.  `reduced_hit` then gives `2^s e < 1/L`, so
    `2^s < 2H`, and the hit at `n + s + w`, `w ≤ 2k + 1`.
  No change is needed: one-sidedness uses the matching endpoint of the all-ones cylinder.
* **`ones_le_occ`** (unconditional, every irrational `x`, every `T`):
  `onesCount (H x) T ≤ (C + 1) · Σ_{o ∈ menu} occCount (o x) (ones k) (T + C)`.

The arithmetic input, as a named hypothesis.

* **`BBCPOnes`**: a real irrational `ξ ∈ (0, 1)` that is a root of a nonzero rational polynomial
  of degree `≤ d` has `c N^(1/d) ≤ onesCount ξ N` for all large `N`, some `c > 0`.  Source:
  D. H. Bailey, J. M. Borwein, R. E. Crandall, C. Pomerance, *On the binary expansions of
  algebraic numbers*, J. Théor. Nombres Bordeaux 16 (2004), 487-518, Theorem 7.1 (p. 501): for
  real algebraic `y` of degree `D > 1` and `ε > 0`, `#(|y|, N) > (1 - ε)(2 A_D)^(-1/D) N^(1/D)`
  for all sufficiently large `N`, `A_D > 0` the leading coefficient of the minimal integer
  polynomial of `|y| / 2^⌊lg |y|⌋`; `#(x, N)` (p. 491) counts the one bits `x_m`, `m ≤ N`, of the
  expansion `(… x_0 . x_1 x_2 …)₂` not ending in ones.  Transcription: for `ξ ∈ (0, 1)` the integer
  bits vanish and `x_m = dg ξ (m - 1)`, so `#(ξ, N) = onesCount ξ N`; the degree `D` of `ξ` is
  `≤ d`, so `N^(1/D) ≥ N^(1/d)` for `N ≥ 1`, and `ε = 1/2`, `c = (2 A_D)^(-1/D) / 2`: a
  weakening.  Read from the scanned PDF (numdam, pages 491 and 501).  `bbcp_needs_irrational`:
  without irrationality the Prop is false (`ξ = 1/2`, `d = 1`).
* **`algebraic_ones_sum`** (under `BBCPOnes`): for irrational `x` a root of a nonzero rational
  polynomial of degree `≤ d`, there are `c > 0`, `T₀` with
  `c T^(1/d) ≤ Σ_{o ∈ menu} occCount (o x) (ones k) (T + C)` for EVERY `T ≥ T₀`.
* **`algebraic_ones_fixed`** (under `BBCPOnes`): one fixed odd `o < 3 · 2^k` has
  `c T^(1/d) ≤ occCount (o x) (ones k) (T + C)` for arbitrarily large `T`.  The winner is not
  identified, and the fixed-`o` form holds along an unbounded set of `T`, not for all `T`.
* `poly_fract`: if `x` is a root of `p` (nonzero, degree `≤ d`), then `fract (H x)` is a root of
  `p ∘ ((X + m)/H)`, nonzero of degree `≤ d` (degree preservation, explicit).

Scope.  `ones_le_occ` is the new unconditional statement; it never uses a positive density of
ones.  The corollaries do not say that `o = 1` works.  The all-zeros word would follow from
`-x` and complementation; not done here.  No literature novelty is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.OnesTransfer

open NormalNumbers TriplePin TwoFrequency EightBridge LinearCapWindow ChangeTransfer Polynomial
  WindowedBlock
open scoped Classical

/-- The word of `k` ones. -/
def ones (k : ℕ) : List ℕ := List.replicate k 1

/-- One bits of `y` among the first `T` digits. -/
noncomputable def onesCount (y : ℝ) (T : ℕ) : ℕ := ((Finset.range T).filter fun n => dg y n = 1).card

lemma ones_length (k : ℕ) : (ones k).length = k := List.length_replicate

lemma ones_bin (k : ℕ) : ∀ d ∈ ones k, d < 2 := by
  intro d hd; rw [ones, List.mem_replicate] at hd; omega

/-! ## The all-ones cylinder -/

theorem ones_of_floor (y : ℝ) : ∀ k p, ⌊(2 : ℝ) ^ k * orb y p⌋ = 2 ^ k - 1 →
    ∀ i < k, dg y (p + i) = 1 := by
  intro k
  induction k with
  | zero => intro p _ i hi; omega
  | succ k ih =>
    intro p h i hi
    rw [floor_pow_succ] at h
    have hd := dg_le y p
    have hl := floor_pow_lt y (p + 1) k
    have h0 := floor_pow_nonneg y (p + 1) k
    have hpk : (0 : ℤ) < 2 ^ k := by positivity
    have hdp : dg y p = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h1 | h1
      · rw [h1] at h; push_cast at h; rw [pow_succ] at h; omega
      · exact h1
    rw [hdp] at h; push_cast at h
    have hrest : ⌊(2 : ℝ) ^ k * orb y (p + 1)⌋ = 2 ^ k - 1 := by rw [pow_succ] at h; linarith
    rcases i with _ | i
    · simpa using hdp
    · have := ih (p + 1) hrest i (by omega)
      rwa [show p + 1 + i = p + (i + 1) by omega] at this

/-- **The all-ones cylinder.**  If `fract (2^p y) ≥ 1 - 2^(-k)`, then `ones k` starts at `p`. -/
theorem ones_of_fract {y : ℝ} {k p : ℕ} (h : 1 - 1 / 2 ^ k ≤ orb y p) :
    OccursAt 2 y (ones k) p := by
  have hfl : ⌊(2 : ℝ) ^ k * orb y p⌋ = 2 ^ k - 1 := by
    rw [Int.floor_eq_iff]
    have h1 := orb_lt_one y p
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    push_cast
    constructor
    · have := mul_le_mul_of_nonneg_left h hk.le
      rw [mul_sub, mul_one, mul_one_div_cancel hk.ne'] at this; linarith
    · nlinarith
  have hall := ones_of_floor y k p hfl
  intro j hj
  rw [ones_length] at hj
  have := hall j hj
  unfold dg at this
  simp only [ones, List.getElem_replicate]; exact this

/-! ## One bit, one hit -/

lemma half_of_one {z : ℝ} {n : ℕ} (h : dg z n = 1) : 1 / 2 ≤ orb z n := by
  have hf := floor_pow_orb z n 1
  simp only [Finset.sum_range_one, pow_one, Nat.sub_self, pow_zero, one_mul, add_zero, h] at hf
  rw [Int.floor_eq_iff] at hf
  push_cast at hf
  linarith [hf.1]

/-- **One bit, one hit.**  For irrational `x`, a one bit of `H x` at `n` gives an odd
`o < 3 · 2^k` and a start `p ∈ [n, n + C]` of `ones k` in `o x`. -/
theorem hit_of_one (k : ℕ) {x : ℝ} (hx : Irrational x) {n : ℕ}
    (hn : dg ((cH k : ℝ) * x) n = 1) :
    ∃ o ∈ menu k, ∃ p, n ≤ p ∧ p ≤ n + cC k ∧ OccursAt 2 ((o : ℝ) * x) (ones k) p := by
  have hy : Irrational ((2 : ℝ) ^ n * x) := by
    have := hx.natCast_mul (m := 2 ^ n) (by positivity)
    push_cast at this; exact this
  obtain ⟨D, j, hD0, hDL, hcop, he0, hel⟩ := reduced_approx hy k
  set e := (D : ℝ) * (2 ^ n * x) - j with he
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · -- `e < 0`: the all-ones word sits at `n + v` in the odd part of `D`
    obtain ⟨v, o, hodd, hDvo⟩ := Nat.exists_eq_two_pow_mul_odd hD0.ne'
    have hoD : o ≤ D := by rw [hDvo]; exact Nat.le_mul_of_pos_left o (by positivity)
    have hvk : v ≤ k := by
      have : 2 ^ v ≤ 2 ^ k := le_trans (by rw [hDvo]; exact Nat.le_mul_of_pos_right _ hodd.pos) hDL
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    refine ⟨o, ?_, n + v, by omega, ?_, ?_⟩
    · have h2k : 0 < 2 ^ k := by positivity
      simp only [menu, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hodd⟩
    · simp only [cC]; omega
    · apply ones_of_fract
      have hab : |e| = -e := abs_of_neg hneg
      have hL1 : (1 : ℝ) / 2 ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hfr : orb ((o : ℝ) * x) (n + v) = 1 + e := by
        unfold orb
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, j - 1, ?_⟩
        have : (2 : ℝ) ^ (n + v) * ((o : ℝ) * x) = D * (2 ^ n * x) := by
          rw [hDvo]; push_cast; ring
        rw [this]; push_cast; simp only [e] at *; ring
      rw [hfr]; linarith
  · -- `e > 0`: `e ≥ 1/(2H)` and the bounded-delay hit
    obtain ⟨s, hs, o, w, hodd, ho, hw, hocc⟩ :=
      reduced_hit modularWalk (ones k) (ones_bin k) x n D j hD0 (by rwa [ones_length])
        hcop he0 (by rwa [ones_length])
    rw [ones_length] at hs ho hw
    obtain ⟨Q, hQ⟩ : D ∣ cH k := Nat.dvd_factorial hD0 hDL
    have hQ0 : 0 < Q := by
      rcases Nat.eq_zero_or_pos Q with h | h
      · have := cH_pos k; rw [hQ, h, mul_zero] at this; omega
      · exact h
    have hQH : (Q : ℝ) ≤ cH k := by
      have : Q ≤ cH k := by rw [hQ]; exact Nat.le_mul_of_pos_left Q hD0
      exact_mod_cast this
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have hid : (Q : ℝ) * e = 2 ^ n * ((cH k : ℝ) * x) - (((Q : ℤ) * j : ℤ) : ℝ) := by
      rw [hQ]; push_cast; simp only [e]; ring
    have hfr : Int.fract ((Q : ℝ) * e) = orb ((cH k : ℝ) * x) n := by
      rw [hid, Int.fract_sub_intCast]; rfl
    have hQe : 1 / 2 ≤ (Q : ℝ) * e := by
      have h1 := half_of_one hn
      rw [← hfr] at h1
      have h2 : Int.fract ((Q : ℝ) * e) ≤ (Q : ℝ) * e := by
        have := Int.floor_nonneg.2 (mul_pos hQr hpos).le
        have := Int.floor_add_fract ((Q : ℝ) * e)
        have : (0 : ℝ) ≤ ⌊(Q : ℝ) * e⌋ := by exact_mod_cast (Int.floor_nonneg.2 (mul_pos hQr hpos).le)
        linarith
      linarith
    have hHe : 1 / 2 ≤ (cH k : ℝ) * |e| := by
      rw [abs_of_pos hpos]; nlinarith
    have hL1 : (1 : ℝ) / 2 ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h2s : (2 : ℝ) ^ s < 2 * cH k := by
      have hH0 : (0 : ℝ) < cH k := by exact_mod_cast cH_pos k
      have h1 : (2 : ℝ) ^ s * (1 / 2) ≤ 2 ^ s * ((cH k : ℝ) * |e|) :=
        mul_le_mul_of_nonneg_left hHe (by positivity)
      have h3 : (cH k : ℝ) * (2 ^ s * |e|) < cH k * 1 :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hs hL1) hH0
      nlinarith
    have hsn : s < 4 * cH k := by
      have : 2 ^ s < 2 * cH k := by exact_mod_cast h2s
      have := @Nat.lt_two_pow_self s
      omega
    refine ⟨o, ?_, n + s + w, by omega, ?_, hocc⟩
    · simp only [menu, Finset.mem_filter, Finset.mem_range]; exact ⟨ho, hodd⟩
    · simp only [cC]; omega

/-- **The one-bit transfer** (unconditional): for irrational `x` and every `T`,
`onesCount (H x) T ≤ (C + 1) · Σ_{o ∈ menu} ChangeTransfer.occCount (o x) (ones k) (T + C)`. -/
theorem ones_le_occ (k : ℕ) {x : ℝ} (hx : Irrational x) (T : ℕ) :
    onesCount ((cH k : ℝ) * x) T ≤
      (cC k + 1) * ∑ o ∈ menu k, ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) := by
  have := count_transfer (ones k) x (fun n => dg ((cH k : ℝ) * x) n = 1)
    (fun n hn => by rw [ones_length]; exact hit_of_one k hx hn) T
  rwa [ones_length] at this

/-! ## The literature input and its guard -/

/-- **Bailey-Borwein-Crandall-Pomerance, one bits of algebraic numbers** (J. Théor. Nombres
Bordeaux 16 (2004), 487-518, Theorem 7.1, `ε = 1/2`, degree bounded by `d`): a real irrational
`ξ ∈ (0, 1)` that is a root of a nonzero rational polynomial of degree `≤ d` has
`c N^(1/d) ≤ onesCount ξ N` for all large `N`. -/
def BBCPOnes : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ < 1 → Irrational ξ → ∀ (d : ℕ) (p : ℚ[X]), p ≠ 0 → p.natDegree ≤ d →
    aeval ξ p = 0 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ onesCount ξ N

lemma dg_half_zero : dg (1 / 2 : ℝ) 0 = 1 := by
  unfold dg digitOf
  rw [Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
  norm_num

lemma onesCount_half (N : ℕ) : onesCount (1 / 2 : ℝ) N ≤ 1 := by
  unfold onesCount
  calc _ ≤ ({0} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter] at hi
        rcases i with _ | i
        · simp
        · rw [dg_half] at hi; exact absurd hi.2 (by norm_num)
    _ = 1 := rfl

/-- **Guard check**: without irrationality the Prop is false (`ξ = 1/2`, `d = 1`). -/
theorem bbcp_needs_irrational : ¬ ∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ (d : ℕ) (p : ℚ[X]), p ≠ 0 →
    p.natDegree ≤ d → aeval ξ p = 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ onesCount ξ N := by
  intro h
  have hp : (X - C (1 / 2 : ℚ) : ℚ[X]) ≠ 0 := X_sub_C_ne_zero _
  obtain ⟨c, hc, N₀, H⟩ := h (1 / 2) (by norm_num) (by norm_num) 1 _ hp
    (by rw [natDegree_X_sub_C]) (by simp)
  set N := N₀ + ⌈2 / c⌉₊
  have hN := H N (by omega)
  simp only [Nat.cast_one, div_one, Real.rpow_one] at hN
  have h1 : (2 / c : ℝ) ≤ N := by
    have := Nat.le_ceil (2 / c)
    have : (⌈2 / c⌉₊ : ℝ) ≤ N := by simp only [N]; push_cast; linarith
    linarith
  have h2 : (2 : ℝ) ≤ c * N := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have h3 : (onesCount (1 / 2 : ℝ) N : ℝ) ≤ 1 := by exact_mod_cast onesCount_half N
  linarith

/-! ## Algebraic `x` -/

lemma onesCount_fract (z : ℝ) (T : ℕ) : onesCount (Int.fract z) T = onesCount z T := by
  unfold onesCount dg; simp only [Int.fract_fract]

/-- **Degree preservation.**  If `x` is a root of `p ≠ 0` with `natDegree p ≤ d`, then
`fract (H x) = H x - m` is a root of `p ∘ ((X + m)/H)`, nonzero of degree `≤ d`. -/
theorem poly_fract (H : ℕ) (hH : 0 < H) {x : ℝ} {d : ℕ} {p : ℚ[X]}
    (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ d ∧ aeval (Int.fract ((H : ℝ) * x)) q = 0 := by
  set m := ⌊(H : ℝ) * x⌋
  set r : ℚ[X] := C ((H : ℚ)⁻¹) * (X + C (m : ℚ))
  have hHq : (H : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hH.ne')
  have hr : r.natDegree = 1 := by
    simp only [r]; rw [natDegree_C_mul hHq, natDegree_X_add_C]
  have hp1 : 1 ≤ p.natDegree := by
    by_contra h0
    push Not at h0
    have : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero this] at hp hpx
    simp only [aeval_C, eq_ratCast] at hpx
    apply hp; rw [show p.coeff 0 = 0 by exact_mod_cast hpx, map_zero]
  refine ⟨p.comp r, ?_, ?_, ?_⟩
  · intro h0
    have := natDegree_comp (p := p) (q := r)
    rw [h0, natDegree_zero, hr, mul_one] at this; omega
  · rw [natDegree_comp, hr, mul_one]; exact hpd
  · rw [aeval_comp]
    have : aeval (Int.fract ((H : ℝ) * x)) r = x := by
      simp only [r, map_mul, map_add, aeval_C, aeval_X, eq_ratCast, Int.fract]
      push_cast
      have : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      field_simp
      ring
    rw [this, hpx]

/-- The one-bit input at `ξ = fract (H x)`. -/
theorem ones_lower (hB : BBCPOnes) (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ} {p : ℚ[X]}
    (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ ((1 : ℝ) / d) ≤ onesCount ((cH k : ℝ) * x) N := by
  set z := (cH k : ℝ) * x
  have hz : Irrational z := hx.natCast_mul (by have := cH_pos k; omega)
  have hξ : Irrational (Int.fract z) := by rw [Int.fract]; exact hz.sub_intCast _
  have hξ0 : 0 < Int.fract z := by
    rcases (Int.fract_nonneg z).lt_or_eq with h | h
    · exact h
    · exfalso; apply hξ; exact ⟨0, by rw [← h]; simp⟩
  obtain ⟨q, hq, hqd, hqx⟩ := poly_fract (cH k) (cH_pos k) hp hpd hpx
  obtain ⟨c, hc, N₀, H⟩ := hB _ hξ0 (Int.fract_lt_one z) hξ d q hq hqd hqx
  exact ⟨c, hc, N₀, fun N hN => by rw [← onesCount_fract]; exact H N hN⟩

/-- **All large prefixes, summed over the fixed menu** (under `BBCPOnes`): for irrational `x`, a
root of a nonzero rational polynomial of degree `≤ d`, eventually
`c T^(1/d) ≤ Σ_{o ∈ menu} ChangeTransfer.occCount (o x) (ones k) (T + C)`. -/
theorem algebraic_ones_sum (hB : BBCPOnes) (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ}
    {p : ℚ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T ≥ T₀,
      c * (T : ℝ) ^ ((1 : ℝ) / d) ≤
        ∑ o ∈ menu k, (ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) : ℝ) := by
  obtain ⟨c, hc, N₀, H⟩ := ones_lower hB k hx hp hpd hpx
  have hK : (0 : ℝ) < cC k + 1 := by positivity
  refine ⟨c / (cC k + 1), div_pos hc hK, N₀, fun T hT => ?_⟩
  have h1 := H T hT
  have h2 : (onesCount ((cH k : ℝ) * x) T : ℝ) ≤
      ((cC k + 1 : ℕ) : ℝ) * ∑ o ∈ menu k, (ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) : ℝ) := by
    exact_mod_cast ones_le_occ k hx T
  push_cast at h2
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

/-- **One fixed odd multiplier** (under `BBCPOnes`): for irrational `x`, a root of a nonzero
rational polynomial of degree `≤ d`, one odd `o < 3 · 2^k` has
`c T^(1/d) ≤ ChangeTransfer.occCount (o x) (ones k) (T + C)` for arbitrarily large `T`. -/
theorem algebraic_ones_fixed (hB : BBCPOnes) (k : ℕ) {x : ℝ} (hx : Irrational x) {d : ℕ}
    {p : ℚ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ o ∈ menu k, ∀ T₀ : ℕ, ∃ T ≥ T₀,
      c * (T : ℝ) ^ ((1 : ℝ) / d) ≤ ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC k) := by
  obtain ⟨c, hc, N₀, H⟩ := ones_lower hB k hx hp hpd hpx
  set K : ℝ := (((cC k + 1) * (menu k).card : ℕ) : ℝ)
  have hK : 0 < K := by
    have : 0 < (menu k).card := Finset.card_pos.2 ⟨1, one_mem_menu k⟩
    simp only [K]; positivity
  have hF : ∀ T, onesCount ((cH k : ℝ) * x) T ≤ (cC (ones k).length + 1) *
      ∑ o ∈ menu (ones k).length, ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC (ones k).length) := by
    intro T; rw [ones_length]; exact ones_le_occ k hx T
  obtain ⟨o, ho, hfreq⟩ := fixed_of_transfer (ones k) x _ hF
    (g := fun T => c * (T : ℝ) ^ ((1 : ℝ) / d)) ⟨N₀, H⟩
  rw [ones_length] at ho hfreq
  refine ⟨c / K, div_pos hc hK, o, ho, fun T₀ => ?_⟩
  obtain ⟨T, hT, hg⟩ := hfreq T₀
  refine ⟨T, hT, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  simpa [K, mul_comm] using hg

end NormalNumbers.SqrtTwoRoutes.OnesTransfer
