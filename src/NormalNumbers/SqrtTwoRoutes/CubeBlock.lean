/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CubeRoot

/-!
# The cubic family: the cutoff-`j` grid for `z_L = 1 - (1 - 2^-L)^(1/3)`

Read `../../../MAZE.md` (row "Cubic family").

Clearing the `3`-power denominators of the first `j` Taylor terms gives the integer numerator
`Pn j L = ∑_{n=1}^{j} A_n 3^(a_j - a_n) 2^((j-n)L)` (`T_eq`).  Since `a` is strictly increasing,
every term but the last carries a factor `3`, so `Pn j L ≡ A_j (mod 3)` is a `3`-adic unit for
**every** `j ≥ 1` and **every** `L` (`Pn_coprime`): no parity condition and no prime cover.
The digits at `jL + v` read `2^v Pn / 3^(a_j)` up to a nonnegative error `≤ 2^(v+1-L)`
(`shadow`), and `4` has exact order `3^(a_j - 1)` modulo `3^(a_j)`, so the abstract grid layer
applies with `E = 2`, `G = 3^(a_j - 1)`, `d = 3` (`cube_block`).
-/

namespace NormalNumbers.SqrtTwoRoutes.CubeRoot

open Finset NormalNumbers.SqrtTwoRoutes.ExpGridFreq

theorem a3_le_a3 {n m : ℕ} (h : n ≤ m) : a3 n ≤ a3 m := by
  have hd := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n)
    (Nat.factorial_ne_zero m)).2 (Nat.factorial_dvd_factorial h)
  have := Finsupp.le_def.1 hd 3
  unfold a3; omega

theorem a3_lt_a3 {n m : ℕ} (h : n < m) : a3 n < a3 m := by
  have hd := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n)
    (Nat.factorial_ne_zero m)).2 (Nat.factorial_dvd_factorial h.le)
  have := Finsupp.le_def.1 hd 3
  unfold a3; omega

theorem le_a3 (n : ℕ) : n ≤ a3 n := by unfold a3; omega

/-- The integer numerator of the cutoff-`j` truncation, scaled by `2^(jL) 3^(a_j)`. -/
def Pn (j L : ℕ) : ℕ :=
  ∑ n ∈ range j, A (n + 1) * 3 ^ (a3 j - a3 (n + 1)) * 2 ^ ((j - (n + 1)) * L)

/-- **The numerator is a `3`-adic unit** for every `j ≥ 1` and every `L`. -/
theorem Pn_coprime (j L : ℕ) (hj : 1 ≤ j) : Nat.Coprime (Pn j L) 3 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hdvd : 3 ∣ ∑ n ∈ range i,
      A (n + 1) * 3 ^ (a3 (i + 1) - a3 (n + 1)) * 2 ^ ((i + 1 - (n + 1)) * L) := by
    refine dvd_sum fun n hn => ?_
    have hn := mem_range.1 hn
    have : 1 ≤ a3 (i + 1) - a3 (n + 1) := by have := a3_lt_a3 (show n + 1 < i + 1 by omega); omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
  obtain ⟨q, hq⟩ := hdvd
  rw [Pn, sum_range_succ, hq]
  simp only [Nat.sub_self, pow_zero, mul_one, zero_mul]
  rw [add_comm, mul_comm 3 q]
  exact (Nat.coprime_add_mul_right_left _ _ _).2 (A_coprime _)

/-- **Clearing denominators.**  `2^(jL) 3^(a_j) ∑_{n=1}^{j} c_n 2^(-nL) = Pn j L`. -/
theorem T_eq (j L : ℕ) :
    (2 : ℝ) ^ (j * L) * 3 ^ a3 j * ∑ n ∈ Ico 1 (j + 1), term (1 / 2 ^ L) n = (Pn j L : ℝ) := by
  rw [sum_Ico_eq_sum_range, show j + 1 - 1 = j by omega, mul_sum, Pn]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  obtain ⟨r, rfl⟩ : ∃ r, j = k + 1 + r := ⟨j - (k + 1), by omega⟩
  have e3 : (3 : ℝ) ^ a3 (k + 1 + r) = 3 ^ (a3 (k + 1 + r) - a3 (k + 1)) * 3 ^ a3 (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (a3_le_a3 (by omega))]
  have e2 : (2 : ℝ) ^ ((k + 1 + r) * L) = 2 ^ ((k + 1 + r - (k + 1)) * L) * (2 ^ L) ^ (k + 1) := by
    rw [show k + 1 + r - (k + 1) = r by omega, ← pow_mul, ← pow_add]; congr 1; ring
  rw [add_comm 1 k, term_pos _ (by positivity) _ (by omega), c_eq, e3, e2, one_div_pow]
  field_simp

/-- **Shadow.**  At position `jL + v` the digits of `z_L` read `2^v Pn / 3^(a_j)`, up to a
nonnegative error `≤ 2^(v+1-L)`. -/
theorem shadow (j L v : ℕ) (hL : 1 ≤ L) :
    ∃ err : ℝ, 0 ≤ err ∧ err ≤ 2 * 2 ^ v / 2 ^ L ∧
      z L * 2 ^ (j * L + v) = ((2 ^ v * Pn j L : ℕ) : ℝ) / 3 ^ a3 j + err := by
  set x : ℝ := 1 / 2 ^ L
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 2 ^ L := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
  obtain ⟨h0, h1⟩ := tail_bounds x hx0 hx1 j
  set T := ∑ n ∈ Ico 1 (j + 1), term x n
  set τ := (1 - (1 - x) ^ ((1 : ℝ) / 3)) - T
  refine ⟨2 ^ (j * L + v) * τ, by positivity, ?_, ?_⟩
  · have hk : (2 : ℝ) ^ (j * L + v) * x ^ (j + 1) = 2 ^ v / 2 ^ L := by
      simp only [x]
      rw [div_pow, one_pow, ← pow_mul, show L * (j + 1) = j * L + L by ring,
        pow_add (2 : ℝ) (j * L) L, pow_add]
      field_simp
    calc 2 ^ (j * L + v) * τ ≤ 2 ^ (j * L + v) * (2 * x ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * 2 ^ v / 2 ^ L := by rw [mul_left_comm, hk]; ring
  · have hT := T_eq j L
    have hz : z L = T + τ := by simp only [z, τ, x]; ring
    have h3 : (3 : ℝ) ^ a3 j ≠ 0 := by positivity
    have hTe : T = (Pn j L : ℝ) / 3 ^ a3 j / 2 ^ (j * L) := by
      rw [← hT]; field_simp; rfl
    rw [hz, add_mul, hTe, pow_add]; push_cast
    field_simp

/-- **The grid.**  `4` has exact order `3^(a_j - 1)` modulo `3^(a_j)`. -/
theorem cube_grid (j L : ℕ) (hj : 1 ≤ j) (u i : ℕ) (hi : i < 3 ^ (a3 j - 1)) :
    ∃ t, t < 3 ^ (a3 j - 1) ∧
      2 ^ (u + 2 * t) * Pn j L % (3 ^ (a3 j - 1) * 3) = 2 ^ u * Pn j L % 3 + i * 3 := by
  have ha : 1 ≤ a3 j := le_trans hj (le_a3 j)
  have hPu : Nat.Coprime (2 ^ u * Pn j L) 3 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (Pn_coprime j L hj)
  have hord := (ExpDyadic.four_pow_order 1 0 (a3 j) one_ne_zero (by simp)).2
  simp only [pow_one, zero_add] at hord
  obtain ⟨t, ht, hres⟩ := ExpDyadic.grid_hit (a3 j) 1 1 4 (2 ^ u * Pn j L) one_pos ha
    (by decide) hord (by norm_num) hPu i hi
  refine ⟨t, ht, ?_⟩
  have e : 2 ^ (u + 2 * t) * Pn j L = 4 ^ t * (2 ^ u * Pn j L) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add]; ring
  rw [e, ← pow_succ, Nat.sub_add_cancel ha]
  simpa using hres

open Classical in
/-- `grid_block` at cutoff `j` for the cubic family. -/
theorem cube_block (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j L K : ℕ) (hj : 1 ≤ j) (hL : 1 ≤ L)
    (hK : 2 * 3 ^ (a3 j - 1) * 2 ^ (K * (2 * 3 ^ (a3 j - 1))) ≤ 2 ^ L) :
    K * (2 * 3 ^ (a3 j - 1)) ≤ 2 ^ w.length *
        (((range (K * (2 * 3 ^ (a3 j - 1)))).filter fun v =>
          OccursAt 2 (z L) w (j * L + v)).card + 3 * (K * 2)) ∧
    2 ^ w.length * ((range (K * (2 * 3 ^ (a3 j - 1)))).filter fun v =>
          OccursAt 2 (z L) w (j * L + v)).card
      ≤ K * 2 * (3 ^ (a3 j - 1) + 4 * 2 ^ w.length) := by
  set G := 3 ^ (a3 j - 1)
  have ha : 1 ≤ a3 j := le_trans hj (le_a3 j)
  have hG : 0 < G := by positivity
  refine grid_block (z L) (j * L) 2 G 3 (Pn j L) (K * (2 * G)) hG (by norm_num)
    (fun u i hi => cube_grid j L hj u i hi) ?_ w hw K le_rfl
  intro v hv
  obtain ⟨err, he0, he1, hsh⟩ := shadow j L v hL
  refine ⟨err, he0, ?_, ?_⟩
  · have hGR : (0 : ℝ) < G := by exact_mod_cast hG
    have h1 : (2 : ℝ) * G * 2 ^ v ≤ 2 ^ L := by
      have : 2 * G * 2 ^ v ≤ 2 ^ L :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hv.le)) hK
      exact_mod_cast this
    calc err ≤ 2 * 2 ^ v / 2 ^ L := he1
      _ ≤ 1 / G := by rw [div_le_div_iff₀ (by positivity) hGR]; linarith
  · have hFR : (3 : ℝ) ^ a3 j = (G : ℝ) * 3 := by
      have : 3 ^ a3 j = G * 3 := by rw [← pow_succ, Nat.sub_add_cancel ha]
      exact_mod_cast this
    rw [hsh, hFR]; norm_num

/-! ## One block `[jL, (j+1)L)` -/

/-- The boundary loss in block `j`: the error margin and one cycle `E G = 2 · 3^(a_j - 1)`. -/
def cubeC (j : ℕ) : ℕ := 2 * (a3 j - 1) + 1 + 2 * 3 ^ (a3 j - 1)

open Classical in
/-- **One block.**  If `a_j ≥ n₀ + 1` then for every `L ≥ 1` the number `k` of starts `v < L` at
which `w` occurs at `jL + v` in `z_L` satisfies
`L/2^|w| - C - 4L/3^n₀ ≤ k ≤ L/2^|w| + 4L/3^n₀ + C`, with `C = cubeC j` independent of `L`. -/
theorem block_freq_cube (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j L n₀ : ℕ) (hj : 1 ≤ j)
    (hL : 1 ≤ L) (hgood : n₀ + 1 ≤ a3 j) :
    (L : ℝ) / 2 ^ w.length - cubeC j - L * (4 / 3 ^ n₀)
        ≤ (((range L).filter fun v => OccursAt 2 (z L) w (j * L + v)).card : ℝ)
      ∧ (((range L).filter fun v => OccursAt 2 (z L) w (j * L + v)).card : ℝ)
        ≤ L / 2 ^ w.length + L * (4 / 3 ^ n₀) + cubeC j := by
  set n := a3 j - 1
  set G := 3 ^ n
  set M := 2 * G
  set c := 2 * n + 1
  have hC : cubeC j = c + M := by simp only [cubeC, c, M, G, n]
  set p := 2 ^ w.length
  have hp : 0 < p := by positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hG : 0 < G := by positivity
  have hGn : 3 ^ n₀ ≤ G := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hGnR : (3 : ℝ) ^ n₀ ≤ G := by exact_mod_cast hGn
  have h3pos : (0 : ℝ) < 3 ^ n₀ := by positivity
  set occ := fun v => OccursAt 2 (z L) w (j * L + v)
  set k := ((range L).filter occ).card
  have hkL : k ≤ L := by
    have := card_filter_le (range L) occ; rwa [card_range] at this
  have hε0 : (0 : ℝ) ≤ L * (4 / 3 ^ n₀) := by positivity
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  rw [hC, hp']; push_cast
  by_cases hLc : L < c
  · have hLC : (L : ℝ) < c + M := by
      have : L < c + M := by omega
      exact_mod_cast this
    have hkR : (k : ℝ) ≤ L := by exact_mod_cast hkL
    have hLp : (L : ℝ) / p ≤ L := div_le_self (by positivity) hp1
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hLp0 : (0 : ℝ) ≤ L / p := by positivity
    constructor <;> linarith
  push Not at hLc
  set K := (L - c) / M
  have hM : 0 < M := Nat.mul_pos (by norm_num) hG
  have hKM : K * M ≤ L - c := Nat.div_mul_le_self _ _
  have hKM' : L - c < (K + 1) * M := by
    have := Nat.lt_div_mul_add (a := L - c) hM
    change L - c < K * M + M at this
    rw [add_mul, one_mul]; exact this
  have hLlt : L < K * M + c + M := by
    have e : (K + 1) * M = K * M + M := by ring
    omega
  have hKs : 2 * G * 2 ^ (K * M) ≤ 2 ^ L := by
    have hG4 : G ≤ 2 ^ (2 * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
    calc 2 * G * 2 ^ (K * M) ≤ 2 * 2 ^ (2 * n) * 2 ^ (K * M) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG4)
      _ = 2 ^ (c + K * M) := by rw [← pow_succ', ← pow_add]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hlo, hhi⟩ := cube_block w hw j L K hj hL hKs
  set kw := ((range (K * M)).filter fun v => OccursAt 2 (z L) w (j * L + v)).card
  set R := L - K * M
  have hrange : range L = range (K * M + R) := by congr 1; omega
  set B := ((range R).filter fun v => occ (K * M + v)).card
  have hdec : k = kw + B := by
    simp only [k, B, kw, card_filter]
    rw [hrange, sum_range_add]
  have hB : B ≤ R := by
    have := card_filter_le (range R) (fun v => occ (K * M + v)); rwa [card_range] at this
  have hMR : (M : ℝ) = 2 * G := by push_cast [M]; ring
  have hloR : ((K : ℝ) * M) ≤ p * (kw + 3 * (K * 2)) := by
    rw [hMR]; exact_mod_cast hlo
  have hhiR : (p : ℝ) * kw ≤ K * 2 * (G + 4 * p) := by exact_mod_cast hhi
  have hdecR : (k : ℝ) = kw + B := by exact_mod_cast hdec
  have hBR : (B : ℝ) ≤ L - K * M := by
    have h2 : K * M ≤ L := by omega
    have : ((B : ℕ) : ℝ) ≤ ((L - K * M : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast [Nat.cast_sub h2] at this; exact this
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hKML : (K : ℝ) * M ≤ L := by
    have : K * M ≤ L := by omega
    exact_mod_cast this
  have hLlt' : (L : ℝ) < K * M + c + M := by exact_mod_cast hLlt
  have hKE0 : (0 : ℝ) ≤ K * 2 := by positivity
  have hGq : (1 : ℝ) ≤ G / 3 ^ n₀ := by rw [le_div_iff₀ h3pos]; linarith
  have hε : (K : ℝ) * M * (4 / 3 ^ n₀) = 4 * (K * 2) * (G / 3 ^ n₀) := by rw [hMR]; ring
  have h4KE : 4 * ((K : ℝ) * 2) ≤ K * M * (4 / 3 ^ n₀) := by
    rw [hε]
    have := mul_le_mul_of_nonneg_left hGq (show (0 : ℝ) ≤ 4 * (K * 2) by positivity)
    linarith
  have hεL : (K : ℝ) * M * (4 / 3 ^ n₀) ≤ L * (4 / 3 ^ n₀) :=
    mul_le_mul_of_nonneg_right hKML (by positivity)
  have hwlo : (K : ℝ) * M / p ≤ kw + 3 * (K * 2) := by rw [div_le_iff₀ hpR]; linarith
  have hwhi : (kw : ℝ) ≤ K * M / p + 4 * (K * 2) := by
    have h1 : ((kw : ℝ) - 4 * (K * 2)) * p ≤ K * M := by rw [hMR]; linarith [hhiR]
    have := (le_div_iff₀ hpR).2 h1; linarith
  have hX : (L : ℝ) / p - (c + M) ≤ K * M / p := by
    have h1 : ((L : ℝ) - (c + M)) / p ≤ K * M / p :=
      div_le_div_of_nonneg_right (by linarith) hpR.le
    have h2 : ((c : ℝ) + M) / p ≤ c + M := div_le_self (by positivity) hp1
    rw [sub_div] at h1; linarith
  have hY : (K : ℝ) * M / p ≤ L / p := div_le_div_of_nonneg_right hKML hpR.le
  rw [hdecR]
  constructor
  · linarith only [hwlo, hB0, hX, h4KE, hεL, hKE0]
  · linarith only [hwhi, hY, h4KE, hεL, hBR, hLlt']

end NormalNumbers.SqrtTwoRoutes.CubeRoot
