/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpCorridor

/-!
# Every word in the binary digits of the `2`-adic inverse of `3^a`

Read `../../../MAZE.md` (row "Trinomial family: 2-adic inverse words").

For the trinomial lane: the Fuss–Catalan coefficient `C_r / d` of the small root of
`X^(2^j) - 4X + 2` is `≡ q⁻¹ (mod 2^L)`, `q = 3^a`, once `j` is large.  Here is the word content of
that residue.  If `q N ≡ 1 (mod 2^L)` and `N < 2^L`, write `q N = 1 + t 2^L`; then the top `L - 1`
bits of `N`, most significant first, are exactly the first `L - 1` binary digits of `t / q`
(`bit_eq_digit`; the last bit differs), and `t` is prime to `3`.  `4` has exact order `3^(a-1)`
modulo `3^a`, so one period `2 · 3^(a-1)` of `t / q` already contains every binary word `w` with
`3 · 2^|w| < 3^(a-1)` (`grid_block` with zero shadow error).

**POSITIVE (finite, exact)** (`inv_words`): for `q = 3^a` with `3 · 2^|w| < 3^(a-1)`, every
`L > 2 · 3^(a-1) + |w|` and the `N < 2^L` with `q N ≡ 1 (mod 2^L)`, the word `w` occurs among the
top bits of `N`.  A statement about one residue; the bridge to the digits of the root is separate.
-/

namespace NormalNumbers.SqrtTwoRoutes.InvWords

open Finset NormalNumbers.SqrtTwoRoutes.ExpGridFreq

/-- The grid for `t / 3^a`: `4` has exact order `3^(a-1)` modulo `3^a`. -/
theorem inv_grid (a t : ℕ) (ha : 1 ≤ a) (ht : Nat.Coprime t 3) (u i : ℕ) (hi : i < 3 ^ (a - 1)) :
    ∃ s, s < 3 ^ (a - 1) ∧
      2 ^ (u + 2 * s) * t % (3 ^ (a - 1) * 3) = 2 ^ u * t % 3 + i * 3 := by
  have hPu : Nat.Coprime (2 ^ u * t) 3 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) ht
  have hord := (ExpDyadic.four_pow_order 1 0 a one_ne_zero (by simp)).2
  simp only [pow_one, zero_add] at hord
  obtain ⟨s, hs, hres⟩ := ExpDyadic.grid_hit a 1 1 4 (2 ^ u * t) one_pos ha
    (by decide) hord (by norm_num) hPu i hi
  refine ⟨s, hs, ?_⟩
  have e : 2 ^ (u + 2 * s) * t = 4 ^ s * (2 ^ u * t) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add]; ring
  rw [e, ← pow_succ, Nat.sub_add_cancel ha]
  simpa using hres

open Classical in
/-- **One period of `t / 3^a` contains every word** once `3 · 2^|w| < 3^(a-1)`. -/
theorem words_in_period (a t : ℕ) (ha : 1 ≤ a) (ht : Nat.Coprime t 3) (w : List ℕ)
    (hw : ∀ d ∈ w, d < 2) (hq : 3 * 2 ^ w.length < 3 ^ (a - 1)) :
    ∃ v, v < 2 * 3 ^ (a - 1) ∧ OccursAt 2 ((t : ℝ) / 3 ^ a) w v := by
  set G := 3 ^ (a - 1)
  have hG : 0 < G := by positivity
  have hq3 : (3 : ℝ) ^ a = (G : ℝ) * 3 := by
    have : 3 ^ a = G * 3 := by rw [← pow_succ, Nat.sub_add_cancel ha]
    exact_mod_cast this
  obtain ⟨hlo, -⟩ := grid_block ((t : ℝ) / 3 ^ a) 0 2 G 3 t (1 * (2 * G)) hG (by norm_num)
    (fun u i hi => inv_grid a t ha ht u i hi)
    (fun v _ => ⟨0, le_rfl, by positivity, by rw [hq3]; push_cast; ring⟩) w hw 1 le_rfl
  set k := ((range (1 * (2 * G))).filter fun v => OccursAt 2 ((t : ℝ) / 3 ^ a) w (0 + v)).card
  have hk : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    rw [h0] at hlo
    have : 2 * G ≤ 2 ^ w.length * 6 := by simpa using hlo
    omega
  obtain ⟨v, hv⟩ := card_pos.1 hk
  obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
  exact ⟨v, by simpa using hv1, by simpa using hv2⟩

/-- **Bits of `N` are digits of `t / q`.**  If `q N = 1 + t 2^L` with `N` odd, then digit
`i < L - 1` of `t / q` is bit `L - 1 - i` of `N`. -/
theorem bit_eq_digit (q N t L i : ℕ) (hq : 0 < q) (htq : t < q) (hN : q * N = 1 + t * 2 ^ L)
    (hodd : N % 2 = 1) (hi : i + 1 < L) :
    digitOf 2 (Int.fract ((t : ℝ) / q)) i = N / 2 ^ (L - 1 - i) % 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfr : Int.fract ((t : ℝ) / q) = (t : ℝ) / q := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, by rw [div_lt_one hqR]; exact_mod_cast htq⟩
  unfold digitOf
  rw [hfr]
  simp only [Nat.cast_ofNat]
  set e := L - 1 - i
  have he : 1 ≤ e := by omega
  have hL : L = (i + 1) + e := by omega
  set A := N / 2 ^ e
  set B := N % 2 ^ e
  have hNAB : N = 2 ^ e * A + B := (Nat.div_add_mod N _).symm
  have hB1 : 1 ≤ B := by
    have : N % 2 ^ e % 2 = N % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    by_contra h
    have hB0 : B = 0 := by omega
    rw [show N % 2 ^ e = B from rfl, hB0] at this
    omega
  have hB2 : B < 2 ^ e := Nat.mod_lt _ (by positivity)
  have hfloor : ⌊(t : ℝ) / q * 2 ^ (i + 1)⌋ = (A : ℤ) := by
    rw [Int.floor_eq_iff]
    have hNR : (q : ℝ) * N = 1 + t * 2 ^ L := by exact_mod_cast hN
    have hNABR : (N : ℝ) = 2 ^ e * A + B := by exact_mod_cast hNAB
    have hB1R : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hB2R : (B : ℝ) < 2 ^ e := by exact_mod_cast hB2
    have he2 : (0 : ℝ) < 2 ^ e := by positivity
    -- t / q * 2^(i+1) = A + (B - 1/q) / 2^e
    have key : (t : ℝ) / q * 2 ^ (i + 1) = A + (B - 1 / q) / 2 ^ e := by
      have h2L : (2 : ℝ) ^ L = 2 ^ (i + 1) * 2 ^ e := by rw [hL, pow_add]
      have ht' : (t : ℝ) = (q * N - 1) / 2 ^ L := by
        rw [hNR]; field_simp; ring
      rw [ht', h2L, hNABR]
      field_simp
      ring
    rw [key]
    have hq1 : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqR]; exact_mod_cast hq
    have hq0 : 0 < 1 / (q : ℝ) := by positivity
    constructor
    · have : 0 ≤ ((B : ℝ) - 1 / q) / 2 ^ e := div_nonneg (by linarith) he2.le
      push_cast; linarith
    · have : ((B : ℝ) - 1 / q) / 2 ^ e < 1 := by rw [div_lt_one he2]; linarith
      push_cast; linarith
  rw [hfloor]
  simp

open Classical in
/-- **POSITIVE (every word in the `2`-adic inverse of `3^a`).**  If `3 · 2^|w| < 3^(a-1)`,
`L > 2 · 3^(a-1) + |w|`, `N < 2^L` and `3^a N ≡ 1 (mod 2^L)`, then `w` occurs among the bits of
`N` read most significant first: some `p` with `p + |w| < L` has bit `L - 1 - (p + i)` of `N`
equal to `w[i]` for every `i < |w|`. -/
theorem inv_words (a : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hq : 3 * 2 ^ w.length < 3 ^ (a - 1))
    (L N : ℕ) (hL : 2 * 3 ^ (a - 1) + w.length < L) (hNL : N < 2 ^ L)
    (hN : 3 ^ a * N % 2 ^ L = 1) :
    ∃ p, p + w.length < L ∧ ∀ i (hi : i < w.length), N / 2 ^ (L - 1 - (p + i)) % 2 = w[i] := by
  have ha : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    subst this
    simp at hq
  set q := 3 ^ a
  have hq0 : 0 < q := by positivity
  have h2L : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  -- q N = 1 + t 2^L
  set t := q * N / 2 ^ L
  have hqN : q * N = 1 + t * 2 ^ L := by
    have h := Nat.div_add_mod (q * N) (2 ^ L)
    rw [hN] at h
    change 2 ^ L * t + 1 = q * N at h
    rw [mul_comm t]; omega
  have htq : t < q := by
    by_contra h
    push Not at h
    have : q * 2 ^ L ≤ t * 2 ^ L := Nat.mul_le_mul_right _ h
    have : q * N < q * 2 ^ L := Nat.mul_lt_mul_of_pos_left hNL hq0
    omega
  have ht3 : Nat.Coprime t 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have hq3 : 3 ∣ q := dvd_pow_self 3 (by omega)
    have : 3 ∣ 1 + t * 2 ^ L := hqN ▸ dvd_mul_of_dvd_left hq3 N
    have : 3 ∣ t * 2 ^ L := dvd_mul_of_dvd_left h3 _
    omega
  have hodd : N % 2 = 1 := by
    have h1 : 3 ^ a * N % 2 = 1 := by
      have := Nat.mod_mod_of_dvd (3 ^ a * N) (dvd_pow_self 2 (by omega : L ≠ 0))
      rw [hN] at this; omega
    rw [Nat.mul_mod, Nat.pow_mod] at h1
    norm_num at h1
    exact h1
  obtain ⟨v, hv, hocc⟩ := words_in_period a t ha ht3 w hw hq
  refine ⟨v, by omega, fun i hi => ?_⟩
  have := hocc i hi
  rw [← bit_eq_digit q N t L (v + i) hq0 htq hqN hodd (by omega)]
  exact_mod_cast this

/-- **The digit correspondence.**  If `3^a N ≡ 1 (mod 2^L)` and `N < 2^L`, there is `t < 3^a`
prime to `3` such that digit `i < L - 1` of `t / 3^a` is bit `L - 1 - i` of `N`. -/
theorem inv_digits (a L N : ℕ) (ha : 1 ≤ a) (hL : 1 ≤ L) (hNL : N < 2 ^ L)
    (hN : 3 ^ a * N % 2 ^ L = 1) :
    ∃ t, t < 3 ^ a ∧ Nat.Coprime t 3 ∧ ∀ i, i + 1 < L →
      digitOf 2 (Int.fract ((t : ℝ) / 3 ^ a)) i = N / 2 ^ (L - 1 - i) % 2 := by
  set q := 3 ^ a
  have hq0 : 0 < q := by positivity
  set t := q * N / 2 ^ L
  have hqN : q * N = 1 + t * 2 ^ L := by
    have h := Nat.div_add_mod (q * N) (2 ^ L)
    rw [hN] at h
    change 2 ^ L * t + 1 = q * N at h
    rw [mul_comm t]; omega
  have htq : t < q := by
    by_contra h
    push Not at h
    have : q * 2 ^ L ≤ t * 2 ^ L := Nat.mul_le_mul_right _ h
    have : q * N < q * 2 ^ L := Nat.mul_lt_mul_of_pos_left hNL hq0
    omega
  have ht3 : Nat.Coprime t 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have hq3 : 3 ∣ q := dvd_pow_self 3 (by omega)
    have : 3 ∣ 1 + t * 2 ^ L := hqN ▸ dvd_mul_of_dvd_left hq3 N
    have : 3 ∣ t * 2 ^ L := dvd_mul_of_dvd_left h3 _
    omega
  have hodd : N % 2 = 1 := by
    have h1 : 3 ^ a * N % 2 = 1 := by
      have := Nat.mod_mod_of_dvd (3 ^ a * N) (dvd_pow_self 2 (by omega : L ≠ 0))
      rw [hN] at this; omega
    rw [Nat.mul_mod, Nat.pow_mod] at h1
    norm_num at h1
    exact h1
  refine ⟨t, htq, ht3, fun i hi => ?_⟩
  have := bit_eq_digit q N t L i hq0 htq hqN hodd hi
  simpa [q] using this

open Classical in
/-- **Counts in one period.**  Over one period `2 · 3^(a-1)` of `t / 3^a` (`t` prime to `3`), the
number `k` of starts of a binary word `w` satisfies `2 · 3^(a-1) ≤ 2^|w| (k + 6)` and
`2^|w| k ≤ 2 (3^(a-1) + 4 · 2^|w|)`. -/
theorem counts_in_period (a t : ℕ) (ha : 1 ≤ a) (ht : Nat.Coprime t 3) (w : List ℕ)
    (hw : ∀ d ∈ w, d < 2) :
    2 * 3 ^ (a - 1) ≤ 2 ^ w.length *
        (((range (2 * 3 ^ (a - 1))).filter fun v => OccursAt 2 ((t : ℝ) / 3 ^ a) w v).card + 6) ∧
    2 ^ w.length * ((range (2 * 3 ^ (a - 1))).filter fun v =>
        OccursAt 2 ((t : ℝ) / 3 ^ a) w v).card ≤ 2 * (3 ^ (a - 1) + 4 * 2 ^ w.length) := by
  set G := 3 ^ (a - 1)
  have hG : 0 < G := by positivity
  have hq3 : (3 : ℝ) ^ a = (G : ℝ) * 3 := by
    have : 3 ^ a = G * 3 := by rw [← pow_succ, Nat.sub_add_cancel ha]
    exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := grid_block ((t : ℝ) / 3 ^ a) 0 2 G 3 t (1 * (2 * G)) hG (by norm_num)
    (fun u i hi => inv_grid a t ha ht u i hi)
    (fun v _ => ⟨0, le_rfl, by positivity, by rw [hq3]; push_cast; ring⟩) w hw 1 le_rfl
  simp only [one_mul, zero_add] at hlo hhi
  exact ⟨by linarith, by linarith⟩

end NormalNumbers.SqrtTwoRoutes.InvWords
