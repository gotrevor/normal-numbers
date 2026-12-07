/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GridTranslates

/-!
# Grid translates: almost every member has a fixed word with positive upper frequency

A strengthening of `GridTranslates`.  Let `W` be a binary word of
length `L ≥ 1`, `t ≥ 1`, `k = tL`, `Q = 2^k − 1` and `E = (2^L − 1)^t`.  Cut the expansion of a
translate `x + j/Q` into tiles of `k` bits starting at `rk`, each with `t` aligned slots.

* `card_grid_codes_le`: the grid injection at one start `N`.  Translates whose `k`-bit code at
  `N` lies in `A` number at most `|A|`.
* `card_tile_fail_le`: for every tile `r`, at most `E` translates have `W` at none of its
  aligned slots.
* `tiles_le_occ`: successful tiles give distinct occurrences, so the number of successful tiles
  among the first `R` is at most the number of occurrences starting before `Rk`.
* **`upper_freq_grid`**: call `j` *bad* when, from some `R₀` on, `64 · (occurrences of W before
  Rk) < R`.  Then `63 · #bad ≤ 64 E`.  Every other translate has arbitrarily large `R` with at
  least `R/64` occurrences before `Rk`, an upper density at least `1/(64k)`.  Proof: take one `R`
  past every bad cutoff.  Each bad stream misses more than `63R/64` tiles, and all streams together
  miss at most `R E` tiles.
* **`upper_freq_word_grid`**: on the grid of `word_grid` (`a = 2^L`, `Q = a^(a r) − 1`),
  `63 · 2^r · #bad ≤ 64 Q`.  At `r = 10` at most `Q/1008` translates are bad.

* **`winners_of_grid`**: for every binary word `W` and `s ≥ 1`, at least `2^s − 1` of the
  `2^(|W|+s) − 1` translates contain `W` infinitely often.  At `s = 1`, one member of an explicit
  family of `2^(|W|+1) − 1` numbers is a winner.  Only avoidance at one offset is used: a code
  whose top `|W|` bits spell `W` rules out `2^s` codes.  The grid size bounds the index `j` of
  a rational translate; the Furstenberg menu bound `M(W)` concerns a different operation,
  multiplication by `3^m`.
* `sqrt_two_seven_eleven`: at least two of the seven numbers `√2 + j/7` contain `11` i.o.

**Weight: a positive set theorem, strictly stronger than `GridTranslates` for the bad count, and
no member selected.**  The density `1/(64k)` is tiny.  It is an upper frequency along a
subsequence of prefix lengths, not a lower frequency on every long prefix, and it says nothing
about `j = 0` (`√2` itself).
-/

namespace NormalNumbers.SqrtTwoRoutes.GridFrequency

open NormalNumbers NormalNumbers.SqrtTwoRoutes.MenuCount NormalNumbers.SqrtTwoRoutes.MenuCoverWord
open NormalNumbers.SqrtTwoRoutes.GridTranslates
open scoped Classical

/-- Occurrences of `W` in `z` starting before `M`. -/
noncomputable def occCount (z : ℝ) (W : List ℕ) (M : ℕ) : ℕ :=
  ((Finset.range M).filter fun n => OccursAt 2 z W n).card

/-- **The grid injection at one start.** -/
theorem card_grid_codes_le (x : ℝ) (k Q : ℕ) (hk : 1 ≤ k) (hQ : Q + 1 = 2 ^ k) (N : ℕ)
    (T : Finset ℕ) (hT : T ⊆ Finset.range Q) (A : Finset ℤ)
    (h : ∀ j ∈ T, code k ((2 : ℝ) ^ N * (x + j / Q)) ∈ A) : T.card ≤ A.card :=
  Finset.card_le_card_of_injOn (fun j : ℕ => code k ((2 : ℝ) ^ N * (x + j / Q))) h
    fun _ hi _ hj hij => code_injective_grid x k N Q hk hQ
      (Finset.mem_range.mp (hT hi)) (Finset.mem_range.mp (hT hj)) hij

/-- **One tile: at most `(2^L − 1)^t` translates miss `W` at all its aligned slots.** -/
theorem card_tile_fail_le (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (hL : 1 ≤ W.length)
    (t Q : ℕ) (ht : 1 ≤ t) (hQ : Q + 1 = 2 ^ (t * W.length)) (r : ℕ) :
    ((Finset.range Q).filter fun j : ℕ =>
      ¬ ∃ i < t, OccursAt 2 (x + j / Q) W (r * (t * W.length) + i * W.length)).card ≤
      (2 ^ W.length - 1) ^ t := by
  set L := W.length
  set v : ℤ := (blockNatVal 2 W : ℤ)
  have hv : v ∈ Finset.Ico (0 : ℤ) (2 ^ L) := by
    refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
    have := blockNatVal_lt 2 W hW
    simp only [v, L]
    exact_mod_cast this
  refine (card_grid_codes_le x (t * L) Q (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))) hQ (r * (t * L)) _ (Finset.filter_subset _ _)
    (avoidBlocks L v t) fun j hj => ?_).trans (card_avoidBlocks L v hv t)
  have hno := (Finset.mem_filter.mp hj).2
  refine code_mem_avoidBlocks L v t _ fun i hi hc => hno ⟨i, hi, ?_⟩
  rw [occursAt_iff_code _ W hW]
  rw [show (2 : ℝ) ^ (r * (t * L) + i * L) * (x + j / Q) =
      2 ^ (i * L) * (2 ^ (r * (t * L)) * (x + j / Q)) by rw [pow_add]; ring]
  exact hc

/-- **Successful tiles give distinct occurrences.** -/
theorem tiles_le_occ (z : ℝ) (W : List ℕ) (hL : 1 ≤ W.length) (t R : ℕ) :
    ((Finset.range R).filter fun r =>
      ∃ i < t, OccursAt 2 z W (r * (t * W.length) + i * W.length)).card ≤
      occCount z W (R * (t * W.length)) := by
  set L := W.length
  set K := t * L
  set S := (Finset.range R).filter fun r => ∃ i < t, OccursAt 2 z W (r * K + i * L)
  have hS : ∀ r ∈ S, ∃ i < t, OccursAt 2 z W (r * K + i * L) := fun r hr =>
    (Finset.mem_filter.mp hr).2
  choose! I hI hocc using hS
  have hlt : ∀ r ∈ S, I r * L < K := fun r hr =>
    Nat.mul_lt_mul_of_pos_right (hI r hr) (by omega)
  have hdiv : ∀ r ∈ S, (I r * L + r * K) / K = r := fun r hr => by
    have hK : 0 < K := by have := hlt r hr; omega
    rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (hlt r hr), zero_add]
  refine Finset.card_le_card_of_injOn (fun r => I r * L + r * K) (fun r hr => ?_) ?_
  · have hrR := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · show I r * L + r * K < R * K
      have h1 := hlt r hr
      have h2 : (r + 1) * K ≤ R * K := Nat.mul_le_mul_right _ hrR
      rw [add_mul, one_mul] at h2
      omega
    · show OccursAt 2 z W (I r * L + r * K)
      rw [add_comm]; exact hocc r hr
  · intro a ha b hb hab
    have := hdiv a ha
    rw [show I a * L + a * K = I b * L + b * K from hab, hdiv b hb] at this
    exact this.symm

/-- **Positive upper frequency for almost every grid translate.**  The bad translates (fewer
than `R/64` occurrences before `Rk` for every large `R`) number at most `64 E / 63`. -/
theorem upper_freq_grid (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (hL : 1 ≤ W.length)
    (t Q : ℕ) (ht : 1 ≤ t) (hQ : Q + 1 = 2 ^ (t * W.length)) :
    63 * ((Finset.range Q).filter fun j : ℕ => ∃ R₀, ∀ R ≥ R₀,
      64 * occCount (x + j / Q) W (R * (t * W.length)) < R).card ≤
      64 * (2 ^ W.length - 1) ^ t := by
  set L := W.length
  set K := t * L
  set E := (2 ^ L - 1) ^ t
  set S := (Finset.range Q).filter fun j : ℕ => ∃ R₀, ∀ R ≥ R₀,
    64 * occCount (x + j / Q) W (R * K) < R
  have hS : ∀ j ∈ S, ∃ R₀, ∀ R ≥ R₀, 64 * occCount (x + j / Q) W (R * K) < R :=
    fun j hj => (Finset.mem_filter.mp hj).2
  choose! R₀ hR₀ using hS
  set R := S.sup R₀ + 1
  have hRpos : 0 < R := Nat.succ_pos _
  -- the tile-success predicate
  set P : ℕ → ℕ → Prop := fun j r => ∃ i < t, OccursAt 2 (x + j / Q) W (r * K + i * L)
  set fail : ℕ → ℕ := fun j => ((Finset.range R).filter fun r => ¬ P j r).card
  -- each bad stream fails on more than `63R/64` tiles
  have hbad : ∀ j ∈ S, 63 * R ≤ 64 * fail j := by
    intro j hj
    have hocc := hR₀ j hj R (by have := Finset.le_sup (f := R₀) hj; omega)
    have hsucc : ((Finset.range R).filter (P j)).card ≤ occCount (x + j / Q) W (R * K) :=
      tiles_le_occ (x + j / Q) W hL t R
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range R) (P j)
    rw [Finset.card_range] at hsplit
    show 63 * R ≤ 64 * ((Finset.range R).filter fun r => ¬ P j r).card
    omega
  -- all streams together fail on at most `R E` tiles
  have hcount : ∑ j ∈ S, fail j ≤ R * E := by
    have hswap : ∑ j ∈ S, fail j =
        ∑ r ∈ Finset.range R, (S.filter fun j => ¬ P j r).card := by
      simp only [fail, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ r ∈ Finset.range R, (S.filter fun j => ¬ P j r).card
        ≤ ∑ r ∈ Finset.range R, E := Finset.sum_le_sum fun r _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
            (card_tile_fail_le x W hW hL t Q ht hQ r)
      _ = R * E := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum : 63 * R * S.card ≤ 64 * (R * E) := by
    calc 63 * R * S.card = ∑ j ∈ S, 63 * R := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ S, 64 * fail j := Finset.sum_le_sum hbad
      _ = 64 * ∑ j ∈ S, fail j := by rw [Finset.mul_sum]
      _ ≤ 64 * (R * E) := Nat.mul_le_mul_left _ hcount
  have : R * (63 * S.card) ≤ R * (64 * E) := by
    calc R * (63 * S.card) = 63 * R * S.card := by ring
      _ ≤ 64 * (R * E) := hsum
      _ = R * (64 * E) := by ring
  exact Nat.le_of_mul_le_mul_left this hRpos

/-- **On the `word_grid` grid: at most `64 Q / (63 · 2^r)` bad translates.** -/
theorem upper_freq_word_grid (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (hL : 1 ≤ W.length)
    (r : ℕ) (hr : 0 < r) :
    let a := 2 ^ W.length
    let Q := a ^ (a * r) - 1
    63 * 2 ^ r * ((Finset.range Q).filter fun j : ℕ => ∃ R₀, ∀ R ≥ R₀,
      64 * occCount (x + j / Q) W (R * ((a * r) * W.length)) < R).card ≤ 64 * Q := by
  dsimp only
  set a := 2 ^ W.length
  set Q := a ^ (a * r) - 1
  have ha : 2 ≤ a :=
    Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self _ (by omega : W.length ≠ 0))
  have hq : Q + 1 = 2 ^ ((a * r) * W.length) := by
    simp only [Q, a]
    rw [← pow_mul]
    have hp := pow_pos (by decide : 0 < 2) (W.length * (2 ^ W.length * r))
    rw [Nat.sub_add_cancel (by omega), Nat.mul_comm W.length]
  have hmain := upper_freq_grid x W hW hL (a * r) Q (Nat.mul_pos (by omega) hr) hq
  have hpow : (2 * (a - 1) ^ a) ^ r < (a ^ a) ^ r :=
    Nat.pow_lt_pow_left (doubling_bound a ha) (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hE : 2 ^ r * (a - 1) ^ (a * r) ≤ Q := by simp only [Q]; omega
  calc 63 * 2 ^ r * _ = 2 ^ r * (63 * _) := by ring
    _ ≤ 2 ^ r * (64 * (a - 1) ^ (a * r)) := Nat.mul_le_mul_left _ hmain
    _ = 64 * (2 ^ r * (a - 1) ^ (a * r)) := by ring
    _ ≤ 64 * Q := Nat.mul_le_mul_left _ hE


/-! ## The smallest grid with a guaranteed winner -/

/-- The top `L` bits of a `(L + s)`-bit code are the `L`-bit code. -/
theorem code_top_eq (L s : ℕ) (z : ℝ) (v u : ℤ) (hu0 : 0 ≤ u) (hu : u < 2 ^ s)
    (h : code (L + s) z = v * 2 ^ s + u) : code L z = v := by
  have hsplit := code_add L s z
  have hb0 := code_nonneg s ((2 : ℝ) ^ L * z)
  have hb1 := code_lt s ((2 : ℝ) ^ L * z)
  have hP : (0 : ℤ) < 2 ^ s := by positivity
  set b := code s ((2 : ℝ) ^ L * z)
  set a := code L z
  have e : (a - v) * 2 ^ s = u - b := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a - v) * 2 ^ s ≤ -(2 ^ s) := by nlinarith
    linarith
  · have : 2 ^ s ≤ (a - v) * 2 ^ s := by nlinarith
    linarith

/-- **Any word `W`, any `s ≥ 1`: at least `2^s − 1` of the `2^(|W|+s) − 1` translates
`x + j/Q` contain `W` infinitely often.**  At `s = 1` one member of an explicit family of
`2^(|W|+1) − 1` numbers is a winner, for every word of length `|W|`. -/
theorem winners_of_grid (x : ℝ) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (s Q : ℕ)
    (hQ : Q + 1 = 2 ^ (W.length + s)) (hs : 1 ≤ s) :
    2 ^ s - 1 ≤ ((Finset.range Q).filter fun j : ℕ =>
      ∀ N, ∃ n ≥ N, OccursAt 2 (x + j / Q) W n).card := by
  set L := W.length
  set k := L + s
  set v : ℤ := (blockNatVal 2 W : ℤ)
  have hv0 : 0 ≤ v := by positivity
  have hvL : v < 2 ^ L := by
    have := blockNatVal_lt 2 W hW
    simp only [v, L]
    exact_mod_cast this
  set T : Finset ℤ := (Finset.Ico (0 : ℤ) (2 ^ s)).image fun u => v * 2 ^ s + u
  set A : Finset ℤ := Finset.Ico (0 : ℤ) (2 ^ k) \ T
  have hTsub : T ⊆ Finset.Ico (0 : ℤ) (2 ^ k) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hu0, hu1⟩ := Finset.mem_Ico.mp hu
    have hk : (2 : ℤ) ^ k = 2 ^ L * 2 ^ s := by rw [← pow_add]
    refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
    rw [hk]
    have hP : (0 : ℤ) < 2 ^ s := by positivity
    nlinarith
  have hTcard : T.card = 2 ^ s := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Ico,
      sub_zero]
    exact_mod_cast Int.toNat_natCast (2 ^ s)
  have hIcard : (Finset.Ico (0 : ℤ) (2 ^ k)).card = 2 ^ k := by
    rw [Int.card_Ico, sub_zero]; exact_mod_cast Int.toNat_natCast (2 ^ k)
  have hAcard : A.card = 2 ^ k - 2 ^ s := by
    rw [Finset.card_sdiff_of_subset hTsub, hIcard, hTcard]
  have hex := card_exceptional_le x k Q (by omega) hQ (fun z n => OccursAt 2 z W n) A
    (fun z N hno => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨code_nonneg _ _, code_lt _ _⟩, ?_⟩
      intro hT
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp hT
      obtain ⟨hu0, hu1⟩ := Finset.mem_Ico.mp hu
      refine hno N le_rfl ((occursAt_iff_code z W hW N).mpr ?_)
      exact code_top_eq L s _ v u hu0 hu1 hcu.symm)
  rw [hAcard] at hex
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range Q)
    (fun j : ℕ => ∀ N, ∃ n ≥ N, OccursAt 2 (x + j / Q) W n)
  rw [Finset.card_range] at hsplit
  have hsk : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **`11`: at least two of the seven numbers `√2 + j/7` contain `11` infinitely often.** -/
theorem sqrt_two_seven_eleven :
    2 ≤ ((Finset.range 7).filter fun j : ℕ =>
      ∀ N, ∃ n ≥ N, OccursAt 2 (Real.sqrt 2 + j / (7 : ℕ)) [1, 1] n).card := by
  have hex := card_exceptional_eleven_le (Real.sqrt 2) 3 7 (by norm_num) (by norm_num)
  have hfib : Nat.fib 5 = 5 := by decide
  rw [show 3 + 2 = 5 from rfl, hfib] at hex
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range 7)
    (fun j : ℕ => ∀ N, ∃ n ≥ N, OccursAt 2 (Real.sqrt 2 + j / (7 : ℕ)) [1, 1] n)
  rw [Finset.card_range] at hsplit
  omega

end NormalNumbers.SqrtTwoRoutes.GridFrequency
