/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeCert
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge
import NormalNumbers.SqrtTwoRoutes.PowThreeCeilingData
import NormalNumbers.SqrtTwoRoutes.PowThreeFloor

/-!
# Twelve powers of three force `00011`: the explicit ceiling `M(00011) = 11`

Read `docs/sqrt-two-routes/windowed-blocks.md` ("One power of three").

`FurstenbergWord.exists_bound` gives, for each binary word `W`, an ineffective bound `M(W)` such
that every irrational `x` has one `m ≤ M(W)` with `W` in `3^m x` arbitrarily late.  For
`W = 00011` this file identifies the least such bound.

* `forced_eleven`: every irrational `x` has one `m ≤ 11` with `00011` in `3^m x` at arbitrarily
  late positions.
* `ceiling_00011`: `11` is optimal; with `PowThreeFloor.not_forced_ten`, `m ≤ 10` fails.

Proof.  Suppose every `3^j x`, `j ≤ 11`, shows `00011` only finitely often; past some `N₀` no
level-`j` cell `cellQ (32 · 3^j) x n` has code `3` (`PowThreeBridge.occurs_of_code`).  Level `0`:
the cell lies in `L0`.  Level `m ≥ 1`: the level-`m` cell divided by `3` is the level-`(m − 1)`
cell (`cellQ_div_three`), so it is eventually a candidate of the certificate; the cell sequence
follows the doubling edges (`cellQ_step`); by `PowThreeCert.level_sound` it either ends in
`Lm` or becomes deterministic, and a deterministic cell sequence is eventually periodic
(`eventually_periodic_of_det`), which forces `x` rational (`not_irrational_of_cell_periodic`).
So the cell ends in `Lm`.  `L11` is empty: contradiction.  The certificate data is checked by
`decide +kernel` in `PowThreeCeilingData.lean`.

Scope.  A statement about the finite family `{3^j : j ≤ 11}` and every irrational `x`.  It says
nothing about `√2` beyond being an instance, and nothing about other words.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeCeiling

open NormalNumbers PowThreeChecker PowThreeCert PowThreeBridge PowThreeCeilingData

/-- One layer: the certified level-`(m + 1)` retained set eventually captures the cell. -/
theorem lift {m wd nP Lp wP R wR E wE C wC Lc wLc nC : ℕ}
    (hok : levelOK (32 * 3 ^ (m + 1)) wd nP Lp wP R wR E wE C wC Lc wLc nC = true)
    {x : ℝ} (hx : Irrational x) {N₀ : ℕ}
    (hav : ∀ n ≥ N₀, cellQ (32 * 3 ^ (m + 1)) x n % 32 ≠ wd)
    (hprev : ∃ N, ∀ n ≥ N, ∃ i < nP, getP Lp wP i = cellQ (32 * 3 ^ m) x n) :
    ∃ N, ∀ n ≥ N, ∃ i < nC, getP Lc wLc i = cellQ (32 * 3 ^ (m + 1)) x n := by
  obtain ⟨N₁, hN₁⟩ := hprev
  have hQ : 0 < 32 * 3 ^ (m + 1) := by positivity
  have h3 : 32 * 3 ^ (m + 1) = 3 * (32 * 3 ^ m) := by ring
  have hdiv : ∀ n, cellQ (32 * 3 ^ (m + 1)) x n / 3 = cellQ (32 * 3 ^ m) x n := fun n => by
    rw [h3]; exact cellQ_div_three _ x n
  rcases level_sound hok (fun n => cellQ (32 * 3 ^ (m + 1)) x n) (max N₀ N₁)
      (fun n _ => cellQ_step hQ x n)
      (fun n hn => hav n (le_of_max_le_left hn))
      (fun n hn => by
        obtain ⟨i, hi, he⟩ := hN₁ n (le_of_max_le_right hn)
        exact ⟨i, hi, by rw [he, hdiv]⟩) with h | h
  · exact h
  · exfalso
    obtain ⟨N', hdet⟩ := h
    obtain ⟨a, p, hp, hper⟩ := eventually_periodic_of_det (fun n _ => cellQ_lt hQ x n) hdet
    have h4 : 4 ≤ 32 * 3 ^ (m + 1) := by
      have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact not_irrational_of_cell_periodic h4 hp hper hx

/-- Level `0`: every five-bit cell other than `3` is in `L0`. -/
theorem L0_complete : ∀ v < 32, v ≠ 3 → ∃ i < L0n, getP L0 L0W i = v := by
  decide +kernel

/-- **Twelve powers of three force `00011`.**  For every irrational `x` there is one `m ≤ 11`
such that `00011` occurs in the binary expansion of `3^m x` at arbitrarily late positions. -/
theorem forced_eleven (x : ℝ) (hx : Irrational x) :
    ∃ m ≤ 11, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [0, 0, 0, 1, 1] n := by
  by_contra hcon
  push Not at hcon
  choose! Nf hNf using hcon
  set N₀ := (Finset.range 12).sup Nf
  have hav : ∀ j ≤ 11, ∀ n ≥ N₀, cellQ (32 * 3 ^ j) x n % 32 ≠ 3 := by
    intro j hj n hn hc
    have hle : Nf j ≤ N₀ := Finset.le_sup (f := Nf) (Finset.mem_range.2 (by omega))
    exact hNf j hj n (le_trans hle hn)
      (occurs_of_code (b0 := 0) (b1 := 0) (b2 := 0) (b3 := 1) (b4 := 1) (by omega) (by simpa using hc))
  have h0 : ∃ N, ∀ n ≥ N, ∃ i < L0n, getP L0 L0W i = cellQ (32 * 3 ^ 0) x n :=
    ⟨N₀, fun n hn => L0_complete _ (by simpa using cellQ_lt (by norm_num : 0 < 32 * 3 ^ 0) x n)
      (hav 0 (by norm_num) n hn ∘ fun h => by rw [h])⟩
  have h1 := lift (m := 0) ok1 hx (hav 1 (by norm_num)) h0
  have h2 := lift (m := 1) ok2 hx (hav 2 (by norm_num)) h1
  have h3 := lift (m := 2) ok3 hx (hav 3 (by norm_num)) h2
  have h4 := lift (m := 3) ok4 hx (hav 4 (by norm_num)) h3
  have h5 := lift (m := 4) ok5 hx (hav 5 (by norm_num)) h4
  have h6 := lift (m := 5) ok6 hx (hav 6 (by norm_num)) h5
  have h7 := lift (m := 6) ok7 hx (hav 7 (by norm_num)) h6
  have h8 := lift (m := 7) ok8 hx (hav 8 (by norm_num)) h7
  have h9 := lift (m := 8) ok9 hx (hav 9 (by norm_num)) h8
  have h10 := lift (m := 9) ok10 hx (hav 10 (by norm_num)) h9
  have h11 := lift (m := 10) ok11 hx (hav 11 (by norm_num)) h10
  obtain ⟨N, hN⟩ := h11
  obtain ⟨i, hi, -⟩ := hN N le_rfl
  exact absurd hi (by simp [L11n])

/-- **The explicit ceiling is `11`**: twelve powers of three force `00011` on every irrational,
eleven do not. -/
theorem ceiling_00011 :
    (∀ x : ℝ, Irrational x → ∃ m ≤ 11, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) [0, 0, 0, 1, 1] n) ∧
    ¬ ∀ x : ℝ, Irrational x → ∃ m ≤ 10, ∀ N, ∃ n ≥ N,
      OccursAt 2 ((3 : ℝ) ^ m * x) [0, 0, 0, 1, 1] n :=
  ⟨forced_eleven, PowThreeFloor.not_forced_ten⟩

/-- **`√2` instance**: one `m ≤ 11` carries `00011` in `3^m √2` arbitrarily late. -/
theorem sqrtTwo_forced_eleven :
    ∃ m ≤ 11, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * Real.sqrt 2) [0, 0, 0, 1, 1] n :=
  forced_eleven _ irrational_sqrt_two

end NormalNumbers.SqrtTwoRoutes.PowThreeCeiling
