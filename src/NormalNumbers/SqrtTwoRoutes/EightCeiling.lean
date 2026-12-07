/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightCeilingData
import NormalNumbers.SqrtTwoRoutes.EightCert
import NormalNumbers.SqrtTwoRoutes.EightBridge
import NormalNumbers.SqrtTwoRoutes.EightFloor

/-!
# The all-eight odd ceiling is exactly `101`

* `eight_forced_101`: every irrational `x` has **one** odd `m ≤ 101` such that all eight binary
  triples occur arbitrarily late in the binary expansion of `m x`.
* `EightFloor.not_eight_forced_99`: `101` cannot be lowered to `99`, not even for "occurs once".
* `ceiling_eight` pairs the two; `sqrtTwo_eight` is the instance `x = √2`.

**Proof of the upper bound.**  Cut `[0, 1)` into `Q = 2^18` cells and follow `x` under doubling.
The certificate `EightCeilingData` (kernel-checked chunk by chunk) gives each cell either an odd
witness `m ≤ 101` whose image of the cell lies in `13`-bit cylinders containing the four critical
triples `000`, `111`, `010`, `101`, or a rank on the kept doubling graph that forbids branching
cycles.  By `EightCert.cover_sound`, an irrational orbit meets removed cells arbitrarily late; by
pigeonhole one witness value `m` recurs; by `EightBridge.good_window` and `crit_of_window` the four
critical triples then recur in `m x`, and `EightBridge.all_of_crit` gives all eight.

**Weight.**  An exact value of a finite-menu forcing constant, valid for every irrational number.
Nothing here is specific to `√2`, and it says nothing about the digits of `√2` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightCeiling

open NormalNumbers TwoFrequency PowThreeBridge EightChecker EightCeilingData EightBridge Filter

/-- Every chunk passes. -/
theorem all_chunks : ∀ c < 256, chunkOK (2 ^ 18) 13 G 101 Wd wW Rd wR c = true := by
  intro c hc
  have key : ∀ b < 16, (List.range 16).all
      (fun k => chunkOK (2 ^ 18) 13 G 101 Wd wW Rd wR (16 * b + k)) = true := by
    intro b hb
    interval_cases b
    exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15]
  have h := key (c / 16) (by omega)
  rw [List.all_eq_true] at h
  have := h (c % 16) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod] at this

/-- Every cell passes. -/
theorem all_cells : ∀ i < 2 ^ 18, cellOK (2 ^ 18) 13 G 101 Wd wW Rd wR i = true :=
  EightCert.cellOK_of_chunks (nc := 256) (by norm_num) all_chunks

/-- The mask below `2^13`, checked word by word. -/
theorem G_spec_lt : (List.range 8192).all (fun j => !G.testBit j || crit4 13 j) = true := by
  decide +kernel

/-- `G` has no set bits at positions `≥ 8192`. -/
theorem G_hi : G >>> 8192 = 0 := by decide +kernel

/-- **Every good word contains the four critical triples.** -/
theorem G_spec (j : ℕ) (h : G.testBit j = true) : crit4 13 j = true := by
  by_cases hj : j < 8192
  · have := List.all_eq_true.1 G_spec_lt j (List.mem_range.2 hj)
    simpa [h] using this
  · exfalso
    have : G.testBit j = false := by
      obtain ⟨k, rfl⟩ : ∃ k, j = 8192 + k := ⟨j - 8192, by omega⟩
      rw [← Nat.testBit_shiftRight, G_hi, Nat.zero_testBit]
    rw [this] at h
    exact Bool.noConfusion h

/-- **The all-eight odd ceiling, upper half**: every irrational `x` has one odd `m ≤ 101` with
all eight binary triples arbitrarily late in `m x`. -/
theorem eight_forced_101 (x : ℝ) (hx : Irrational x) :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∀ N, ∃ n ≥ N, OccursAt 2 ((m : ℝ) * x) T n := by
  classical
  have hQ : (0 : ℕ) < 2 ^ 18 := by norm_num
  set c : ℕ → ℕ := fun n => cellQ (2 ^ 18) x n
  have hlate := EightCert.cover_sound all_cells c (fun n => cellQ_lt hQ x n)
    (fun n => cellQ_step hQ x n)
  have hrem : ∀ N, ∃ n ≥ N, getC Wd wW (c n) ≠ 0 := by
    rcases hlate with h | ⟨a, p, hp, hper⟩
    · exact h
    · exact absurd hx (not_irrational_of_cell_periodic (by norm_num) hp hper)
  -- pigeonhole over the witness value
  have hpig : ∃ m ∈ Finset.range 102, ∃ᶠ n in atTop, getC Wd wW (c n) ≠ 0 ∧
      getC Wd wW (c n) = m := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ m ∈ Finset.range 102,
        ¬ (getC Wd wW (c n) ≠ 0 ∧ getC Wd wW (c n) = m) :=
      (eventually_all_finset _).2 fun m hm =>
        (hno m hm).mono fun _ h hc => h hc.1 hc.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hne⟩ := hrem N
    have hsp := EightCert.removed_spec (all_cells (c n) (cellQ_lt hQ x n)) hne
    exact hN n hn _ (Finset.mem_range.2 (by omega)) ⟨hne, rfl⟩
  obtain ⟨m, -, hfreq⟩ := hpig
  obtain ⟨n₀, -, hne₀, hm₀⟩ := (frequently_atTop.1 hfreq) 0
  obtain ⟨hodd, hcap, -⟩ := EightCert.removed_spec (all_cells (c n₀) (cellQ_lt hQ x n₀)) hne₀
  rw [hm₀] at hodd hcap
  refine ⟨m, Nat.odd_iff.2 hodd, hcap, ?_⟩
  apply all_of_crit
  intro t ht N
  obtain ⟨n, hn, hne, hmn⟩ := (frequently_atTop.1 hfreq) N
  obtain ⟨-, -, hcov⟩ := EightCert.removed_spec (all_cells (c n) (cellQ_lt hQ x n)) hne
  rw [hmn] at hcov
  have hgood := good_window hx hQ (by omega) hcov rfl
  obtain ⟨k, -, hocc⟩ := crit_of_window (G_spec _ hgood) t ht
  exact ⟨n + k, by omega, hocc⟩

/-- **The all-eight odd ceiling is exactly `101`.** -/
theorem ceiling_eight :
    (∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ T : List ℕ, T.length = 3 →
      (∀ d ∈ T, d < 2) → ∀ N, ∃ n ≥ N, OccursAt 2 ((m : ℝ) * x) T n) ∧
    ¬ ∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 99 ∧
      ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) → ∃ n, OccursAt 2 ((m : ℝ) * x) T n :=
  ⟨eight_forced_101, EightFloor.not_eight_forced_99⟩

/-- The instance `x = √2` (a corollary of the universal statement, not a fact about `√2`). -/
theorem sqrtTwo_eight :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∀ N, ∃ n ≥ N, OccursAt 2 ((m : ℝ) * Real.sqrt 2) T n :=
  eight_forced_101 _ irrational_sqrt_two

end NormalNumbers.SqrtTwoRoutes.EightCeiling
