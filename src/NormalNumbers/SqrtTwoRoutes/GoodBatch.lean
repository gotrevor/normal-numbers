/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoarseGrid

/-!
# A good batch of switches gives a normalized net (four-run design, piece 5)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `approx_good`: at a GOOD real `x` (every `1 ≤ q ≤ Q` has `|q x - j| ≥ β` for all integers `j`)
  every target is met within `1/(2(Q+1))` by an integer multiple `d x`, `|d| ≤ Q (1/β + 1)`.
  The bound does not depend on the position.
* `net_of_grid`: an address grid `A / 2^L` realized within `ε'` is a `(2^-L + ε')`-net.
* `good_batch`: if the normalized rotations `P 2^(N+1+tG) / σ` are good for all `t < L`, legal
  switch pairs of width `2K < G` at the FIXED offsets `t G` give labels below `2^(L G)` whose
  normalized phases `P 2^(N+1) G_S / σ` form a `(2^-L + L/(2(Q+1)))`-net of the circle.

**POSITIVE (kernel), elementary, any phase denominator `σ`** (`σ = √2` for `1/√2`).
Combined with `CoarseGrid.lift`,
a good batch finishes the cover.  Scope: the good branch only; bad positions are separate.
-/

namespace NormalNumbers.SqrtTwoRoutes.GoodBatch

open Finset FibCover LegalPrefixDifferences ModGrid

variable {σ : ℝ}

/-- **Bounded multipliers at a good position.** -/
theorem approx_good (x : ℝ) (Q : ℕ) (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (hgood : ∀ q : ℤ, 1 ≤ q → q ≤ Q → ∀ j : ℤ, β ≤ |q * x - j|) (c : ℝ) :
    ∃ d k : ℤ, |(d : ℝ)| ≤ Q * (1 / β + 1) ∧ |(d : ℝ) * x - c - k| ≤ 1 / (2 * (Q + 1)) := by
  obtain ⟨j, q, hq, hqQ, hr⟩ := Real.exists_int_int_abs_mul_sub_le x hQ
  set r : ℝ := (q : ℝ) * x - j with hrdef
  have hrβ : β ≤ |r| := hgood q hq hqQ j
  have hrpos : 0 < |r| := lt_of_lt_of_le hβ hrβ
  have hr0 : r ≠ 0 := abs_pos.mp hrpos
  set f : ℝ := Int.fract c with hfdef
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  set s : ℤ := round (f / r)
  have hround : |(s : ℝ) - f / r| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (f / r)
  have hfr : |f / r| ≤ 1 / β := by
    rw [abs_div, abs_of_nonneg hf0, div_le_div_iff₀ hrpos hβ]; nlinarith
  have hs : |(s : ℝ)| ≤ 1 / β + 1 := by
    have := abs_sub_abs_le_abs_sub (s : ℝ) (f / r); linarith
  refine ⟨s * q, s * j - ⌊c⌋, ?_, ?_⟩
  · have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    push_cast
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)]
    have : (0 : ℝ) ≤ 1 / β + 1 := by positivity
    calc |(s : ℝ)| * q ≤ (1 / β + 1) * q := by gcongr
      _ ≤ (1 / β + 1) * Q := by gcongr
      _ = Q * (1 / β + 1) := by ring
  · have key : ((s * q : ℤ) : ℝ) * x - c - ((s * j - ⌊c⌋ : ℤ) : ℝ) = r * ((s : ℝ) - f / r) := by
      rw [mul_sub, mul_div_cancel₀ _ hr0, hfdef, ← Int.self_sub_floor, hrdef]; push_cast; ring
    rw [key, abs_mul]
    calc |r| * |(s : ℝ) - f / r| ≤ |r| * (1 / 2) := by gcongr
      _ ≤ 1 / (Q + 1) * (1 / 2) := by gcongr
      _ = 1 / (2 * (Q + 1)) := by field_simp

/-- **A realized address grid is a net.** -/
theorem net_of_grid {ι : Type*} (φ : ι → ℝ) (φ0 : ℝ) (L : ℕ) {ε' : ℝ}
    (hgrid : ∀ A : ℕ, A < 2 ^ L → ∃ i, ∃ K : ℤ, |φ i - φ0 - A / 2 ^ L - K| ≤ ε') (y : ℝ) :
    ∃ i, ∃ k : ℤ, |φ i - y - k| ≤ (1 / 2) ^ L + ε' := by
  set M : ℕ := 2 ^ L
  have hM : (0 : ℤ) < M := by positivity
  have hMr : (0 : ℝ) < M := by positivity
  set A' : ℤ := ⌊(y - φ0) * M⌋
  set A : ℤ := A' % M
  have hA0 : 0 ≤ A := Int.emod_nonneg _ hM.ne'
  have hAL : A < M := Int.emod_lt_of_pos _ hM
  have hAdec : A' = A + M * (A' / M) := by
    have := Int.emod_add_mul_ediv A' M; linarith
  obtain ⟨i, K, hK⟩ := hgrid A.toNat (by omega)
  have hAt : ((A.toNat : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hA0
  have hcast : ((2 : ℝ) ^ L) = (M : ℝ) := by simp [M]
  rw [hAt, hcast, abs_le] at hK
  refine ⟨i, K - A' / M, ?_⟩
  have hfl1 : (A' : ℝ) ≤ (y - φ0) * M := Int.floor_le _
  have hfl2 : (y - φ0) * M < A' + 1 := Int.lt_floor_add_one _
  have hAr : (A' : ℝ) = A + M * ((A' / M : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hAdec; push_cast at this ⊢; exact this
  have hsplit : (A : ℝ) / M = A' / M - ((A' / M : ℤ) : ℝ) := by
    rw [hAr]; field_simp; ring
  have e1 : (A' : ℝ) / M ≤ y - φ0 := by rw [div_le_iff₀ hMr]; exact hfl1
  have e2 : y - φ0 - 1 / M < (A' : ℝ) / M := by
    have : y - φ0 < ((A' : ℝ) + 1) / M := by rw [lt_div_iff₀ hMr]; linarith
    rw [add_div] at this; linarith
  have hinv : (1 : ℝ) / M = (1 / 2) ^ L := by simp [M]
  rw [abs_le]; push_cast
  constructor <;> nlinarith

/-- **A good batch.**  Good normalized rotations at the fixed offsets give a normalized net. -/
theorem good_batch {P N L G K Q : ℕ} (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (hK : (Q : ℝ) * (1 / β + 1) ≤ 2 * mask K) (hKG : 2 * K + 1 ≤ G)
    (hgood : ∀ t < L, ∀ q : ℤ, 1 ≤ q → q ≤ Q → ∀ j : ℤ,
      β ≤ |q * ((P : ℝ) * (2 ^ (N + 1 + t * G) / σ)) - j|) :
    ∃ Gf : Finset ℕ → ℕ, (∀ S, Fib (Gf S) ∧ Gf S < 2 ^ (L * G)) ∧
      ∀ y : ℝ, ∃ S, ∃ k : ℤ, |(P : ℝ) * ((2 ^ (N + 1) * Gf S : ℕ) / σ) - y - k| ≤
        (1 / 2) ^ L + L * (1 / (2 * (Q + 1))) := by
  set ξ : ℝ := (P : ℝ) * (2 ^ (N + 1) / σ) with hξ
  have hx : ∀ t, (P : ℝ) * (2 ^ (N + 1 + t * G) / σ) = 2 ^ (t * G) * ξ := by
    intro t; rw [hξ, pow_add]; ring
  have hstep : ∀ t, ∃ d k : ℤ, (t < L → |(d : ℝ)| ≤ Q * (1 / β + 1) ∧
      |(d : ℝ) * (2 ^ (t * G) * ξ) - 2 ^ t / 2 ^ L - k| ≤ 1 / (2 * (Q + 1))) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨d, k, h1, h2⟩ := approx_good _ Q hQ hβ (by
        intro q hq hqQ j; have := hgood t ht q hq hqQ j; rwa [hx] at this) ((2 : ℝ) ^ t / 2 ^ L)
      exact ⟨d, k, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose d kk hdk using hstep
  have hpair : ∀ t, ∃ a b : ℕ, (t < L → a < 4 ^ K ∧ b < 4 ^ K ∧ Fib a ∧ Fib b ∧
      (a : ℤ) - b = d t) := by
    intro t
    by_cases ht : t < L
    · have hb : |d t| ≤ 2 * (mask K : ℤ) := by
        have h1 := (hdk t ht).1
        have : ((|d t| : ℤ) : ℝ) ≤ 2 * (mask K : ℝ) := by
          rw [Int.cast_abs]; linarith
        exact_mod_cast this
      obtain ⟨a, b, ha, hb', hfa, hfb, hab⟩ := (difference_iff K (d t)).mpr hb
      exact ⟨a, b, fun _ => ⟨ha, hb', hfa, hfb, hab⟩⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose a b hab using hpair
  set u : ℕ → ℕ := fun t => t * G
  refine ⟨fun S => SwitchGrid.val a b u L S, fun S => ?_, fun y => ?_⟩
  · have h4 : (4 : ℕ) ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
    obtain ⟨hf, hlt⟩ := ModGrid.place (fun t => if t ∈ S then a t else b t) u (fun _ => 2 * K) L
      (fun t ht => by
        obtain ⟨h1, h2, h3, h4', -⟩ := hab t ht
        split_ifs <;> exact ⟨by assumption, by omega⟩)
      (fun t _ => by simp only [u]; nlinarith)
    refine ⟨hf, ?_⟩
    have hu : u L = L * G := rfl
    rw [hu] at hlt
    have : SwitchGrid.val a b u L S = ModGrid.placed (fun t => if t ∈ S then a t else b t) u L :=
      rfl
    show SwitchGrid.val a b u L S < 2 ^ (L * G)
    rw [this]; omega
  · have hph : ∀ t < L, |(((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - 2 ^ t / 2 ^ L - kk t| ≤
        1 / (2 * (Q + 1)) := by
      intro t ht
      have h := (hdk t ht).2
      rw [(hab t ht).2.2.2.2]
      simp only [u]; convert h using 2; ring
    have hgrid := fun A hA => SwitchGrid.grid_of (ξ := ξ) a b u L kk hph (by positivity) A hA
    obtain ⟨S, k, hk⟩ := net_of_grid (fun S => (SwitchGrid.val a b u L S : ℝ) * ξ)
      ((SwitchGrid.val a b u L ∅ : ℝ) * ξ) L (fun A hA => by
        obtain ⟨S, -, K', hK'⟩ := hgrid A hA; exact ⟨S, K', hK'⟩) y
    refine ⟨S, k, ?_⟩
    have : (P : ℝ) * ((2 ^ (N + 1) * SwitchGrid.val a b u L S : ℕ) / σ) =
        (SwitchGrid.val a b u L S : ℝ) * ξ := by
      rw [hξ]; push_cast; ring
    rw [this]; exact hk

end NormalNumbers.SqrtTwoRoutes.GoodBatch
