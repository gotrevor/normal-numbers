/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightBlock

/-!
# Width `12` is sharp at cap `101`: no `11`-bit block forced

The width lower bound, a counterexample separate from `EightFloor`.

* `width_floor`: one irrational `x` such that for every odd `m ≤ 101` and every `n`, the `11`-bit
  block of `m x` at digits `n .. n + 10` misses some binary triple (`not_all_in_eleven`).
* `ceiling_width`: with `EightBlock.eight_block_101`, the cap `101` forces all eight triples into
  one `12`-bit block, and into no `11`-bit block.

The witness: modulus `Q = 2^22`, start cell `1091752`, two `42`-bit return blocks
`AB = 1448768219304` and `BA = 2891877230760` (`A = 01010100010101000`,
`B = 1010100001010100010101000`), with `BA` at the powers of two.  The orbit visits only `27` cells,
and at each of them every odd `m ≤ 101` maps the cell into `11`-bit cylinders that miss a triple
(`walks_ok`, one `decide +kernel`).  `teeth_width12`: the same walk at width `12` fails for
`m = 55`, as the relaxation predicts.

**Weight.**  Sharpness of the window length for one universal finite-menu constant.  Nothing about
`√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightWidth

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape PowThreeCells
  PowThreeBridge EightChecker EightBridge DiophantineControl

/-- The `w`-bit word `j` misses some binary triple. -/
def badW (w j : ℕ) : Bool :=
  (List.range 8).any fun c => (List.range (w - 2)).all fun p => (j >>> p) % 8 != c

/-- Mask of bad `w`-bit words. -/
def maskW (w : ℕ) : ℕ := ((List.range (2 ^ w)).filter (badW w)).foldl (fun G j => G ||| 2 ^ j) 0

/-- The walk of the `p`-bit block `W` returns to `j₀`, and at every visited cell the multiplier
`m` maps into bad `w`-bit cylinders only. -/
def walkOKW (Q j₀ p W w m : ℕ) : Bool :=
  walkQ Q j₀ p W p == j₀ && (List.range p).all fun r => coverOK Q w (maskW w) m (walkQ Q j₀ p W r)

/-- **The finite check** for every odd `m = 2k + 1 ≤ 101`, both blocks, width `11`. -/
theorem walks_ok : (List.range 51).all (fun k =>
    walkOKW (2 ^ 22) 1091752 42 1448768219304 11 (2 * k + 1) &&
    walkOKW (2 ^ 22) 1091752 42 2891877230760 11 (2 * k + 1)) = true := by
  decide +kernel

/-- **Teeth**: at width `12` the same walk fails for `m = 55`. -/
theorem teeth_width12 : walkOKW (2 ^ 22) 1091752 42 1448768219304 12 55 = false ∨
    walkOKW (2 ^ 22) 1091752 42 2891877230760 12 55 = false := by
  decide +kernel

/-- Mask spec: every set bit of `maskW 11` is a bad word. -/
theorem maskW_spec_lt : (List.range 2048).all
    (fun j => !(maskW 11).testBit j || badW 11 j) = true := by
  decide +kernel

theorem maskW_hi : maskW 11 >>> 2048 = 0 := by decide +kernel

theorem maskW_spec (j : ℕ) (h : (maskW 11).testBit j = true) : badW 11 j = true := by
  by_cases hj : j < 2048
  · have := List.all_eq_true.1 maskW_spec_lt j (List.mem_range.2 hj)
    simpa [h] using this
  · exfalso
    have : (maskW 11).testBit j = false := by
      obtain ⟨k, rfl⟩ : ∃ k, j = 2048 + k := ⟨j - 2048, by omega⟩
      rw [← Nat.testBit_shiftRight, maskW_hi, Nat.zero_testBit]
    rw [this] at h
    exact Bool.noConfusion h

/-- The cell of `(j₀ + t)/Q` at time `n` is the digit path of `t` from `j₀`. -/
theorem cellQ_eq {Q j₀ : ℕ} (hj : j₀ < Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    cellQ Q ((j₀ + t) / Q) n = pathQ Q j₀ t n := by
  unfold cellQ
  rw [orb_eq_pathQ hj ht0 ht1 n, Nat.floor_eq_iff (by have := orb_nonneg t n; positivity)]
  exact ⟨le_add_of_nonneg_right (orb_nonneg t n), by linarith [orb_lt_one t n]⟩

/-- A triple occurring inside the window is read off the window. -/
theorem code_in_window {y : ℝ} {n w k c : ℕ} (hk : k + 3 ≤ w) (hc : c < 8)
    (h : OccursAt 2 y [c / 4 % 2, c / 2 % 2, c % 2] (n + k)) :
    (⌊(2 : ℝ) ^ w * orb y n⌋.toNat >>> (w - 3 - k)) % 8 = c := by
  set c' := (⌊(2 : ℝ) ^ w * orb y n⌋.toNat >>> (w - 3 - k)) % 8
  have hc' : c' < 8 := Nat.mod_lt _ (by norm_num)
  have h' := occurs_of_window (y := y) (n := n) (w := w) (p := w - 3 - k) (by omega) hc' rfl
  rw [show w - 3 - (w - 3 - k) = k by omega] at h'
  rw [occursAt_three] at h h'
  omega

/-- **A bad window has no full set of triples inside it.** -/
theorem not_all_of_bad {y : ℝ} {n : ℕ} (h : badW 11 ⌊(2 : ℝ) ^ 11 * orb y n⌋.toNat = true) :
    ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) → ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 y T (n + k) := by
  intro hall
  unfold badW at h
  obtain ⟨c, hc, hmiss⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hc
  obtain ⟨k, hk, hocc⟩ := hall [c / 4 % 2, c / 2 % 2, c % 2] (by simp) (by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega)
  have := List.all_eq_true.1 hmiss (11 - 3 - k) (List.mem_range.2 (by omega))
  rw [code_in_window hk hc hocc] at this
  simp at this

/-- **The width floor**: one irrational `x` such that no odd `m ≤ 101` ever has all eight triples
inside an `11`-bit block of `m x`. -/
theorem width_floor : ∃ x : ℝ, Irrational x ∧ ∀ m : ℕ, Odd m → m ≤ 101 → ∀ n,
    ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 ((m : ℝ) * x) T (n + k) := by
  set Q : ℕ := 2 ^ 22
  set j₀ : ℕ := 1091752
  set U : ℕ := 1448768219304
  set U' : ℕ := 2891877230760
  have hj : j₀ < Q := by norm_num [j₀, Q]
  have hU : U + 2 ≤ 2 ^ 42 := by norm_num [U]
  have hU' : U' + 2 ≤ 2 ^ 42 := by norm_num [U']
  have hne : U ≠ U' := by norm_num [U, U']
  set Bs : ℕ → ℕ := sel IsPow2 U U' with hBdef
  have hB : ∀ k, Bs k + 2 ≤ 2 ^ 42 := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> omega
  set t := blockReal 42 Bs
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one (by norm_num) hB
  have hx := (EightFloor.escape8 (Q := Q) (j₀ := j₀) hj (by norm_num) hne hU hU').1
  refine ⟨((j₀ : ℝ) + t) / Q, hx, fun m hm hcap n => ?_⟩
  obtain ⟨k, rfl⟩ := hm
  have hk : k < 51 := by omega
  have hok := List.all_eq_true.1 walks_ok k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at hok
  have hcB : ∀ b, walkOKW Q j₀ 42 (Bs b) 11 (2 * k + 1) = true := fun b => by
    rcases sel_cases IsPow2 U U' b with h | h <;> rw [hBdef, h]
    exacts [hok.1, hok.2]
  have hspec : ∀ b, walkQ Q j₀ 42 (Bs b) 42 = j₀ ∧ ∀ r < 42,
      coverOK Q 11 (maskW 11) (2 * k + 1) (walkQ Q j₀ 42 (Bs b) r) = true := fun b => by
    have := hcB b
    unfold walkOKW at this
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at this
    exact ⟨this.1, this.2⟩
  have hdig : ∀ b r, r < 42 → dg t (42 * b + r) = bitP 42 (Bs b) r := by
    intro b r hr
    rw [dg_blockReal (by norm_num) hB b r hr]; rfl
  have hpath := EightFloor.pathQ_blocks (Q := Q) (j₀ := j₀) (by norm_num)
    (fun b => (hspec b).1) hdig n
  have hcell : cellQ Q (((j₀ : ℝ) + t) / Q) n = walkQ Q j₀ 42 (Bs (n / 42)) (n % 42) := by
    rw [cellQ_eq hj ht0 ht1, hpath]
  have hcov := (hspec (n / 42)).2 (n % 42) (Nat.mod_lt _ (by norm_num))
  have hgood := good_window hx (by norm_num [Q]) (by omega) hcov hcell
  exact not_all_of_bad (maskW_spec _ hgood)

/-- **The window length at cap `101` is exactly `12`.** -/
theorem ceiling_width :
    (∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ N, ∃ n ≥ N, ∀ T : List ℕ,
      T.length = 3 → (∀ d ∈ T, d < 2) → ∃ k < 10, OccursAt 2 ((m : ℝ) * x) T (n + k)) ∧
    ∃ x : ℝ, Irrational x ∧ ∀ m : ℕ, Odd m → m ≤ 101 → ∀ n,
      ¬ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
        ∃ k, k + 3 ≤ 11 ∧ OccursAt 2 ((m : ℝ) * x) T (n + k) :=
  ⟨EightBlock.eight_block_101, width_floor⟩

end NormalNumbers.SqrtTwoRoutes.EightWidth
