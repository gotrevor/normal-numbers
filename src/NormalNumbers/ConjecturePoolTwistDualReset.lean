/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplifySharp
import NormalNumbers.ConjecturePoolTwistRuns
import NormalNumbers.ConjecturePoolTwistStripRigidity
import NormalNumbers.ConjecturePoolTwistLongRuns
import Architect

/-!
# The dual reset: two stacked long runs, and `RunExcessVanishes` is false

Companion to `docs/conjecture-pool/strips.md`, E7.2-E7.4.  `TwistRuns.RunExcessVanishes` asked that,
for every unit twist, one run per column carries all but a vanishing share of the near sites.  It
is **false**: a designed twist has two runs stacked in each of a block of columns, each run
carrying a positive share of the triangle.

## The twist

Fix a column `J` and rows `k`, `t` with `3^J ≤ 2^k` and `2^t < 3^J` (here `k = 2J`, `t = J`).  Take
an integer `A` just above `3^J / 2^t`, so that `A 2^t = 3^J + ρ` with `0 < ρ ≤ 2^t 3^B₀` (the
slack `3^B₀` lets `A` lie in a prescribed class modulo `3^B₀`), and the twist `c ≡ A 2^(-k)` modulo
`3^J`.  Then in every column `j ≤ J`:

* rows `k + m`: the residue is `A 2^m` while `A 2^m < 3^j` (`res_zone_one`), a near-zero run of
  depth about `t log₃ 2 - (J - j)` anchored at or before row `k`;
* rows `k + t + m`: the residue is `ρ 2^m` while `ρ 2^m < 3^j` (`res_zone_two`), a second near-zero
  run of depth about `j - t log₃ 2`, anchored exactly at row `k + t` (`ρ` is odd).

The first run dies in column `J` exactly when the second is born: `A` is the integer whose
multiple `A 2^t` is a near-zero block (lap 2's `TwistOffset.exists_dual_reset`).  The two depths
add up to `J`, the depth of one exact reset: the run *budget* of the column is respected, it is
only split.  Since a zone of depth `d` holds about `d²` sites, splitting loses sites, so this twist
has share below `1/2` and is no counterexample to `TwistZones.HalfAtom`.

## Results

* `exists_twist_of_nested_prop`: the nesting construction of `TwistUniform.exists_twist_of_nested_step`
  for an arbitrary property of (residue, cutoff, scale).
* `dual_reset_stage`: for every unit prefix `c₀` modulo `3^B₀` and every `R` there are a cutoff `N`
  and a residue `c` extending `c₀` such that, at every scale `1 ≤ r ≤ R` and for **every** choice
  `g` of one run per column, `#sites < 400 #(near ∖ main g)`.
* `exists_twist_stacked`: one unit twist with `#sites < 400 #(near ∖ main g)` for every `g`, at
  every scale, along cutoffs.
* `not_runExcessVanishes`: **`¬ TwistRuns.RunExcessVanishes`**.
* `overBudget`, `nearSites_card_le_budget`: the near sites exceed half the triangle only by those
  beyond the first `rowMin j` of their column (the run ceiling, with counts in place of runs).
* `ColumnBudget` (named Prop, open) and `halfAtom_of_columnBudget`; `overBudget_zero_twist` (the
  non-unit twist `0` is over budget).
* `columnBudget_of_shortRunsVanish`: given the cited Subspace Theorem, `ShortRunsVanish` gives
  `ColumnBudget`.  So `ColumnBudget` sits between the lane's premise and `HalfAtom`, and its
  long-run part is a theorem (`TwistLongRuns.long_column_le_nat`).

## What this changes

`TwistRuns.halfAtom_of_runExcessVanishes` is an edge from a false premise.  Stacked runs carrying
a positive share exist for designed unit twists; what the dual reset does not do is exceed the
budget of its columns (two runs of total depth `J` in column `J`).  The statements that survive
are the budget forms: `TwistStack.stack_le` and `TwistLongRuns.longSites_share_le` for long runs
(given the cited Subspace Theorem), and `TwistLongRuns.ShortRunsVanish` for short ones; the runs
here are long (depth of order `N`), so they do not touch `ShortRunsVanish`.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistDualReset

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistRuns Filter

/-! ### Nested twists for an arbitrary property -/

private abbrev GoodP (s : ℕ × ℕ) : Prop := ¬ 3 ∣ s.2 ∧ 1 ≤ height s.1

private abbrev NextP (P : ℕ → ℕ → ℕ → Prop) (i : ℕ) (a b : ℕ × ℕ) : Prop :=
  height a.1 < height b.1 ∧ b.2 ≡ a.2 [MOD 3^height a.1] ∧ b.2 < 3^height b.1 ∧
  P b.2 b.1 (i+1)

/-- **Nested twists, general form.**  Let `P c N R` be a property of a residue, a cutoff and a
scale that weakens as `R` decreases.  If every unit `c₀` modulo `3^B₀` extends, for every `R`, to a
residue `c < 3^height N` with `B₀ < height N` and `P c N R`, then one unit twist has `P` at every
scale along cutoffs. -/
theorem exists_twist_of_nested_prop (P : ℕ → ℕ → ℕ → Prop)
    (hanti : ∀ c N R R', R ≤ R' → P c N R' → P c N R)
    (hstep : ∀ R, 1 ≤ R → ∀ c₀ B₀ : ℕ, ¬ 3 ∣ c₀ → 1 ≤ B₀ →
      ∃ N c, B₀ < height N ∧ c ≡ c₀ [MOD 3^B₀] ∧ c < 3^height N ∧ P c N R) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ R, 1 ≤ R → ∃ᶠ N in atTop,
      P (digitsVal d (height N)) N R := by
  classical
  have hG0 : GoodP (2, 1) := by
    have h1 : ¬ 3 ∣ 1 := by decide
    have h2 : 1 ≤ height 2 := Nat.le_log_of_pow_le (by decide) (by norm_num)
    exact ⟨h1, h2⟩
  obtain ⟨f, hf⟩ := exists_seq' GoodP (NextP P) (2, 1) hG0 (by
    rintro i ⟨N₀, c₀⟩ hG
    have hG1 : ¬ 3 ∣ c₀ := hG.1
    have hG2 : 1 ≤ height N₀ := hG.2
    obtain ⟨N, c, h1, h2, h3, h4⟩ := hstep (i+1) (by omega) c₀ (height N₀) hG1 hG2
    have hm : c ≡ c₀ [MOD 3] := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h2
    have hc3 : ¬ 3 ∣ c := fun h3c => hG1 ((hm.dvd_iff (dvd_refl 3)).mp h3c)
    have hN1 : 1 ≤ height N := by omega
    exact ⟨(N, c), ⟨hc3, hN1⟩, h1, h2, h3, h4⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (f i).1 := ⟨fun i => (f i).1, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (f i).2 := ⟨fun i => (f i).2, fun _ => rfl⟩
  have hunit : ∀ i, ¬ 3 ∣ c i := by
    intro i; rw [hc]; exact (hf i).1.1
  have hgrow : ∀ i, height (N i) < height (N (i+1)) := by
    intro i; rw [hN, hN]; exact (hf i).2.1
  have hnest1 : ∀ i, c (i+1) ≡ c i [MOD 3^height (N i)] := by
    intro i; rw [hc, hc, hN]; exact (hf i).2.2.1
  have hlt : ∀ i, c (i+1) < 3^height (N (i+1)) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.1
  have hprop : ∀ i, P (c (i+1)) (N (i+1)) (i+1) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.2
  have hBmono : Monotone fun i => height (N i) :=
    monotone_nat_of_le_succ fun i => (hgrow i).le
  have hBge : ∀ i, i ≤ height (N i) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hgrow i; omega
  have hnest : ∀ i j, i ≤ j → c j ≡ c i [MOD 3^height (N i)] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hBmono hij)) (hnest1 j)).trans ih
  have hval : ∀ i, 1 ≤ i →
      digitsVal (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (height (N i)) = c i := by
    intro i hi
    have h := digitsVal_eq_mod
      (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) (c i) (height (N i)) (by
        intro p hp
        show c (p+1) / 3^p % 3 = c i / 3^p % 3
        rcases le_total (p+1) i with hle | hle
        · exact (digit_congr' (hnest (p+1) i hle)
            (lt_of_lt_of_le (Nat.lt_succ_self p) (hBge (p+1)))).symm
        · exact digit_congr' (hnest i (p+1) hle) hp)
    rw [h]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact Nat.mod_eq_of_lt (hlt i')
  refine ⟨fun p => ⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro h0
    have hv0 : c (0+1) / 3^0 % 3 = 0 := congrArg Fin.val h0
    rw [pow_zero, Nat.div_one] at hv0
    exact hunit 1 (Nat.dvd_of_mod_eq_zero hv0)
  · intro R hR
    rw [frequently_atTop]
    intro a
    refine ⟨N (a + R + 1), ?_, ?_⟩
    · have h1 := hBge (a + R + 1)
      have h2 := height_le (N (a + R + 1))
      omega
    · rw [hval (a + R + 1) (by omega)]
      exact hanti _ _ _ _ (by omega) (hprop (a + R))

/-! ### Arithmetic of the dual reset -/

/-- A residue class modulo `T` meets every interval of length `T`. -/
private theorem exists_add_modEq (x y T : ℕ) (hT : 0 < T) : ∃ a < T, x + a ≡ y [MOD T] := by
  refine ⟨(y % T + (T - x % T)) % T, Nat.mod_lt _ hT, ?_⟩
  have hx : x % T < T := Nat.mod_lt _ hT
  have h1 : x + (y % T + (T - x % T)) % T ≡ x + (y % T + (T - x % T)) [MOD T] :=
    Nat.ModEq.add_left x (Nat.mod_modEq _ _)
  have h2 : x + (y % T + (T - x % T)) = y % T + T * (x / T + 1) := by
    have h := Nat.div_add_mod x T
    have e : T * (x / T + 1) = T * (x / T) + T := by ring
    omega
  have h3 : y % T + T * (x / T + 1) ≡ y [MOD T] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [h2] at h1
  exact h1.trans h3

/-- `2^k` is invertible modulo `3^J`. -/
private theorem exists_twist_residue (k J A : ℕ) (hJ : 1 ≤ J) :
    ∃ c, c < 3^J ∧ c * 2^k ≡ A [MOD 3^J] := by
  have hcop : Nat.Coprime (2^k) (3^J) := Nat.Coprime.pow _ _ (by decide)
  have h1 : 1 < 3^J := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
  refine ⟨(A * m) % 3^J, Nat.mod_lt _ (by positivity), ?_⟩
  have h2 : (A * m) % 3^J * 2^k ≡ A * m * 2^k [MOD 3^J] := (Nat.mod_modEq _ _).mul_right _
  have h3 : 2^k * m ≡ 1 [MOD 3^J] := by
    unfold Nat.ModEq
    rw [hm, Nat.mod_eq_of_lt h1]
  have h4 : A * m * 2^k ≡ A [MOD 3^J] := by
    have h5 := h3.mul_left A
    have e : A * (2^k * m) = A * m * 2^k := by ring
    rw [e, mul_one] at h5
    exact h5
  exact h2.trans h4

/-- The first run: `3^r A 2^m < 3^j` while `2 (r + J - j) + m + 1 ≤ J`. -/
private theorem zone_one_near {A J j m r : ℕ} (hA : A * 2^J ≤ 2 * 3^J) (hjJ : j ≤ J) (hr : 1 ≤ r)
    (hm : 2 * (r + (J - j)) + m + 1 ≤ J) : 3^r * (A * 2^m) < 3^j := by
  obtain ⟨x, hx⟩ : ∃ x, x = r + (J - j) := ⟨_, rfl⟩
  have h1 : 3^x < 2^(J - m - 1) := by
    calc 3^x < 4^x := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = 2^(2*x) := by rw [pow_mul]; norm_num
      _ ≤ 2^(J - m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3^r * 3^J = 3^x * 3^j := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : 2^(J-m) = 2 * 2^(J-m-1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 2^J = 2^m * 2^(J-m) := by rw [← pow_add]; congr 1; omega
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(J-m))
  calc 3^r * (A * 2^m) * 2^(J-m) = 3^r * (A * 2^J) := by rw [h4]; ring
    _ ≤ 3^r * (2 * 3^J) := Nat.mul_le_mul_left _ hA
    _ = 2 * (3^x * 3^j) := by rw [← h2]; ring
    _ < 2 * (2^(J-m-1) * 3^j) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by norm_num)
    _ = 3^j * 2^(J-m) := by rw [h3]; ring

/-- The second run: `3^r ρ 2^m < 3^j` for `ρ ≤ 2^(8w) 3^B₀`, `r + B₀ ≤ w`, `m < w`, `7w < j`. -/
private theorem zone_two_near {ρ B₀ w j m r : ℕ} (hρ : ρ ≤ 2^(8*w) * 3^B₀)
    (hrB : r + B₀ ≤ w) (hm : m < w) (hj : 7 * w < j) : 3^r * (ρ * 2^m) < 3^j := by
  calc 3^r * (ρ * 2^m) ≤ 3^r * (2^(8*w) * 3^B₀ * 2^m) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hρ)
    _ = 3^(r + B₀) * 2^(8*w + m) := by rw [pow_add, pow_add]; ring
    _ ≤ 3^w * 2^(9*w) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hrB)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 3^w * (2^3)^(3*w) := by rw [← pow_mul]; congr 2; ring
    _ ≤ 3^w * (3^2)^(3*w) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3^(7*w) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < 3^j := Nat.pow_lt_pow_right (by norm_num) hj

/-- Residues of the first run: `c 2^(k+m) mod 3^j = A 2^m` while this is below `3^j`. -/
theorem res_zone_one {c A k J j m : ℕ} (hc : c * 2^k ≡ A [MOD 3^J]) (hj : j ≤ J)
    (hsmall : A * 2^m < 3^j) : (c * 2^(k+m)) % 3^j = A * 2^m := by
  have h : (c * 2^k * 2^m) % 3^j = (A * 2^m) % 3^j :=
    (Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) hc).mul_right (2^m)
  have e : c * 2^(k+m) = c * 2^k * 2^m := by rw [pow_add]; ring
  rw [e, h, Nat.mod_eq_of_lt hsmall]

/-- Residues of the second run: if `A 2^t = 3^J + ρ` then `c 2^(k+t+m) mod 3^j = ρ 2^m` while this
is below `3^j`. -/
theorem res_zone_two {c A ρ k t J j m : ℕ} (hc : c * 2^k ≡ A [MOD 3^J]) (hj : j ≤ J)
    (hρ : A * 2^t = 3^J + ρ) (hsmall : ρ * 2^m < 3^j) :
    (c * 2^(k+t+m)) % 3^j = ρ * 2^m := by
  have h : c * 2^k * 2^t * 2^m ≡ A * 2^t * 2^m [MOD 3^j] :=
    ((Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) hc).mul_right (2^t)).mul_right (2^m)
  have e : c * 2^(k+t+m) = c * 2^k * 2^t * 2^m := by rw [pow_add, pow_add]; ring
  have h2 : A * 2^t * 2^m ≡ ρ * 2^m [MOD 3^j] := by
    rw [hρ]
    have h3 : 3^J + ρ ≡ ρ [MOD 3^j] := by
      obtain ⟨q, hq⟩ : 3^j ∣ 3^J := pow_dvd_pow 3 hj
      unfold Nat.ModEq
      rw [hq, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact h3.mul_right _
  have h4 : (c * 2^k * 2^t * 2^m) % 3^j = (ρ * 2^m) % 3^j := h.trans h2
  rw [e, h4, Nat.mod_eq_of_lt hsmall]

private theorem le_padicValNat_mul_pow {A m : ℕ} (hA : A ≠ 0) : m ≤ padicValNat 2 (A * 2^m) :=
  (padicValNat_dvd_iff_le (p := 2) (Nat.mul_ne_zero hA (by positivity))).mp (Dvd.intro_left A rfl)

private theorem padicValNat_odd_mul_pow {ρ m : ℕ} (hρ : ¬ 2 ∣ ρ) :
    padicValNat 2 (ρ * 2^m) = m := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; exact hρ (dvd_zero 2)
  have hne : ρ * 2^m ≠ 0 := Nat.mul_ne_zero hρ0 (by positivity)
  apply le_antisymm
  · by_contra hlt
    have hlt := not_le.mp hlt
    have hd : 2^(m+1) ∣ ρ * 2^m := (padicValNat_dvd_iff_le (p := 2) hne).mpr hlt
    rw [pow_succ, mul_comm ρ] at hd
    exact hρ (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
  · exact le_padicValNat_mul_pow hρ0

/-! ### One stage -/

/-- **The dual reset, one stage.**  Every unit prefix `c₀` modulo `3^B₀` extends to a residue `c`
with two stacked runs in each of `w = R + B₀` columns: through row `N = 25 w`, at every scale
`1 ≤ r ≤ R` and for every choice `g` of one run per column, the near sites outside the chosen runs
number at least `w²`, more than `#sites / 400`. -/
theorem dual_reset_stage (R c₀ B₀ : ℕ) (hB₀ : 1 ≤ B₀) :
    ∃ N c, B₀ < height N ∧ c ≡ c₀ [MOD 3^B₀] ∧ c < 3^height N ∧
      ∀ r, 1 ≤ r → r ≤ R → ∀ g : ℕ → ℕ × Bool,
        (sites 2 3 N Set.univ).card < 400 * (nearSites c N r \ mainSites c N r g).card := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = R + B₀ := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by omega
  -- column `J = 8w`, first anchor row `k = 16w`, second anchor row `k + J`, cutoff `25w`
  have hF1 : 3^(8*w) ≤ 2^(16*w) := by
    calc 3^(8*w) ≤ 4^(8*w) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(16*w) := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; congr 1; ring
  have hF2 : 2^(8*w) * 3^B₀ ≤ 3^(8*w) := by
    calc 2^(8*w) * 3^B₀ ≤ 2^(8*w) * 3^w :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = (2^8 * 3)^w := by rw [pow_mul, mul_pow]
      _ ≤ (3^8)^w := Nat.pow_le_pow_left (by norm_num) w
      _ = 3^(8*w) := by rw [pow_mul]
  -- the anchor `A`
  obtain ⟨q, hq⟩ : ∃ q, q = 3^(8*w) / 2^(8*w) := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (3^(8*w)) (2^(8*w))
  have hmod : 3^(8*w) % 2^(8*w) < 2^(8*w) := Nat.mod_lt _ (by positivity)
  rw [← hq] at hdm
  obtain ⟨a, ha, hAmod⟩ := exists_add_modEq (q + 1) (c₀ * 2^(16*w)) (3^B₀) (by positivity)
  obtain ⟨A, hA⟩ : ∃ A, A = q + 1 + a := ⟨_, rfl⟩
  rw [← hA] at hAmod
  have hAlow : 3^(8*w) < A * 2^(8*w) := by
    have e : A * 2^(8*w) = 2^(8*w) * q + 2^(8*w) + a * 2^(8*w) := by rw [hA]; ring
    have : 0 ≤ a * 2^(8*w) := Nat.zero_le _
    omega
  have hAhigh : A * 2^(8*w) ≤ 3^(8*w) + 2^(8*w) * 3^B₀ := by
    have e : A * 2^(8*w) = 2^(8*w) * q + 2^(8*w) + a * 2^(8*w) := by rw [hA]; ring
    have h1 : a * 2^(8*w) + 2^(8*w) ≤ 3^B₀ * 2^(8*w) := by
      have : (a + 1) * 2^(8*w) ≤ 3^B₀ * 2^(8*w) := Nat.mul_le_mul_right _ ha
      have e2 : (a + 1) * 2^(8*w) = a * 2^(8*w) + 2^(8*w) := by ring
      omega
    have e3 : 2^(8*w) * 3^B₀ = 3^B₀ * 2^(8*w) := by ring
    omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ, A * 2^(8*w) = 3^(8*w) + ρ := ⟨A * 2^(8*w) - 3^(8*w), by omega⟩
  have hρle : ρ ≤ 2^(8*w) * 3^B₀ := by omega
  have hρodd : ¬ 2 ∣ ρ := by
    intro h2
    have h8 : 2 ∣ A * 2^(8*w) := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) A
    have h3 : 2 ∣ 3^(8*w) := by
      rw [hρ] at h8
      exact (Nat.dvd_add_left h2).mp h8
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3
    omega
  have hA2 : A * 2^(8*w) ≤ 2 * 3^(8*w) := by omega
  have hA0 : A ≠ 0 := by rw [hA]; omega
  -- the twist
  obtain ⟨c, hclt, hcA⟩ := exists_twist_residue (16*w) (8*w) A (by omega)
  have hJN : 8 * w ≤ height (25 * w) := by
    apply Nat.le_log_of_pow_le (by decide)
    exact hF1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨25 * w, c, by omega, ?_, lt_of_lt_of_le hclt (Nat.pow_le_pow_right (by norm_num) hJN),
    ?_⟩
  · -- `c ≡ c₀` modulo `3^B₀`
    have h1 : c * 2^(16*w) ≡ c₀ * 2^(16*w) [MOD 3^B₀] :=
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hcA).trans hAmod
    have hcop : Nat.gcd (3^B₀) (2^(16*w)) = 1 := Nat.Coprime.pow _ _ (by decide)
    exact Nat.ModEq.cancel_right_of_coprime hcop h1
  · intro r hr hrR g
    -- the two runs in column `j`, `7w < j ≤ 8w`, rows `m < w`
    have hsite : ∀ n j, 16 * w ≤ n → n ≤ 25 * w → 1 ≤ j → j ≤ 8 * w →
        (n, j) ∈ sites 2 3 (25 * w) Set.univ := by
      intro n j hn hnN hj hjJ
      refine (mem_sites (by decide : 2 ≤ 3)).2 ⟨by omega, hnN, hj, ?_, Set.mem_univ _⟩
      calc 3^j ≤ 3^(8*w) := Nat.pow_le_pow_right (by norm_num) hjJ
        _ ≤ 2^(16*w) := hF1
        _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hn
    have hone : ∀ j m, 7 * w < j → j ≤ 8 * w → m < w →
        (16 * w + m, j) ∈ nearZero c (25 * w) r ∧
          anchorRow c (16 * w + m) j true ≤ 16 * w := by
      intro j m hj hjJ hm
      have hnear : 3^r * (A * 2^m) < 3^j := zone_one_near hA2 hjJ hr (by omega)
      have hsmall : A * 2^m < 3^j :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hnear
      have hres := res_zone_one (m := m) hcA hjJ hsmall
      refine ⟨Finset.mem_filter.mpr ⟨hsite _ _ (by omega) (by omega) (by omega) hjJ, ?_⟩, ?_⟩
      · show 3^r * ((c * 2^(16*w + m)) % 3^j) < 3^j
        rw [hres]; exact hnear
      · show 16 * w + m - padicValNat 2 ((c * 2^(16*w + m)) % 3^j) ≤ 16 * w
        rw [hres]
        have := le_padicValNat_mul_pow (m := m) hA0
        omega
    have htwo : ∀ j m, 7 * w < j → j ≤ 8 * w → m < w →
        (16 * w + 8 * w + m, j) ∈ nearZero c (25 * w) r ∧
          anchorRow c (16 * w + 8 * w + m) j true = 16 * w + 8 * w := by
      intro j m hj hjJ hm
      have hnear : 3^r * (ρ * 2^m) < 3^j := zone_two_near hρle (by omega) hm hj
      have hsmall : ρ * 2^m < 3^j :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hnear
      have hres := res_zone_two (m := m) hcA hjJ hρ hsmall
      refine ⟨Finset.mem_filter.mpr ⟨hsite _ _ (by omega) (by omega) (by omega) hjJ, ?_⟩, ?_⟩
      · show 3^r * ((c * 2^(16*w + 8*w + m)) % 3^j) < 3^j
        rw [hres]; exact hnear
      · show 16 * w + 8 * w + m - padicValNat 2 ((c * 2^(16*w + 8*w + m)) % 3^j) = 16 * w + 8 * w
        rw [hres, padicValNat_odd_mul_pow hρodd]
        omega
    -- a near-zero site is in `mainSites` only through its own anchor
    have hmain : ∀ p : ℕ × ℕ, p ∈ nearZero c (25 * w) r → p ∈ mainSites c (25 * w) r g →
        g p.2 = (anchorRow c p.1 p.2 true, true) := by
      intro p hz hp
      simp only [mainSites, Finset.mem_union, Finset.mem_filter] at hp
      rcases hp with ⟨-, hg⟩ | ⟨ho, -⟩
      · exact hg
      · exact absurd ho (Finset.disjoint_left.mp (disjoint_nearZero_nearOne hr) hz)
    -- the injection
    let f : ℕ × ℕ → ℕ × ℕ := fun x =>
      if g x.1 = (16 * w + 8 * w, true) then (16 * w + x.2, x.1) else (16 * w + 8 * w + x.2, x.1)
    have hsnd : ∀ x : ℕ × ℕ, (f x).2 = x.1 := by
      intro x; simp only [f]; split_ifs <;> rfl
    have hfst : ∀ x : ℕ × ℕ, (f x).1 =
        if g x.1 = (16 * w + 8 * w, true) then 16 * w + x.2 else 16 * w + 8 * w + x.2 := by
      intro x; simp only [f]; split_ifs <;> rfl
    have hcard := Finset.card_le_card_of_injOn
      (s := Finset.Ioc (7 * w) (8 * w) ×ˢ Finset.range w)
      (t := nearSites c (25 * w) r \ mainSites c (25 * w) r g) f (by
        rintro ⟨j, m⟩ hx
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ioc,
          Finset.mem_range] at hx
        obtain ⟨⟨hj, hjJ⟩, hm⟩ := hx
        simp only [Finset.mem_coe]
        by_cases hg : g j = (16 * w + 8 * w, true)
        · have hfx : f (j, m) = (16 * w + m, j) := by simp [f, hg]
          rw [hfx]
          obtain ⟨hz, hanc⟩ := hone j m hj hjJ hm
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hz), fun hp => ?_⟩
          have h1 := hmain _ hz hp
          rw [hg] at h1
          have h2 : 16 * w + 8 * w = anchorRow c (16 * w + m) j true := congrArg Prod.fst h1
          omega
        · have hfx : f (j, m) = (16 * w + 8 * w + m, j) := by simp [f, hg]
          rw [hfx]
          obtain ⟨hz, hanc⟩ := htwo j m hj hjJ hm
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hz), fun hp => ?_⟩
          have h1 := hmain _ hz hp
          rw [hanc] at h1
          exact hg h1) (by
        intro x _ y _ he
        have hxy : x.1 = y.1 := by rw [← hsnd x, ← hsnd y, he]
        have h1 : (f x).1 = (f y).1 := by rw [he]
        rw [hfst, hfst, ← hxy] at h1
        have h2 : x.2 = y.2 := by
          split_ifs at h1 <;> omega
        exact Prod.ext hxy h2)
    have hD : (Finset.Ioc (7 * w) (8 * w) ×ˢ Finset.range w).card = w * w := by
      rw [Finset.card_product, Nat.card_Ioc, Finset.card_range]
      congr 1; omega
    rw [hD] at hcard
    -- the triangle through row `25w` has at most `325 w²` sites
    have hS := two_mul_card_sites_le (25 * w)
    have hh := height_le (25 * w)
    have hS2 : 2 * (sites 2 3 (25 * w) Set.univ).card ≤ 650 * (w * w) := by
      calc 2 * (sites 2 3 (25 * w) Set.univ).card ≤ (25 * w + 1) * height (25 * w) := hS
        _ ≤ (26 * w) * (25 * w) := Nat.mul_le_mul (by omega) hh
        _ = 650 * (w * w) := by ring
    have hww : 0 < w * w := Nat.mul_pos (by omega) (by omega)
    have h400 : 400 * (w * w) ≤
        400 * (nearSites c (25 * w) r \ mainSites c (25 * w) r g).card :=
      Nat.mul_le_mul_left _ hcard
    omega

/-! ### The twist and the refutation -/

/-- **A unit twist with stacked runs of positive share.**  At every scale, along cutoffs, every
choice of one run per column leaves more than `#sites / 400` near sites outside the chosen runs. -/
@[blueprint (title := "A unit twist whose stacked runs carry a positive share at every scale (dual reset)")]
theorem exists_twist_stacked :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ R, 1 ≤ R → ∃ᶠ N in atTop, ∀ r, 1 ≤ r → r ≤ R →
      ∀ g : ℕ → ℕ × Bool,
        (sites 2 3 N Set.univ).card <
          400 * (nearSites (digitsVal d (height N)) N r \
            mainSites (digitsVal d (height N)) N r g).card :=
  exists_twist_of_nested_prop
    (fun c N R => ∀ r, 1 ≤ r → r ≤ R → ∀ g : ℕ → ℕ × Bool,
      (sites 2 3 N Set.univ).card < 400 * (nearSites c N r \ mainSites c N r g).card)
    (fun _ _ _ _ hRR h r hr hrR g => h r hr (hrR.trans hRR) g)
    (fun R _ c₀ B₀ _ hB₀ => dual_reset_stage R c₀ B₀ hB₀)

/-- **`RunExcessVanishes` is false.**  The dual-reset twist has, at every scale and along cutoffs,
more than `#sites / 400` near sites outside any one run per column. -/
@[blueprint (title := "RunExcessVanishes is false: one run per column does not carry all near sites")]
theorem not_runExcessVanishes : ¬ RunExcessVanishes := by
  intro h
  obtain ⟨d, hd0, hd⟩ := exists_twist_stacked
  obtain ⟨r, hr, hev⟩ := h d hd0 (1/400) (by norm_num)
  obtain ⟨N, hN, g, hg⟩ := ((hd r hr).and_eventually hev).exists
  have h1 := hN r hr (le_refl r) g
  have h2 : ((sites 2 3 N Set.univ).card : ℝ) <
      400 * ((nearSites (digitsVal d (height N)) N r \
        mainSites (digitsVal d (height N)) N r g).card : ℝ) := by
    exact_mod_cast h1
  linarith

/-! ### The column budget

What the dual reset leaves standing.  A run in column `j` is shorter than `rowMin j`
(`TwistRuns.mainSites_card_le` rests on that), and the two runs of the dual reset are *together*
no longer than one run can be.  The statement that survives is about the number of near sites of a
column, whatever the number of runs they form. -/

/-- The number of sites of `S` in the column of `p`, in earlier rows. -/
def colRank (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (S.filter fun q => q.2 = p.2 ∧ q.1 < p.1).card

/-- The near sites beyond the budget of their column: those with at least `rowMin j` near sites
above them in column `j`. -/
noncomputable def overBudget (c N r : ℕ) : Finset (ℕ × ℕ) :=
  (nearSites c N r).filter fun p => rowMin p.2 ≤ colRank (nearSites c N r) p

theorem colRank_le {N : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ sites 2 3 N Set.univ) (p : ℕ × ℕ) :
    colRank S p ≤ p.1 - rowMin p.2 := by
  unfold colRank
  have h := Finset.card_le_card_of_injOn (s := S.filter fun q => q.2 = p.2 ∧ q.1 < p.1)
    (t := Finset.Ico (rowMin p.2) p.1) (fun q => q.1) (by
      intro q hq
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨-, -, -, hpow, -⟩ :=
        (mem_sites (n := q.1) (j := q.2) (by decide : 2 ≤ 3)).1 (hS hq'.1)
      rw [hq'.2.1] at hpow
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨rowMin_le hpow, hq'.2.2⟩)) (by
      intro q hq q' hq' he
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.1
      exact Prod.ext he (h1.trans h2.symm))
  rwa [Nat.card_Ico] at h

theorem colRank_lt_of_lt {S : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} (hp : p ∈ S) (hcol : p.2 = q.2)
    (hlt : p.1 < q.1) : colRank S p < colRank S q := by
  unfold colRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcol, hlt⟩, fun h => by
      have := (Finset.mem_filter.mp h).2.2
      omega⟩
  · intro x hx
    obtain ⟨hxS, hx2, hx1⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, hx2.trans hcol, hx1.trans hlt⟩

private theorem height_le_two_mul_half (n : ℕ) : height n ≤ 2 * height (n/2) + 2 := by
  have h1 := hsub' (n/2) (n - n/2)
  have e : n/2 + (n - n/2) = n := by omega
  rw [e] at h1
  have h2 : height (n - n/2) ≤ height (n/2) + 1 :=
    (hmono' (show n - n/2 ≤ n/2 + 1 by omega)).trans (height_succ_le (n/2))
  omega

/-- **The column ceiling.**  A set of sites holding fewer than `rowMin j` sites in each column `j`
(counted from the top of the column) is at most half the triangle: `2 #S' ≤ #sites + 2(N+1)`.
This is `TwistRuns.mainSites_card_le` without runs: only the count per column is used. -/
theorem card_filter_colRank_lt {N : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ sites 2 3 N Set.univ) :
    2 * (S.filter fun p => colRank S p < rowMin p.2).card ≤
      (sites 2 3 N Set.univ).card + 2 * (N+1) := by
  classical
  let T : Finset (ℕ × ℕ) := (Finset.range (N+1)).biUnion fun n =>
    (Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)
  have hinj : (S.filter fun p => colRank S p < rowMin p.2).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (rowMin p.2 + colRank S p, p.2))
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨-, hnN, -, hpow, -⟩ :=
        (mem_sites (n := p.1) (j := p.2) (by decide : 2 ≤ 3)).1 (hS hp'.1)
      have hrank := colRank_le hS p
      have hR := rowMin_le hpow
      have hlt := hp'.2
      have hhalf : (rowMin p.2 + colRank S p) / 2 < rowMin p.2 := by omega
      have hpow' : 3^p.2 ≤ 2^(rowMin p.2 + colRank S p) :=
        le_trans (rowMin_spec p.2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hup : p.2 ≤ height (rowMin p.2 + colRank S p) :=
        Nat.le_log_of_pow_le (by decide) hpow'
      have hlow : height ((rowMin p.2 + colRank S p) / 2) < p.2 :=
        Nat.log_lt_of_lt_pow (by positivity) (pow_lt_of_lt_rowMin hhalf)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨rowMin p.2 + colRank S p,
        Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨p.2, Finset.mem_Ioc.mpr ⟨hlow, hup⟩, rfl⟩⟩)
    · intro p hp q hq he
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      simp only [Prod.mk.injEq] at he
      obtain ⟨ha, hb⟩ := he
      rw [hb] at ha
      have hrk : colRank S p = colRank S q := by omega
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · exact absurd hrk (ne_of_lt (colRank_lt_of_lt hp'.1 hb hlt))
      · exact Prod.ext heq hb
      · exact absurd hrk.symm (ne_of_lt (colRank_lt_of_lt hq'.1 hb.symm hgt))
  have hT : T.card ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
    calc T.card ≤ ∑ n ∈ Finset.range (N+1),
          ((Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
          apply Finset.sum_le_sum
          intro n _
          exact Finset.card_image_le.trans (le_of_eq (Nat.card_Ioc _ _))
  have hsum : 2 * ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) ≤
      (sites 2 3 N Set.univ).card + 2 * (N+1) := by
    rw [card_sites, Finset.mul_sum]
    calc ∑ n ∈ Finset.range (N+1), 2 * (height n - height (n/2))
        ≤ ∑ n ∈ Finset.range (N+1), (height n + 2) := by
          apply Finset.sum_le_sum
          intro n _
          have := height_le_two_mul_half n
          omega
      _ = ∑ n ∈ Finset.range (N+1), height n + 2 * (N+1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  omega

theorem near_subset_sites (c N r : ℕ) : nearSites c N r ⊆ sites 2 3 N Set.univ := by
  intro p hp
  simp only [nearSites, nearZero, nearOne, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with hp | hp <;> exact hp.1

/-- **Every near site outside the column budget is charged to `overBudget`**:
`2 #near ≤ #sites + 2(N+1) + 2 #overBudget`, for every twist (units or not). -/
@[blueprint (title := "Near sites exceed half the triangle only by the sites beyond the column budget")]
theorem nearSites_card_le_budget (c N r : ℕ) :
    2 * (nearSites c N r).card ≤
      (sites 2 3 N Set.univ).card + 2 * (N+1) + 2 * (overBudget c N r).card := by
  have h1 := card_filter_colRank_lt (near_subset_sites c N r)
  have hsub : nearSites c N r ⊆
      ((nearSites c N r).filter fun p => colRank (nearSites c N r) p < rowMin p.2) ∪
        overBudget c N r := by
    intro p hp
    by_cases h : colRank (nearSites c N r) p < rowMin p.2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (by
        unfold overBudget
        exact Finset.mem_filter.mpr ⟨hp, not_lt.mp h⟩))
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- **Control: the non-unit twist `0` is over budget.**  All its sites are near
(`TwistStripRigidity.nearSites_zero_twist`), so almost half the triangle lies beyond the column
budget: `#sites ≤ 2(N+1) + 2 #overBudget`.  A proof of `ColumnBudget` has to use `3 ∤ c`. -/
theorem overBudget_zero_twist (N r : ℕ) :
    (sites 2 3 N Set.univ).card ≤ 2 * (N+1) + 2 * (overBudget 0 N r).card := by
  have h := nearSites_card_le_budget 0 N r
  rw [TwistStripRigidity.nearSites_zero_twist] at h
  omega

/-- **The column budget** (named Prop, open; not asserted): for every unit twist, at a fine enough
scale, the near sites beyond the first `rowMin j` of their column have vanishing share.

It is the form of `TwistRuns.RunExcessVanishes` that the dual reset does not refute: two stacked
runs whose depths add up to the column index stay within the budget (not proved here for the
twist of `exists_twist_stacked`: its background below the two zones is not controlled).  It
implies `HalfAtom` (`halfAtom_of_columnBudget`) and is not implied by it.  Evidence: for a bounded
number of long runs the budget is `TwistStack.stack_le` (given the cited Subspace Theorem); the
window count (a zone of depth `d` constrains `d` digits of the twist modulo `3^j`, and the zones
with top `≤ j` constrain the twist modulo `3^j` only) gives the budget for independent zones.
Controls: false for the non-unit twist `0` (`overBudget_zero_twist`).  No mechanism is known for
unboundedly many short runs; that case is `TwistLongRuns.ShortRunsVanish`. -/
def ColumnBudget : Prop :=
  ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
    ((overBudget (digitsVal d (height N)) N r).card : ℝ) ≤ ε * (sites 2 3 N Set.univ).card

/-- `(N+1)(N-3) ≤ 4 #sites`. -/
private theorem card_sites_lower (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤
      2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-- **Half-Atom from the column budget.**  If the near sites beyond the budget of their column
have vanishing share, every limit of every unit twist has mass at most `1/2` at `0`. -/
@[blueprint (title := "Half-Atom follows from the column budget")]
theorem halfAtom_of_columnBudget (h : ColumnBudget) : HalfAtom := by
  intro d hd ε hε
  obtain ⟨r, hr, hev⟩ := h d hd (ε/2) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (⌈8/ε⌉₊ + 3)] with N hN hNe
  have h1 := nearSites_card_le_budget (digitsVal d (height N)) N r
  have h1r : 2 * ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤
      ((sites 2 3 N Set.univ).card : ℝ) + 2 * ((N:ℝ) + 1) +
        2 * ((overBudget (digitsVal d (height N)) N r).card : ℝ) := by
    exact_mod_cast h1
  have hS := card_sites_lower N
  have hNe' : 8/ε + 3 ≤ (N:ℝ) := by
    have h5 := Nat.le_ceil (8/ε)
    have h6 : ((⌈8/ε⌉₊ + 3 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hNe
    push_cast at h6
    linarith
  have hsmall : 2 * ((N:ℝ) + 1) ≤ ε * ((sites 2 3 N Set.univ).card : ℝ) := by
    have h7 : 8 ≤ ε * ((N:ℝ) - 3) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 8/ε ≤ (N:ℝ) - 3) hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]
  nlinarith

/-! ### The column budget from the long-run ceiling and the short runs

The existing edge `TwistLongRuns.halfAtom_of_shortRunsVanish` factors through `ColumnBudget`: the
long runs of one column are within the budget by `TwistLongRuns.long_column_le_nat` (given the
cited Subspace Theorem), and the short runs are the hypothesis. -/

/-- The sites of a column beyond its budget number at most the column's count minus `rowMin j`. -/
theorem card_overBudget_col_le (c N r j : ℕ) :
    ((overBudget c N r).filter fun p => p.2 = j).card ≤
      ((nearSites c N r).filter fun p => p.2 = j).card - rowMin j := by
  have hmem : ∀ p, p ∈ overBudget c N r →
      p ∈ nearSites c N r ∧ rowMin p.2 ≤ colRank (nearSites c N r) p := by
    intro p hp
    unfold overBudget at hp
    exact Finset.mem_filter.mp hp
  have h := Finset.card_le_card_of_injOn
    (s := (overBudget c N r).filter fun p => p.2 = j)
    (t := Finset.Ico (rowMin j) ((nearSites c N r).filter fun p => p.2 = j).card)
    (colRank (nearSites c N r)) (by
      intro p hp
      obtain ⟨hpO, hpj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hpS, hpR⟩ := hmem p hpO
      refine Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by rw [← hpj]; exact hpR, ?_⟩)
      unfold colRank
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hpj⟩, fun h => by
          have := (Finset.mem_filter.mp h).2.2
          omega⟩
      · intro x hx
        obtain ⟨hxS, hx2, -⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, hx2.trans hpj⟩) (by
      intro p hp q hq he
      obtain ⟨hpO, hpj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hqO, hqj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hpS := (hmem p hpO).1
      have hqS := (hmem q hqO).1
      have hb : p.2 = q.2 := hpj.trans hqj.symm
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · exact absurd he (ne_of_lt (colRank_lt_of_lt hpS hb hlt))
      · exact Prod.ext heq hb
      · exact absurd he.symm (ne_of_lt (colRank_lt_of_lt hqS hb.symm hgt)))
  rwa [Nat.card_Ico] at h

/-- A set of sites is the disjoint union of its columns `1 ≤ j ≤ height N`. -/
theorem card_eq_sum_columns {N : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ sites 2 3 N Set.univ) :
    S.card = ∑ j ∈ Finset.Icc 1 (height N), (S.filter fun p => p.2 = j).card := by
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp
  have hp' : p ∈ S := hp
  obtain ⟨-, hnN, hj, hpow, -⟩ :=
    (mem_sites (n := p.1) (j := p.2) (by decide : 2 ≤ 3)).1 (hS hp')
  show p.2 ∈ Finset.Icc 1 (height N)
  exact Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide)
    (hpow.trans (Nat.pow_le_pow_right (by norm_num) hnN))⟩

theorem overBudget_subset (c N r : ℕ) : overBudget c N r ⊆ nearSites c N r := by
  unfold overBudget
  exact Finset.filter_subset _ _

/-- The twist with first digit `d 0 ≠ 0` is a unit. -/
private theorem digitsVal_mod_three (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
    digitsVal d B % 3 = d 0 := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold digitsVal
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^(i+1) =
      3 * ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (d 0).isLt

open TwistStack TwistLongRuns in
/-- **The column budget from the Subspace Theorem and the short runs.**  Given the cited `p`-adic
Subspace Theorem, the long runs of each column are within its budget up to `εN`
(`TwistLongRuns.long_column_le_nat`), so `ShortRunsVanish` gives `ColumnBudget`.  With
`halfAtom_of_columnBudget` this factors `TwistLongRuns.halfAtom_of_shortRunsVanish`. -/
@[blueprint (title := "The column budget follows from the p-adic Subspace Theorem and the vanishing of short runs")]
theorem columnBudget_of_shortRunsVanish (hS : SchlickeweiTwoThree) (h : ShortRunsVanish) :
    ColumnBudget := by
  classical
  intro d hd ε hε
  obtain ⟨r, hr, δ, hδ, hev⟩ := h d hd (ε/2) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1/δ ≤ (K:ℝ) := ⟨⌈1/δ⌉₊, Nat.le_ceil _⟩
  obtain ⟨c₀, hc₀⟩ := long_column_le_nat hS K (ε := ε/64) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (⌈32 * ((c₀:ℝ) + 1) / ε⌉₊ + 8)] with N hN hNge
  obtain ⟨c, hc⟩ : ∃ c, c = digitsVal d (height N) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈δ * (N:ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hc, ← hL] at hN
  rw [← hc]
  have hN8 : 8 ≤ N := by omega
  have hH1 : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  have hunit : ¬ 3 ∣ c := by
    rw [hc, Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three d hH1]
    exact hd'
  have hKN : N < K * (L + 1) := by
    have hLr : δ * (N:ℝ) ≤ (L:ℝ) := by rw [hL]; exact Nat.le_ceil _
    have hKpos : (0:ℝ) < (K:ℝ) := lt_of_lt_of_le (by positivity) hK
    have h1 : (N:ℝ) = (1/δ) * (δ * (N:ℝ)) := by field_simp
    have h2 : (1/δ) * (δ * (N:ℝ)) ≤ (K:ℝ) * (L:ℝ) :=
      mul_le_mul hK hLr (by positivity) hKpos.le
    have h3 : (N:ℝ) < (K:ℝ) * ((L:ℝ) + 1) := by nlinarith
    exact_mod_cast h3
  obtain ⟨E, hE⟩ : ∃ E, E = c₀ + ⌈2 * (N:ℝ) * (ε/64)⌉₊ := ⟨_, rfl⟩
  have hcol : ∀ j ∈ Finset.Icc 1 (height N),
      ((overBudget c N r).filter fun p => p.2 = j).card ≤
        ((nearSites c N r \ longSites c N r L).filter fun p => p.2 = j).card + E := by
    intro j _
    have h1 := card_overBudget_col_le c N r j
    have h2 := hc₀ c N r L j hunit hr hKN
    have hsub : (nearSites c N r).filter (fun p => p.2 = j) ⊆
        ((nearSites c N r \ longSites c N r L).filter fun p => p.2 = j) ∪
          ((longSites c N r L).filter fun p => p.2 = j) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      by_cases hl : p ∈ longSites c N r L
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hl, hp2⟩))
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp1, hl⟩, hp2⟩))
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hsum : (overBudget c N r).card ≤
      (nearSites c N r \ longSites c N r L).card + height N * E := by
    rw [card_eq_sum_columns ((overBudget_subset c N r).trans (near_subset_sites c N r)),
      card_eq_sum_columns (S := nearSites c N r \ longSites c N r L)
        (Finset.sdiff_subset.trans (near_subset_sites c N r))]
    calc ∑ j ∈ Finset.Icc 1 (height N), ((overBudget c N r).filter fun p => p.2 = j).card
        ≤ ∑ j ∈ Finset.Icc 1 (height N),
            (((nearSites c N r \ longSites c N r L).filter fun p => p.2 = j).card + E) :=
          Finset.sum_le_sum hcol
      _ = ∑ j ∈ Finset.Icc 1 (height N),
            ((nearSites c N r \ longSites c N r L).filter fun p => p.2 = j).card +
            height N * E := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            Nat.add_sub_cancel]
  -- real arithmetic
  have hsumr : ((overBudget c N r).card : ℝ) ≤
      ((nearSites c N r \ longSites c N r L).card : ℝ) + (height N : ℝ) * (E : ℝ) := by
    exact_mod_cast hsum
  have hS4 := card_sites_lower N
  have hN8r : (8:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN8
  have hNbig : 32 * ((c₀:ℝ) + 1) / ε ≤ (N:ℝ) := by
    have h5 := Nat.le_ceil (32 * ((c₀:ℝ) + 1) / ε)
    have h6 : ((⌈32 * ((c₀:ℝ) + 1) / ε⌉₊ + 8 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hNge
    push_cast at h6
    linarith
  have hNc : 32 * ((c₀:ℝ) + 1) ≤ ε * (N:ℝ) := by
    rw [div_le_iff₀ hε] at hNbig
    linarith
  have hEr : (E:ℝ) ≤ (c₀:ℝ) + 1 + ε * (N:ℝ) / 32 := by
    have h7 := (Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * (N:ℝ) * (ε/64) by positivity)).le
    rw [hE]
    push_cast
    linarith
  have hHr : (height N : ℝ) ≤ (N:ℝ) := by exact_mod_cast height_le N
  have hE0 : (0:ℝ) ≤ (E:ℝ) := Nat.cast_nonneg _
  have hN0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg _
  have hprod : (height N : ℝ) * (E : ℝ) ≤ (N:ℝ) * ((c₀:ℝ) + 1 + ε * (N:ℝ) / 32) :=
    mul_le_mul hHr hEr hE0 hN0
  have hA : (N:ℝ) * ((c₀:ℝ) + 1) ≤ ε * (N:ℝ)^2 / 32 := by
    nlinarith [mul_le_mul_of_nonneg_left hNc hN0]
  have hC : (N:ℝ)^2 ≤ 8 * ((sites 2 3 N Set.univ).card : ℝ) := by nlinarith
  have hD : ε * (N:ℝ)^2 / 16 ≤ ε / 2 * ((sites 2 3 N Set.univ).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hC hε.le]
  have hB : (N:ℝ) * ((c₀:ℝ) + 1 + ε * (N:ℝ) / 32) ≤ ε * (N:ℝ)^2 / 16 := by
    have e : (N:ℝ) * ((c₀:ℝ) + 1 + ε * (N:ℝ) / 32) =
        (N:ℝ) * ((c₀:ℝ) + 1) + ε * (N:ℝ)^2 / 32 := by ring
    linarith
  linarith

end NormalNumbers.ConjecturePoolDigits.TwistDualReset
