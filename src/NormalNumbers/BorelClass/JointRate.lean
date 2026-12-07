/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareWindow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The joint square rate is below the golden ratio

Lane E, lap 4; see `SquareWindow.lean` (the window
identity, the window step, the pair counts and the certificates).

`Bodd k` is the set of odd `r < 2^k` with `r` and `r² mod 2^(k+1)` both free of adjacent ones.
The free residues alone number `fib (k + 2) ≈ φ^k`, and over `𝔽₂` the square of a free residue is
always free (`CharTwoCount.sq_no_adjacent`), so the sibling of `Bodd k` is all of them.

* `Bodd_card_le`: **`5^k · #(Bodd k) ≤ (2^25 + 7) · 8^k`**, i.e. `#(Bodd k) = O((8/5)^k)`, and
  `8/5 < φ`.  A count over `ℤ/2^k` that fails in the characteristic-2 sibling.

**Proof.**  An odd free `r ≠ 1` is `1 + 2^α y` with `y` odd, `α ≥ 2`.
* `α ≤ 10` (class `PB`: `r ≡ 1 (mod 4)`, `r ≢ 1 (mod 2^11)`): every window of `12` bits has at
  most `280 < (8/5)^12` continuations (`W12_le`, from `certB_true`), so `classB_bound`.
* `α ≥ 11` (class `PS α`): a window of `2α` bits is a pair of `α`-bit rows with multiplier
  `y mod 2^α`, and the pair count is at most `(64/25)^α / 2` (`omega_large`), so the stratum
  grows by `(8/5)^(2α)` per `2α` bits (`stratum_window`).  Below `4α` bits the stratum is
  counted trivially by `fib` (`stratum_card_le`), which leaves the weight `(2/3)^α`
  (`stratum_bound`); the strata sum geometrically (`geom_aux`).

**Weight.**  The constant `8/5` is what five small certificates give, not the truth: the tree
grows like `1.35^k` at `k = 30` (`experiments/ruler_zero/probe4_chain.py`), and the pair count
alone would give `1.485` for long rows.  `CubeBlock.SquareJointRate` (`3/2`) stays open.  The
result bounds exceptions in the pencils `x² - 2^L x + c` on the range where only `c` and `c²`
are displayed; it does not move `ExceptionCount` (those pencils are `log H` of `H²`).
-/

namespace NormalNumbers.BorelClass.SquareWindow

/-! ## A class of low bits grows by `8/5` per bit -/

/-- **Class bound.**  If every window of length `m` of a class has at most `μ ≤ (8/5)^m`
elements, the class has at most `C (8/5)^k / D` members below `2^k`, given that bound for
`k ≤ 2m`. -/
theorem class_bound (m μ D C : ℕ) (P : ℕ → Prop) [DecidablePred P] (hm : 1 ≤ m)
    (hμ : ∀ u T, Free u → P (u % 2 ^ m) → (W m T u).card ≤ μ) (hrate : μ * 5 ^ m ≤ 8 ^ m)
    (hbase : ∀ k, k ≤ 2 * m → D * 5 ^ k * (Bc P m k).card ≤ C * 8 ^ k) (k : ℕ) :
    D * 5 ^ k * (Bc P m k).card ≤ C * 8 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 2 * m
    · exact hbase k hk
    · obtain ⟨K, rfl⟩ : ∃ K, k = K + m := ⟨k - m, by omega⟩
      have hs := step m K μ P (by omega) hμ
      have ih' := ih K (by omega)
      calc D * 5 ^ (K + m) * (Bc P m (K + m)).card
          ≤ D * 5 ^ (K + m) * (μ * (Bc P m K).card) := Nat.mul_le_mul_left _ hs
        _ = (μ * 5 ^ m) * (D * 5 ^ K * (Bc P m K).card) := by ring
        _ ≤ 8 ^ m * (C * 8 ^ K) := Nat.mul_le_mul hrate ih'
        _ = C * 8 ^ (K + m) := by ring

theorem card_Bc_le (P : ℕ → Prop) [DecidablePred P] (m k : ℕ) : (Bc P m k).card ≤ 2 ^ k :=
  calc (Bc P m k).card ≤ (B k).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
    _ = 2 ^ k := Finset.card_range _

/-! ## The class `r ≡ 1 (mod 4)`, `r ≢ 1 (mod 2^11)` -/

/-- Low bits of the short strata: `x ≡ 1 (mod 4)` and `x ≢ 1 (mod 2^11)`. -/
def PB (x : ℕ) : Prop := x % 4 = 1 ∧ x % 2048 ≠ 1

instance : DecidablePred PB := fun x => inferInstanceAs (Decidable (x % 4 = 1 ∧ x % 2048 ≠ 1))

theorem W12_le (u T : ℕ) (hf : Free u) (hP : PB (u % 2 ^ 12)) : (W 12 T u).card ≤ 280 := by
  rw [W_mod, W_card]
  have h := certB_true
  simp only [certB, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  have hu : u % 2 ^ 12 < 4096 := Nat.mod_lt _ (by norm_num)
  rcases h (u % 2 ^ 12) hu with h1 | h1
  · exfalso
    have hfb := (freeB_iff _).2 (hf.mod 12)
    obtain ⟨h4, h2048⟩ := hP
    rw [hfb] at h1
    norm_num at h1 h4 h2048
    omega
  · exact Nat.le_of_ble_eq_true (h1 (T % 2 ^ 12) (Nat.mod_lt _ (by norm_num)))

theorem classB_bound (k : ℕ) : 5 ^ k * (Bc PB 12 k).card ≤ 2 ^ 25 * 8 ^ k := by
  have hbase : ∀ k, k ≤ 2 * 12 → 1 * 5 ^ k * (Bc PB 12 k).card ≤ 2 ^ 25 * 8 ^ k := by
    intro k hk
    have h1 := card_Bc_le PB 12 k
    have h2 : (2 : ℕ) ^ k ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (5 : ℕ) ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 1 * 5 ^ k * (Bc PB 12 k).card ≤ 1 * 8 ^ k * 2 ^ 25 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1 h3) (h1.trans h2)
      _ = 2 ^ 25 * 8 ^ k := by ring
  have h := class_bound 12 280 1 (2 ^ 25) PB (by norm_num) W12_le (by norm_num) hbase k
  rwa [one_mul] at h

/-! ## The strata `r ≡ 1 + 2^α (mod 2^(α+1))`, `α ≥ 11` -/

/-- Low bits of the stratum `α`: `x ≡ 1 + 2^α (mod 2^(α+1))`. -/
def PS (α x : ℕ) : Prop := x % 2 ^ (α + 1) = 2 ^ α + 1

instance (α : ℕ) : DecidablePred (PS α) :=
  fun x => inferInstanceAs (Decidable (x % 2 ^ (α + 1) = 2 ^ α + 1))

theorem stratum_window (α : ℕ) (hα : 11 ≤ α) :
    ∃ μ, μ * 5 ^ (2 * α) ≤ 8 ^ (2 * α) ∧
      ∀ u T, Free u → PS α (u % 2 ^ (2 * α)) → (W (2 * α) T u).card ≤ μ := by
  obtain ⟨ω, hω, hb⟩ := omega_large α hα
  refine ⟨2 * ω, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    norm_num
    exact hb
  · intro u T hf hP
    have hP' : u % 2 ^ (α + 1) = 2 ^ α + 1 := by
      unfold PS at hP
      rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))] at hP
    have h2α : 2 ≤ 2 ^ α :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsplit : u % (2 ^ α * 2) = u % 2 ^ α + 2 ^ α * (u / 2 ^ α % 2) := Nat.mod_mul
    rw [← pow_succ, hP'] at hsplit
    have h0 : u % 2 ^ α < 2 ^ α := Nat.mod_lt _ (by positivity)
    have hodd : u / 2 ^ α % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ α) with h | h
      · rw [h] at hsplit; omega
      · exact h
    have hu1 : u % 2 ^ α = 1 := by rw [hodd] at hsplit; omega
    exact W_card_le_two_mul α T u ω hu1 (fun τ => hω (u / 2 ^ α) (hf.div α) hodd τ)

theorem stratum_empty (α m k : ℕ) (hk : k ≤ α) (hm : α + 1 ≤ m) : Bc (PS α) m k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  simp only [Bc, Finset.mem_filter, mem_B] at hr
  obtain ⟨⟨hlt, -, -⟩, hP⟩ := hr
  unfold PS at hP
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)] at hP
  have h1 : (2 : ℕ) ^ k ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : r % 2 ^ (α + 1) ≤ r := Nat.mod_le _ _
  omega

theorem stratum_card_le (α m k : ℕ) (hk : α + 1 ≤ k) (hm : α + 1 ≤ m) :
    (Bc (PS α) m k).card ≤ Nat.fib (k - (α + 1) + 2) := by
  refine le_trans ?_ (card_F_le _)
  refine Finset.card_le_card_of_injOn (fun r => r / 2 ^ (α + 1)) ?_ ?_
  · intro r hr
    rw [Finset.mem_coe] at hr
    simp only [Bc, Finset.mem_filter, mem_B] at hr
    obtain ⟨⟨hlt, hf, -⟩, -⟩ := hr
    rw [Finset.mem_coe, mem_F]
    refine ⟨?_, hf.div _⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show k - (α + 1) + (α + 1) = k by omega]
  · intro r hr r' hr' heq
    rw [Finset.mem_coe] at hr hr'
    simp only [Bc, Finset.mem_filter] at hr hr'
    have h1 := hr.2
    have h2 := hr'.2
    unfold PS at h1 h2
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)] at h1 h2
    have a1 := Nat.mod_add_div r (2 ^ (α + 1))
    have a2 := Nat.mod_add_div r' (2 ^ (α + 1))
    simp only at heq
    rw [h1, heq] at a1
    rw [h2] at a2
    omega

theorem key_pow (α j : ℕ) (hj : j ≤ 3 * α) : 15 ^ α * 65 ^ j ≤ 16 ^ α * 64 ^ j := by
  obtain ⟨d, hd⟩ : ∃ d, 3 * α = j + d := ⟨3 * α - j, by omega⟩
  have h0 : 15 ^ α * 65 ^ (3 * α) ≤ 16 ^ α * 64 ^ (3 * α) := by
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) α
  rw [hd, pow_add, pow_add] at h0
  refine Nat.le_of_mul_le_mul_right (c := 64 ^ d) ?_ (by positivity)
  calc 15 ^ α * 65 ^ j * 64 ^ d ≤ 15 ^ α * 65 ^ j * 65 ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
    _ = 15 ^ α * (65 ^ j * 65 ^ d) := by ring
    _ ≤ 16 ^ α * (64 ^ j * 64 ^ d) := h0
    _ = 16 ^ α * 64 ^ j * 64 ^ d := by ring

theorem stratum_base (α k : ℕ) (hα : 1 ≤ α) (hk : k ≤ 2 * (2 * α)) :
    3 ^ α * 5 ^ k * (Bc (PS α) (2 * α) k).card ≤ 2 * 2 ^ α * 8 ^ k := by
  rcases Nat.lt_or_ge α k with hlt | hge
  · obtain ⟨j, rfl⟩ : ∃ j, k = α + 1 + j := ⟨k - (α + 1), by omega⟩
    have hc := stratum_card_le α (2 * α) (α + 1 + j) (by omega) (by omega)
    rw [show α + 1 + j - (α + 1) = j by omega] at hc
    have hfib := fib_mul_le (j + 2)
    have hkey := key_pow α j (by omega)
    refine Nat.le_of_mul_le_mul_right (c := 8 ^ (j + 2)) ?_ (by positivity)
    calc 3 ^ α * 5 ^ (α + 1 + j) * (Bc (PS α) (2 * α) (α + 1 + j)).card * 8 ^ (j + 2)
        ≤ 3 ^ α * 5 ^ (α + 1 + j) * Nat.fib (j + 2) * 8 ^ (j + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 3 ^ α * 5 ^ (α + 1 + j) * (Nat.fib (j + 2) * 8 ^ (j + 2)) := by ring
      _ ≤ 3 ^ α * 5 ^ (α + 1 + j) * 13 ^ (j + 2) := Nat.mul_le_mul_left _ hfib
      _ = 845 * (15 ^ α * 65 ^ j) := by
          rw [show (15 : ℕ) = 3 * 5 by norm_num, show (65 : ℕ) = 5 * 13 by norm_num, mul_pow,
            mul_pow]
          ring
      _ ≤ 1024 * (16 ^ α * 64 ^ j) := Nat.mul_le_mul (by norm_num) hkey
      _ = 2 * 2 ^ α * 8 ^ (α + 1 + j) * 8 ^ (j + 2) := by
          rw [show (16 : ℕ) = 2 * 8 by norm_num, show (64 : ℕ) = 8 * 8 by norm_num, mul_pow,
            mul_pow]
          ring
  · rw [stratum_empty α (2 * α) k hge (by omega)]
    simp

/-- **Stratum bound.**  For `α ≥ 11` the stratum `r ≡ 1 + 2^α (mod 2^(α+1))` of the tree has at
most `2 (2/3)^α (8/5)^k` members below `2^k`. -/
theorem stratum_bound (α : ℕ) (hα : 11 ≤ α) (k : ℕ) :
    3 ^ α * 5 ^ k * (Bc (PS α) (2 * α) k).card ≤ 2 * 2 ^ α * 8 ^ k := by
  obtain ⟨μ, hrate, hμ⟩ := stratum_window α hα
  exact class_bound (2 * α) μ (3 ^ α) (2 * 2 ^ α) (PS α) (by omega) hμ hrate
    (fun k hk => stratum_base α k (by omega) hk) k

/-! ## Assembly: the odd part of the tree -/

/-- The odd members of the tree. -/
def Bodd (k : ℕ) : Finset ℕ := (B k).filter fun r => r % 2 = 1

theorem Bodd_subset (k : ℕ) :
    Bodd k ⊆ ({1} ∪ Bc PB 12 k) ∪
      ((Finset.range k).filter (11 ≤ ·)).biUnion fun α => Bc (PS α) (2 * α) k := by
  intro r hr
  simp only [Bodd, Finset.mem_filter] at hr
  obtain ⟨hB, hodd⟩ := hr
  have hB' := mem_B.1 hB
  have h4 : r % 4 = 1 := by
    have := hB'.2.1.mod_four_ne
    omega
  by_cases h2048 : r % 2048 = 1
  · by_cases h1 : r = 1
    · simp [h1]
    · obtain ⟨α, y, hy, hry⟩ := Nat.exists_eq_two_pow_mul_odd (n := r - 1) (by omega)
      obtain ⟨t, rfl⟩ := hy
      have hr' : r = (2 ^ α + 1) + 2 ^ (α + 1) * t := by
        have : r = 1 + 2 ^ α * (2 * t + 1) := by omega
        rw [this]; ring
      have hmod : r % 2 ^ (α + 1) = (2 ^ α + 1) % 2 ^ (α + 1) := by
        rw [hr', Nat.add_mul_mod_self_left]
      have h1lt : 1 < 2 ^ (α + 1) := Nat.one_lt_two_pow (by omega)
      have hα : 11 ≤ α := by
        by_contra hcon
        have hdvd : (2 : ℕ) ^ (α + 1) ∣ 2048 := by
          rw [show (2048 : ℕ) = 2 ^ 11 by norm_num]
          exact pow_dvd_pow 2 (by omega)
        have e := Nat.mod_mod_of_dvd r hdvd
        rw [h2048, Nat.mod_eq_of_lt h1lt] at e
        rcases Nat.eq_zero_or_pos α with rfl | hpos
        · norm_num at hmod e
          omega
        · have h2 : 2 ≤ 2 ^ α :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hpos
          have h3 : 2 ^ α + 1 < 2 ^ (α + 1) := by rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt h3] at hmod
          omega
      have h2 : 2 ≤ 2 ^ α :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ α + 1 < 2 ^ (α + 1) := by rw [pow_succ]; omega
      rw [Nat.mod_eq_of_lt h3] at hmod
      have hαk : α < k := by
        have hle : 2 ^ α + 1 ≤ r := by rw [hr']; exact Nat.le_add_right _ _
        have : (2 : ℕ) ^ α < 2 ^ k := by have := hB'.1; omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      rw [Finset.mem_union]
      right
      rw [Finset.mem_biUnion]
      refine ⟨α, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hαk, hα⟩
      · simp only [Bc, Finset.mem_filter]
        refine ⟨hB, ?_⟩
        unfold PS
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
        exact hmod
  · rw [Finset.mem_union]
    left
    rw [Finset.mem_union]
    right
    simp only [Bc, Finset.mem_filter]
    refine ⟨hB, ?_, ?_⟩
    · rw [show (2 : ℕ) ^ 12 = 4 * 1024 by norm_num, Nat.mod_mul_right_mod]; exact h4
    · rw [show (2 : ℕ) ^ 12 = 2048 * 2 by norm_num, Nat.mod_mul_right_mod]; exact h2048

theorem geom_aux (k : ℕ) :
    (∑ α ∈ Finset.range k, 2 ^ α * 3 ^ (k - α)) + 3 * 2 ^ k ≤ 3 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ α ∈ Finset.range k, 2 ^ α * 3 ^ (k + 1 - α)
        = 3 * ∑ α ∈ Finset.range k, 2 ^ α * 3 ^ (k - α) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α hα
      rw [Finset.mem_range] at hα
      rw [show k + 1 - α = (k - α) + 1 by omega, pow_succ]
      ring
    rw [e, show k + 1 - k = 1 by omega, pow_one]
    have e2 : (3 : ℕ) ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
    have e3 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2, e3]
    omega

/-- **The odd part of the tree grows at most like `(8/5)^k`.** -/
@[blueprint (title := "Odd r < 2^k with r and r^2 mod 2^(k+1) both 11-free: at most (2^25 + 7) (8/5)^k")]
theorem Bodd_card_le (k : ℕ) : 5 ^ k * (Bodd k).card ≤ (2 ^ 25 + 7) * 8 ^ k := by
  set S := (Finset.range k).filter (11 ≤ ·) with hS
  have hsub : (Bodd k).card ≤
      (({1} ∪ Bc PB 12 k) ∪ S.biUnion fun α => Bc (PS α) (2 * α) k).card :=
    Finset.card_le_card (Bodd_subset k)
  have hu := Finset.card_union_le ({1} ∪ Bc PB 12 k) (S.biUnion fun α => Bc (PS α) (2 * α) k)
  have hu2 := Finset.card_union_le ({1} : Finset ℕ) (Bc PB 12 k)
  have hbi := Finset.card_biUnion_le (s := S) (t := fun α => Bc (PS α) (2 * α) k)
  have hB := classB_bound k
  have hsum : 5 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card ≤ 6 * 8 ^ k := by
    refine Nat.le_of_mul_le_mul_left (c := 3 ^ k) ?_ (by positivity)
    calc 3 ^ k * (5 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card)
        = ∑ α ∈ S, 3 ^ k * 5 ^ k * (Bc (PS α) (2 * α) k).card := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
      _ ≤ ∑ α ∈ S, 2 * 8 ^ k * (2 ^ α * 3 ^ (k - α)) := by
          apply Finset.sum_le_sum
          intro α hα
          rw [hS, Finset.mem_filter, Finset.mem_range] at hα
          have h := stratum_bound α hα.2 k
          have e : 3 ^ k = 3 ^ (k - α) * 3 ^ α := by
            rw [← pow_add]; congr 1; omega
          calc 3 ^ k * 5 ^ k * (Bc (PS α) (2 * α) k).card
              = 3 ^ (k - α) * (3 ^ α * 5 ^ k * (Bc (PS α) (2 * α) k).card) := by rw [e]; ring
            _ ≤ 3 ^ (k - α) * (2 * 2 ^ α * 8 ^ k) := Nat.mul_le_mul_left _ h
            _ = 2 * 8 ^ k * (2 ^ α * 3 ^ (k - α)) := by ring
      _ ≤ ∑ α ∈ Finset.range k, 2 * 8 ^ k * (2 ^ α * 3 ^ (k - α)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * 8 ^ k * ∑ α ∈ Finset.range k, 2 ^ α * 3 ^ (k - α) := by rw [Finset.mul_sum]
      _ ≤ 2 * 8 ^ k * 3 ^ (k + 1) := Nat.mul_le_mul_left _ (by have := geom_aux k; omega)
      _ = 3 ^ k * (6 * 8 ^ k) := by ring
  have h1 : (Bodd k).card ≤ 1 + (Bc PB 12 k).card + ∑ α ∈ S, (Bc (PS α) (2 * α) k).card := by
    rw [Finset.card_singleton] at hu2
    omega
  have h58 : (5 : ℕ) ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
  calc 5 ^ k * (Bodd k).card
      ≤ 5 ^ k * (1 + (Bc PB 12 k).card + ∑ α ∈ S, (Bc (PS α) (2 * α) k).card) :=
        Nat.mul_le_mul_left _ h1
    _ = 5 ^ k + 5 ^ k * (Bc PB 12 k).card + 5 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card := by ring
    _ ≤ 8 ^ k + 2 ^ 25 * 8 ^ k + 6 * 8 ^ k := by omega
    _ = (2 ^ 25 + 7) * 8 ^ k := by ring

end NormalNumbers.BorelClass.SquareWindow
