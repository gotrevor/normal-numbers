/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionCombination

/-!
# Both letter counts and full repetition bounds still permit sparse transitions

The bit on `[2^m,2^(m+1))` alternates with `m`. Both letters have positive lower
prefix density, every periodic window satisfies the algebraic-shaped exponent
bound, but there are only logarithmically many transitions. This is a control for
an implication between sequence estimates, not an algebraic-seed counterexample.
-/

namespace NormalNumbers.ConjugateDrift.CollatzTransitionBalanced

open Finset
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzTransitionCombination

/-- Constant on each dyadic block, alternating between successive blocks. -/
def geometric (n : ℕ) : Bool := decide (Nat.log 2 n % 2 = 0)

theorem geometric_block {m n : ℕ} (hlo : 2 ^ m ≤ n) (hhi : n < 2 ^ (m + 1)) :
    geometric n = decide (m % 2 = 0) := by
  unfold geometric
  rw [Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]

/-- Every change occurs at a positive power of two. -/
theorem geometric_change_power {n : ℕ} (h : geometric (n + 1) ≠ geometric n) :
    pow2 (n + 1) = true := by
  by_cases hn : n = 0
  · subst n
    exact (pow2_iff _).mpr ⟨0, rfl⟩
  · apply (pow2_iff _).mpr
    have hlog : Nat.log 2 n ≠ Nat.log 2 (n + 1) := by
      intro he
      exact h (by simp only [geometric, he])
    have hp : 2 ^ Nat.log 2 (n + 1) = n + 1 := by
      by_contra hne
      exact hlog ((Nat.log_eq_log_succ_iff 2 hn).mpr hne)
    exact ⟨_, hp.symm⟩

/-- Every dyadic boundary above one is an actual change of bit. -/
theorem geometric_boundary (m : ℕ) :
    geometric (2 ^ (m + 1)) ≠ geometric (2 ^ (m + 1) - 1) := by
  have hp : 0 < 2 ^ m := by positivity
  have hleft : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ]; omega
  have hright : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [geometric_block hleft hright]
  rw [geometric_block (le_refl (2 ^ (m + 1)))
    (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : m + 1 < m + 1 + 1))]
  have hm : m % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [ne_eq, decide_eq_decide]
  omega

/-- A periodic window can copy a change at most once: three copied dyadic
boundaries would be three powers of two in arithmetic progression. -/
theorem geometric_periodic_length {u v ℓ : ℕ} (hv : 0 < v)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → geometric (k + v) = geometric k) :
    ℓ ≤ u + 2 * v + 2 := by
  by_contra hnot
  let m := Nat.log 2 (u + 1)
  let p := 2 ^ (m + 1)
  have hlow : u + 1 < p := Nat.lt_pow_succ_log_self (by omega) _
  have hhigh : p ≤ 2 * (u + 1) := by
    dsimp [p, m]
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : u + 1 ≠ 0)
    omega
  have hpend : p + 2 * v < u + ℓ := by omega
  have hchange : geometric p ≠ geometric (p - 1) := geometric_boundary m
  have hchange1 : geometric (p + v) ≠ geometric (p + v - 1) := by
    rw [hper p (by omega) (by omega),
      show p + v - 1 = (p - 1) + v by omega,
      hper (p - 1) (by omega) (by omega)]
    exact hchange
  have hchange2 : geometric (p + 2 * v) ≠ geometric (p + 2 * v - 1) := by
    rw [show p + 2 * v = (p + v) + v by omega,
      hper (p + v) (by omega) (by omega),
      show p + v + v - 1 = (p + v - 1) + v by omega,
      hper (p + v - 1) (by omega) (by omega)]
    exact hchange1
  have hp1 : pow2 (p + v) = true := by
    have he : p + v - 1 + 1 = p + v := by omega
    have := geometric_change_power (n := p + v - 1) (by simpa only [he] using hchange1)
    simpa only [he] using this
  have hp2 : pow2 (p + 2 * v) = true := by
    have he : p + 2 * v - 1 + 1 = p + 2 * v := by omega
    have := geometric_change_power (n := p + 2 * v - 1) (by simpa only [he] using hchange2)
    simpa only [he] using this
  obtain ⟨j, hj⟩ := (pow2_iff _).mp hp1
  obtain ⟨k, hk⟩ := (pow2_iff _).mp hp2
  exact no_three_powers hv (i := m + 1) (j := j) (k := k) (by omega) (by omega)

/-- The full Liouville-shaped estimate holds with `D=2` and `K=34`. -/
@[blueprint (title := "Alternating geometric runs satisfy the full periodic-window bound")]
theorem full_periodic_window_bound_geometric :
    ∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → geometric (k + v) = geometric k) →
      17 * (u + ℓ) ≤ 27 * D * (u + v) + K := by
  refine ⟨2, 34, fun u v ℓ hv _ hper => ?_⟩
  have := geometric_periodic_length hv hper
  omega

/-- A completed dyadic block contributes its entire length to its bit count. -/
theorem geometric_block_count {m N : ℕ} (hN : 2 ^ (m + 1) ≤ N) :
    2 ^ m ≤ ((Ico 0 N).filter (fun k => geometric k = decide (m % 2 = 0))).card := by
  have hs : Ico (2 ^ m) (2 ^ (m + 1)) ⊆
      (Ico 0 N).filter (fun k => geometric k = decide (m % 2 = 0)) := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, hhi.trans_le hN⟩,
      geometric_block hlo hhi⟩
  have hc := card_le_card hs
  simp only [Nat.card_Ico, pow_succ] at hc
  omega

/-- Each bit has a positive lower prefix density. The last two completed dyadic
blocks have opposite bits, and each has at least one eighth of the current cutoff. -/
@[blueprint (title := "Both bits in the geometric-run control have linear prefix counts")]
theorem geometric_letter_linear (N : ℕ) (a : Bool) :
    N ≤ 3 + 8 * ((Ico 0 N).filter (fun k => geometric k = a)).card := by
  by_cases hN : N < 4
  · omega
  have hlog : 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by omega : 1 < 2) (by norm_num; omega)
  let m := Nat.log 2 N - 2
  have hm : m + 2 = Nat.log 2 N := by dsimp [m]; omega
  have hpow : 2 ^ (m + 2) ≤ N := by
    rw [hm]
    exact Nat.pow_log_le_self 2 (by omega)
  have hupper : N < 8 * 2 ^ m := by
    have ht := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
    rw [← hm, Nat.succ_eq_add_one, show m + 2 + 1 = m + 3 by omega, pow_add] at ht
    norm_num at ht
    omega
  have hsmall : 2 ^ (m + 1) ≤ N :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m + 1 ≤ m + 2)).trans hpow
  by_cases ha : decide (m % 2 = 0) = a
  · have hc := geometric_block_count hsmall
    rw [ha] at hc
    omega
  · have ha' : decide ((m + 1) % 2 = 0) = a := by
      have hmod : m % 2 < 2 := Nat.mod_lt _ (by omega)
      cases a <;> simp_all <;> omega
    have hc := geometric_block_count (m := m + 1) (N := N) (by simpa [Nat.add_assoc] using hpow)
    rw [ha', pow_succ] at hc
    omega

/-- The stronger linear bound supplies a common polynomial inverse bound for
both the one count and the zero count, with exponent one. -/
theorem polynomial_both_letters_bound_geometric :
    ∃ D L c : ℕ, ∀ N,
      N ≤ L + c * (ones geometric 0 N + 1) ^ D ∧
      N ≤ L + c * (ones (fun k => !geometric k) 0 N + 1) ^ D := by
  refine ⟨1, 3, 8, fun N => ?_⟩
  have htrue := geometric_letter_linear N true
  have hfalse := geometric_letter_linear N false
  have hz : ones (fun k => !geometric k) 0 N =
      ((Ico 0 N).filter (fun k => geometric k = false)).card := by
    simp [ones]
  change N ≤ 3 + 8 * (ones geometric 0 N + 1) ^ 1 ∧ _
  rw [pow_one, pow_one, hz]
  change N ≤ 3 + 8 * (((Ico 0 N).filter (fun k => geometric k = true)).card + 1) ∧ _
  omega

/-- Every rise ends at a distinct power of two, including the endpoint `2^m`. -/
theorem zeroOneCount_geometric_le (m : ℕ) : zeroOneCount geometric (2 ^ m) ≤ m + 1 := by
  let s := ((range (2 ^ m)).filter
    (fun i => geometric i = false ∧ geometric (i + 1) = true))
  have hsub : s.image (fun k => k + 1) ⊆ (range (m + 1)).image (fun i => 2 ^ i) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hj, hb0, hb1⟩ := mem_filter.mp hj
    have hp := geometric_change_power (n := j) (by rw [hb0, hb1]; decide)
    obtain ⟨i, hi⟩ := (pow2_iff _).mp hp
    apply mem_image.mpr
    refine ⟨i, ?_, hi.symm⟩
    have hle : 2 ^ i ≤ 2 ^ m := by have := mem_range.mp hj; omega
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun k : ℕ => k + 1) s := by
    intro i hi j hj he
    change i + 1 = j + 1 at he
    omega
  calc zeroOneCount geometric (2 ^ m) = s.card := rfl
    _ = (s.image (fun k => k + 1)).card := (card_image_of_injOn hinj).symm
    _ ≤ ((range (m + 1)).image (fun i => 2 ^ i)).card := card_le_card hsub
    _ ≤ m + 1 := card_image_le.trans (by simp)

/-- No inverse polynomial of the transition count bounds the cutoff. -/
theorem no_polynomial_transition_bound_geometric :
    ∀ D L c : ℕ, ∃ N : ℕ, L + c * (zeroOneCount geometric N + 1) ^ D < N := by
  intro D L c
  obtain ⟨m, hm⟩ := exists_pow_lt D L (c * 2 ^ D)
  refine ⟨2 ^ m, lt_of_le_of_lt ?_ hm⟩
  have hcount := zeroOneCount_geometric_le m
  have hp : (zeroOneCount geometric (2 ^ m) + 1) ^ D ≤ (2 * (m + 1)) ^ D :=
    Nat.pow_le_pow_left (by omega) D
  have hmul := Nat.mul_le_mul_left c hp
  rw [mul_pow] at hmul
  nlinarith

/-- Even the full periodic-window estimate together with polynomial inverse
bounds for BOTH bits does not imply a polynomial inverse transition bound. -/
@[blueprint (title := "Symmetric letter growth and full repetition bounds do not force polynomial transition growth")]
theorem not_transition_polynomial_of_window_and_both_letters :
    ¬ ∀ b : ℕ → Bool,
      (∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
        17 * (u + ℓ) ≤ 27 * D * (u + v) + K) →
      (∃ D L c : ℕ, ∀ N,
        N ≤ L + c * (ones b 0 N + 1) ^ D ∧
        N ≤ L + c * (ones (fun k => !b k) 0 N + 1) ^ D) →
      ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D := by
  intro h
  obtain ⟨D, L, c, hc⟩ := h geometric full_periodic_window_bound_geometric
    polynomial_both_letters_bound_geometric
  obtain ⟨N, hN⟩ := no_polynomial_transition_bound_geometric D L c
  exact (not_le.mpr hN) (hc N)

end NormalNumbers.ConjugateDrift.CollatzTransitionBalanced
