/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PlusOneGrid

/-!
# One-block grid width at most twice the order of `2` (direction H, small-order regime)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `split`: every `v < 2^T` is `a + 2c` with `a`, `c` having base-4 digits in `{0,1}`, `a < 2^T`,
  `2c < 2^T` (even bits and odd bits).
* `cover_of_dvd_sub`: if `h ∣ 2^T - 1` (`T ≥ 1`) every residue mod `h` is a legal `F < 2^(2T)`:
  `F = a + 2^(T+1) c ≡ a + 2c` since `2^T ≡ 1`; the zero bit at position `T` separates the blocks.
* `cover_of_dvd_add`: if `h ∣ 2^K + 1` (`K ≥ 1`) the same at width `2K`, from
  `PlusOneGrid.cover` (`2^K ≡ -1`).
* `cover_orderOf`: for odd `h`, width `2 · orderOf (2 : ZMod h)`.
* `count_of_dvd_sub`: counting form; a legal prefix `P < 2^m` above the blocks keeps a
  solution, so each residue has `≥ #{legal P < 2^m}` legal representatives below `2^(2T+1+m)`
  (loss against the mean `N/h` at most a factor `φ^(2T+1) / h`, up to constants).

**POSITIVE (kernel), elementary.**  One-block width `≤ 2 ord_h(2)` for every odd `h`.  This is
exactly the regime the Fourier stress test flags: a frequency whose doubling orbit
lingers near `0` lives on a modulus where `2` has small order, and there the cover is arithmetic.
Scope: when `ord_h(2)` is large (up to `h - 1`) this bound is useless; `O(log h)` one-block width
for every odd `h` stays OPEN.  The hoped-for split is major/minor arcs: small-order divisors of
`h` arithmetically, the rest by an exponential-sum saving (NOT proved; for a frequency with few
binary switches, whether its reduced denominator must have small order is unchecked, so the
split is itself open).
-/

namespace NormalNumbers.SqrtTwoRoutes.OrderGrid

open FibCover NafTriple SwitchGrid PlusOneGrid

/-- **Even/odd split.**  `v = a + 2c` with even-position `a < 2^T` and `2c < 2^T`. -/
theorem split (T : ℕ) : ∀ v : ℕ, v < 2 ^ T → ∃ a c : ℕ, Q4 a ∧ Q4 c ∧ a < 2 ^ T ∧
    2 * c < 2 ^ T ∧ a + 2 * c = v := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    match T, ih with
    | 0, _ =>
      intro v hv
      have : v = 0 := by simp at hv; omega
      exact ⟨0, 0, .zero, .zero, by norm_num, by norm_num, by simp [this]⟩
    | 1, _ =>
      intro v hv
      have hv1 : v ≤ 1 := by simp at hv; omega
      exact ⟨v, 0, by simpa using q4_step Q4.zero hv1, .zero, hv, by norm_num, by simp⟩
    | T + 2, ih =>
      intro v hv
      have hp : 2 ^ (T + 2) = 4 * 2 ^ T := by ring
      obtain ⟨a, c, ha, hc, ha2, hc2, he⟩ := ih T (by omega) (v / 4) (by omega)
      exact ⟨4 * a + v % 2, 4 * c + v / 2 % 2, q4_step ha (by omega), q4_step hc (by omega),
        by omega, by omega, by omega⟩

/-- **Cover when `2^T ≡ 1`.** -/
theorem cover_of_dvd_sub (h T : ℕ) (hT : 1 ≤ T) (hd : (h : ℤ) ∣ 2 ^ T - 1) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * T) ∧ (h : ℤ) ∣ (F : ℤ) - r := by
  have h2 : (1 : ℤ) < 2 ^ T := one_lt_pow₀ (by norm_num) (by omega)
  have hle : (h : ℤ) ≤ 2 ^ T - 1 := Int.le_of_dvd (by linarith) hd
  have hpos : (0 : ℤ) < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at hd; linarith
    · exact_mod_cast h0
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = r % h := ⟨(r % h).toNat,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')⟩
  have hvT : v < 2 ^ T := by
    have : (v : ℤ) < 2 ^ T := by rw [hv]; linarith [Int.emod_lt_of_pos r hpos]
    exact_mod_cast this
  obtain ⟨a, c, ha, hc, ha2, hc2, he⟩ := split T v hvT
  refine ⟨2 ^ (T + 1) * c + a, concat ha.fib hc.fib ha2, ?_, ?_⟩
  · have : 2 ^ (T + 1) * c + a < 2 ^ T * (2 * c + 1) := by rw [pow_succ]; nlinarith
    calc 2 ^ (T + 1) * c + a < 2 ^ T * (2 * c + 1) := this
      _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  · have hdef := Int.emod_def r h
    have hcast : ((a + 2 * c : ℕ) : ℤ) = v := by exact_mod_cast he
    have : ((2 ^ (T + 1) * c + a : ℕ) : ℤ) - r = 2 * c * (2 ^ T - 1) - h * (r / h) := by
      push_cast at hcast ⊢; rw [pow_succ]; linear_combination hcast + hv + hdef
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)

/-- **Cover when `2^K ≡ -1`.** -/
theorem cover_of_dvd_add (h K : ℕ) (hK : 1 ≤ K) (hd : (h : ℤ) ∣ 2 ^ K + 1) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * K) ∧ (h : ℤ) ∣ (F : ℤ) - r := by
  obtain ⟨F, hF, hl, hd'⟩ := PlusOneGrid.cover K hK r
  exact ⟨F, hF, hl, dvd_trans (by exact_mod_cast hd) hd'⟩

/-- **Width twice the order.**  For odd `h`, every residue mod `h` is a legal
`F < 2^(2 · ord_h(2))`. -/
theorem cover_orderOf (h : ℕ) (hh : Odd h) (r : ZMod h) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * orderOf (2 : ZMod h)) ∧ (F : ZMod h) = r := by
  have : NeZero h := ⟨hh.pos.ne'⟩
  have hc : Nat.Coprime 2 h := Nat.coprime_two_left.mpr hh
  set u := ZMod.unitOfCoprime 2 hc
  have hu : ((u : (ZMod h)ˣ) : ZMod h) = 2 := ZMod.coe_unitOfCoprime 2 hc
  have hord : orderOf (2 : ZMod h) = orderOf u := by
    rw [← hu]; exact orderOf_units
  have hT : 1 ≤ orderOf (2 : ZMod h) := by rw [hord]; exact orderOf_pos u
  have hpow : (2 : ZMod h) ^ orderOf (2 : ZMod h) = 1 := pow_orderOf_eq_one _
  have hd : (h : ℤ) ∣ 2 ^ orderOf (2 : ZMod h) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hpow]; ring
  obtain ⟨F, hF, hl, hd'⟩ := cover_of_dvd_sub h _ hT hd (r.val : ℤ)
  refine ⟨F, hF, hl, ?_⟩
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((r.val : ℕ) : ℤ) (F : ℤ) h).mpr hd'
  simpa using this.symm

open Classical in
/-- **Counting form.**  When `h ∣ 2^T - 1`, every residue mod `h` has at least as many legal
representatives below `2^(2T+1+m)` as there are legal labels below `2^m`: any legal prefix `P`
above the two blocks is completed by a block fixing the residue. -/
theorem count_of_dvd_sub (h T m : ℕ) (hT : 1 ≤ T) (hd : (h : ℤ) ∣ 2 ^ T - 1) (r : ℤ) :
    ((Finset.range (2 ^ m)).filter Fib).card ≤
      ((Finset.range (2 ^ (2 * T + 1 + m))).filter
        (fun F => Fib F ∧ (h : ℤ) ∣ (F : ℤ) - r)).card := by
  have hB := fun P : ℕ => cover_of_dvd_sub h T hT hd (r - 2 ^ (2 * T + 1) * P)
  choose B hBf hBl hBd using hB
  refine Finset.card_le_card_of_injOn (fun P => 2 ^ (2 * T + 1) * P + B P) ?_ ?_
  · intro P hP
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hP
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, concat (hBf P) hP.2 (hBl P), ?_⟩
    · have h1 : B P < 2 ^ (2 * T + 1) := lt_of_lt_of_le (hBl P)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : 2 ^ (2 * T + 1) * P + B P < 2 ^ (2 * T + 1) * (P + 1) := by nlinarith
      calc 2 ^ (2 * T + 1) * P + B P < 2 ^ (2 * T + 1) * (P + 1) := h2
        _ ≤ 2 ^ (2 * T + 1) * 2 ^ m := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (2 * T + 1 + m) := by rw [← pow_add]
    · have := hBd P
      have e : ((2 ^ (2 * T + 1) * P + B P : ℕ) : ℤ) - r =
          (B P : ℤ) - (r - 2 ^ (2 * T + 1) * P) := by push_cast; ring
      rw [e]; exact this
  · intro P _ Q _ hPQ
    have hlt : ∀ X, B X < 2 ^ (2 * T + 1) := fun X => lt_of_lt_of_le (hBl X)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpos : 0 < 2 ^ (2 * T + 1) := by positivity
    have e1 : (2 ^ (2 * T + 1) * P + B P) / 2 ^ (2 * T + 1) = P := by
      rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hlt P), zero_add]
    have e2 : (2 ^ (2 * T + 1) * Q + B Q) / 2 ^ (2 * T + 1) = Q := by
      rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hlt Q), zero_add]
    simp only at hPQ
    rw [← e1, ← e2, hPQ]

end NormalNumbers.SqrtTwoRoutes.OrderGrid
