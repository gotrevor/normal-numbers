/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.NinePhaseKeys
import NormalNumbers.AdderEndgame

/-!
# Irrationality alone forces the 208 cycles-only keys to recur, for every irrational `x` ♾️

For a key `(w₁, w₃, w₅)` among the 208 cycles-only keys
(`NinePhaseKeys.keys208`) and **every irrational `x`**, one of `w₁` in `x`, `w₃` in `3x`, `w₅` in
`5x` occurs at arbitrarily late positions (`irrational_recurrence`, `irrational_trio_208`).

Proof: an avoider on `[N, ∞)` walks the 120-cell graph of `x` (`NinePhaseKeys` walk, now for
any real `x`); its phase never increases, so it is eventually constant (`eventually_const`).  An
even constant phase cannot last `121` cells (`NinePhaseKeys.even_len`); an odd one makes the
binary digits of `x` eventually `60`-periodic (`NinePhaseKeys.odd_per`), so `x` is rational
(`Adder.not_irrational_of_periodic_digits`).

`zero_control`: the rational `x = 0` avoids the certified key `(1, 1, 1)` forever, so the
irrationality hypothesis is used.

**Weight.**  Unconditional and for EVERY irrational `x`: the obstruction for these 208 keys is
irrationality alone, nothing specific to `√2` or to algebraic numbers.  It is qualitative (no
window length; for `√2` the windows are `SevenPhaseKeys.trio_202` / `NinePhaseKeys.trio_208`).
The converse half (each of the other 304 keys has an irrational avoider, via
loop pairs) is NOT formalized here.  No novelty claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.IrrationalKeys

open NormalNumbers TriplePin DepthOneKeys NinePhaseKeys

/-- Avoiding the key at `n` puts the cell of `x` in the allowed set (any real `x`). -/
theorem allowed_of_avoid {x : ℝ} {w : ℕ × ℕ × ℕ} {n : ℕ}
    (h1 : ¬ OccursAt 2 x (word3 w.1) n)
    (h3 : ¬ OccursAt 2 (3 * x) (word3 w.2.1) n)
    (h5 : ¬ OccursAt 2 (5 * x) (word3 w.2.2) n) :
    allowed w (cell x n) = true := by
  have o1 := occurs_code (m := 1) (Or.inl rfl) x n
  have o3 := occurs_code (m := 3) (Or.inr (Or.inl rfl)) x n
  have o5 := occurs_code (m := 5) (Or.inr (Or.inr rfl)) x n
  unfold allowed
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨fun h => h1 ?_, fun h => h3 ?_⟩, fun h => h5 ?_⟩
  · rw [← h]; simpa using o1
  · rw [← h]; simpa using o3
  · rw [← h]; simpa using o5

/-- A function that never increases from `N` on is eventually constant. -/
theorem eventually_const {N : ℕ} {φ : ℕ → ℕ} (hmono : ∀ n, N ≤ n → φ (n + 1) ≤ φ n) :
    ∃ M, N ≤ M ∧ ∀ n, M ≤ n → φ n = φ M := by
  classical
  have hle : ∀ a, N ≤ a → ∀ n, a ≤ n → φ n ≤ φ a := by
    intro a ha n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hmono n (by omega)).trans ih
  have hex : ∃ v, ∃ n, N ≤ n ∧ φ n = v := ⟨φ N, N, le_rfl, rfl⟩
  obtain ⟨M, hM, hMv⟩ := Nat.find_spec hex
  refine ⟨M, hM, fun n hn => ?_⟩
  have h1 := hle M hM n hn
  have h2 : Nat.find hex ≤ φ n := Nat.find_min' hex ⟨n, by omega, rfl⟩
  omega

/-- **A nine-phase-certified key cannot be avoided forever by an irrational number.** -/
theorem not_avoid_forever {x : ℝ} (hx : Irrational x) {w : ℕ × ℕ × ℕ} {d : List ℕ}
    (C : Cert9 w d) {N : ℕ} (H : ∀ n, N ≤ n → allowed w (cell x n) = true) : False := by
  have HE : ∀ E, ∀ n, N ≤ n → n < E → allowed w (cell x n) = true := fun _ n h _ => H n h
  obtain ⟨M, hM, hconst⟩ := eventually_const (N := N) (φ := fun n => ph9 d (cell x n))
    (fun n hn => ph_mono C (HE (n + 2)) hn (by omega))
  rcases Nat.even_or_odd (ph9 d (cell x M)) with he | ho
  · have := even_len C (HE (M + 121)) (s := M) (e := M + 121) (q := ph9 d (cell x M)) hM le_rfl
      (Nat.even_iff.1 he) (fun n h1 _ => hconst n h1)
    omega
  · apply Adder.not_irrational_of_periodic_digits x M 60 (by norm_num) _ hx
    intro m hm
    exact odd_per C (HE (m + 61)) (s := M) (e := m + 61) (q := ph9 d (cell x M)) hM le_rfl
      (Nat.odd_iff.1 ho) (fun n h1 _ => hconst n h1) m hm (by omega)

/-- **Every irrational `x` and every certified key: a hit at arbitrarily late positions.** -/
theorem irrational_recurrence : ∀ p ∈ nine208, ∀ x : ℝ, Irrational x → ∀ N : ℕ, ∃ n, N ≤ n ∧
    (OccursAt 2 x (word3 p.1.1) n ∨ OccursAt 2 (3 * x) (word3 p.1.2.1) n ∨
      OccursAt 2 (5 * x) (word3 p.1.2.2) n) := by
  intro p hp x hx N
  by_contra hno
  push Not at hno
  exact not_avoid_forever hx (cert9_of (List.all_eq_true.1 NinePhaseKeys.all_certs p hp)) (N := N)
    fun n hn => allowed_of_avoid (hno n hn).1 (hno n hn).2.1 (hno n hn).2.2

/-- **The 208 cycles-only trio keys recur in `x, 3x, 5x` for every irrational `x`.** -/
theorem irrational_trio_208 : ∀ w ∈ keys208, ∀ x : ℝ, Irrational x → ∀ N : ℕ, ∃ n, N ≤ n ∧
    (OccursAt 2 x (word3 w.1) n ∨ OccursAt 2 (3 * x) (word3 w.2.1) n ∨
      OccursAt 2 (5 * x) (word3 w.2.2) n) := by
  intro w hw x hx N
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact irrational_recurrence p hp x hx N

/-- At one position only one triple occurs. -/
theorem word3_unique {x : ℝ} {n t t' : ℕ} (ht : t < 8) (ht' : t' < 8)
    (h : OccursAt 2 x (word3 t) n) (h' : OccursAt 2 x (word3 t') n) : t = t' := by
  have hw : word3 t = word3 t' :=
    List.ext_getElem rfl fun j hj hj' => (h j hj).symm.trans (h' j hj')
  rw [← blockNatVal_word3 ht, ← blockNatVal_word3 ht', hw]

/-- **Control: irrationality is needed.**  The rational `x = 0` avoids the certified key
`(1, 1, 1)` forever (all three streams read `000`). -/
theorem zero_control : ((1, 1, 1) : ℕ × ℕ × ℕ) ∈ keys208 ∧ ∀ n, ¬ OccursAt 2 0 (word3 1) n ∧
    ¬ OccursAt 2 (3 * 0) (word3 1) n ∧ ¬ OccursAt 2 (5 * 0) (word3 1) n := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  have hc : cell 0 n = 0 := by simp [cell]
  have z : OccursAt 2 0 (word3 0) n := by
    have := occurs_code (m := 1) (Or.inl rfl) 0 n
    rw [hc, show code 1 0 = 0 from rfl] at this
    simpa using this
  rw [mul_zero, mul_zero]
  have hne : ¬ OccursAt 2 0 (word3 1) n := fun h1 =>
    absurd (word3_unique (by norm_num) (by norm_num) h1 z) (by norm_num)
  exact ⟨hne, hne, hne⟩

end NormalNumbers.SqrtTwoRoutes.IrrationalKeys
