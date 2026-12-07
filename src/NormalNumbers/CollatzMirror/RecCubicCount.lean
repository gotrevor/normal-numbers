/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicBounded

/-!
# The shifted cubic stratum: the per-pair count (lane G, lap 43)

Port of `Cubic7` to shift `M` (the node `RecCubic7Bounded`, `M = L + 1`).  A polynomial with the
zoom shape at shift `M` is `3^M G` with `G` of shift-`0` shape (`shapeAt_scale`); its roots
mod `3^{n+1}` below `3^n` are the roots of `G` mod `3^{n−M+1}`, and since `G(s) mod 3^{N+1}`
depends only on `s mod 3^N` (`shape0_eval_periodic`), each root class below `3^{n−M}` repeats
`3^M` times (`card_filter_range_mul`).

* `card_filter_range_mul`: counting a periodic predicate over `k` periods.
* `shape0_eval_periodic`: `3^{N+2} ∣ G(s + 3^N y) − G(s)` for a shift-`0` shape.
* **`card_rootSet_scale`**: `#rootSet (3^M G) n (n+1) = 3^M · #rootSet G (n−M) (n−M+1)`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-- Counting a predicate of period `m` over `k` periods. -/
theorem card_filter_range_mul {P : ℕ → Prop} [DecidablePred P] {m : ℕ}
    (hP : ∀ s, P (s + m) ↔ P s) (k : ℕ) :
    ((range (m * k)).filter P).card = k * ((range m).filter P).card := by
  have hPj : ∀ j s, P (s + m * j) ↔ P s := by
    intro j
    induction j with
    | zero => intro s; simp
    | succ j ih => intro s; rw [mul_add, mul_one, ← add_assoc, hP, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, range_add_eq_union, filter_union, card_union_of_disjoint, ih,
      filter_map, card_map]
    · have : ((range m).filter (P ∘ addLeftEmbedding (m * k))) = (range m).filter P := by
        refine filter_congr fun s _ => ?_
        simp only [Function.comp_apply, addLeftEmbedding_apply]
        rw [add_comm, hPj]
      rw [this]; ring
    · refine disjoint_filter_filter ?_
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_range] at hx
      simp only [mem_map, mem_range, addLeftEmbedding_apply] at hx'
      obtain ⟨y, -, rfl⟩ := hx'
      omega

/-- A shift-`0` shape is `3^{N+1}`-periodic with period `3^N` (in fact mod `3^{N+2}`). -/
theorem shape0_eval_periodic {G : ℤ[X]} (hG : ShapeAt 0 G) (N : ℕ) (s y : ℤ) :
    (3 : ℤ) ^ (N + 2) ∣ G.eval (s + 3 ^ N * y) - G.eval s := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h9 : (3 : ℤ) ^ 2 ∣ G.coeff k := by
      have := hG k
      exact dvd_trans (pow_dvd_pow 3 (by omega)) this
    have hd : (3 : ℤ) ^ N ∣ (s + 3 ^ N * y) ^ k - s ^ k := by
      have := sub_dvd_pow_sub_pow (s + 3 ^ N * y) s k
      rw [show s + 3 ^ N * y - s = 3 ^ N * y by ring] at this
      exact dvd_trans (dvd_mul_right _ _) this
    rw [← mul_sub, pow_add, mul_comm ((3 : ℤ) ^ N)]
    exact mul_dvd_mul h9 hd

/-- **The per-pair count at shift `M` is `3^M` times the shift-`0` count at depth `n − M`.** -/
theorem card_rootSet_scale {M n : ℕ} {G : ℤ[X]} (hG : ShapeAt 0 G) (hMn : M ≤ n) :
    (rootSet (C ((3 : ℤ) ^ M) * G) n (n + 1)).card =
      3 ^ M * (rootSet G (n - M) (n - M + 1)).card := by
  set N := n - M with hN
  have h1 : rootSet (C ((3 : ℤ) ^ M) * G) n (n + 1) =
      (range (3 ^ N * 3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ (N + 1) ∣ G.eval (s : ℤ)) := by
    unfold rootSet
    rw [← pow_add, show N + M = n by omega]
    refine filter_congr fun s _ => ?_
    rw [show n + 1 = M + (N + 1) by omega, dvd_eval_scale_iff]
  rw [h1, card_filter_range_mul (fun s => ?_) (3 ^ M)]
  · rfl
  · push_cast
    have := shape0_eval_periodic hG N (s : ℤ) 1
    rw [mul_one] at this
    constructor
    · intro h
      have := dvd_sub h (dvd_trans (pow_dvd_pow 3 (by omega)) this)
      simpa using this
    · intro h
      have := dvd_add h (dvd_trans (pow_dvd_pow 3 (by omega)) this)
      simpa using this

end NormalNumbers.CollatzMirror.Sibling
