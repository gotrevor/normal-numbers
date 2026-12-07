/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.RecD8Split

/-!
# The moved-target identity of the sub-recursion (lane G, lap 43)

For a pair `(p ++ a :: t, p ++ a' :: t')` with common prefix `p` (length `L`) and gap difference
`2e`, let `2e + a' = a + 2f`.  Then, in any commutative ring,

`K(p++a::t) − r^{2e} K(p++a'::t') = (1 − r^{2e})·K(p) + 3^{L+1}·r^{S_p + a + 1}·F_f(t, t')`,

where `F_f(t, t') = K(t) − r^{2f} K(t')` is the collision value of the **tail pair** at gap `f`
(`moved_target`; mirror `moved_target_mirror` when `a = 2e + a' + 2f`).  So a root of the full pair
is a root of the tail pair's own collision problem at gap `f` with the **moved target**
`−(1 − r^{2e}) K(p) / (3^{L+1} r^{S_p+a+1})`, a function of the prefix data only.  At the residue
level `L = v_3 e − 2` the target has valuation `2`, the same as `1 − r^{2f}` (`v_3 f = 1`), which
is why the `v = 1` stratum `Deep8`, empty for the pure tail problem, is inhabited in `RecD8`.

* `moved_target`, `moved_target_mirror`: the identity in a commutative ring.
* `pairPolyY_moved_target`: the polynomial form (`r = Y + 2`), with `pairPolyY f t t'`.
* `pairPolyS_moved_target`: the disk form (`r = 2 + 9s`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-- **The moved-target identity.** -/
theorem moved_target {R : Type*} [CommRing R] (r : R) {e f a a' : ℕ} (hf : 2 * e + a' = a + 2 * f)
    (p t t' : List ℕ) :
    wordVal r (p ++ a :: t) - r ^ (2 * e) * wordVal r (p ++ a' :: t') =
      (1 - r ^ (2 * e)) * wordVal r p +
        3 ^ (p.length + 1) * r ^ (letterSum p + a + 1) *
          (wordVal r t - r ^ (2 * f) * wordVal r t') := by
  have hp : r ^ (2 * e) * r ^ (a' + 1) = r ^ (a + 1) * r ^ (2 * f) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [wordVal_append, wordVal_append]
  simp only [wordVal]
  rw [pow_succ, pow_add, pow_add]
  linear_combination (-(3 : R) ^ p.length * 3 * r ^ letterSum p * wordVal r t') * hp

/-- **The moved-target identity, mirror case** `a = 2e + a' + 2f`. -/
theorem moved_target_mirror {R : Type*} [CommRing R] (r : R) {e f a a' : ℕ}
    (hf : a = 2 * e + a' + 2 * f) (p t t' : List ℕ) :
    wordVal r (p ++ a :: t) - r ^ (2 * e) * wordVal r (p ++ a' :: t') =
      (1 - r ^ (2 * e)) * wordVal r p -
        3 ^ (p.length + 1) * r ^ (letterSum p + 2 * e + a' + 1) *
          (wordVal r t' - r ^ (2 * f) * wordVal r t) := by
  have hp : r ^ (a + 1) = r ^ (2 * e) * r ^ (a' + 1) * r ^ (2 * f) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [wordVal_append, wordVal_append]
  simp only [wordVal]
  rw [pow_succ, pow_add, pow_add, pow_add]
  linear_combination ((3 : R) ^ p.length * 3 * r ^ letterSum p * wordVal r t) * hp

/-- **Polynomial form** (`r = Y + 2`). -/
theorem pairPolyY_moved_target {e f a a' : ℕ} (hf : 2 * e + a' = a + 2 * f) (p t t' : List ℕ) :
    pairPolyY e (p ++ a :: t) (p ++ a' :: t') =
      (1 - (X + C 2) ^ (2 * e)) * wordVal (X + C 2 : ℤ[X]) p +
        C ((3 : ℤ) ^ (p.length + 1)) * ((X + C 2) ^ (letterSum p + a + 1) * pairPolyY f t t') := by
  unfold pairPolyY
  rw [moved_target _ hf, map_pow, show (C (3 : ℤ)) = 3 from rfl]
  ring

/-- **Disk form** (`r = 2 + 9s`). -/
theorem pairPolyS_moved_target {e f a a' : ℕ} (hf : 2 * e + a' = a + 2 * f) (p t t' : List ℕ)
    (s : ℤ) :
    (pairPolyS e (p ++ a :: t) (p ++ a' :: t')).eval s =
      (1 - (2 + 9 * s) ^ (2 * e)) * wordVal (2 + 9 * s) p +
        3 ^ (p.length + 1) * (2 + 9 * s) ^ (letterSum p + a + 1) *
          (pairPolyS f t t').eval s := by
  rw [eval_pairPolyS, eval_pairPolyS, moved_target _ hf]

/-! ### Valuations on the disk -/

/-- `v_3(1 − r^{2e}) = v_3 e + 1` exactly on the disk `r = 2 + 9s`. -/
theorem one_sub_disk_pow_exact (s : ℤ) {v q : ℕ} (hq : ¬ 3 ∣ q) :
    ∃ u : ℤ, 1 - (2 + 9 * s) ^ (2 * (3 ^ v * q)) = 3 ^ (v + 1) * u ∧ ¬ (3 : ℤ) ∣ u := by
  set x : ℤ := (2 + 9 * s) ^ 2 with hx
  set w : ℤ := 1 + 12 * s + 27 * s ^ 2 with hw
  have hxw : x - 1 = 3 * w := by rw [hx, hw]; ring
  have hx1 : (3 : ℤ) ∣ x - 1 := ⟨w, hxw⟩
  obtain ⟨m, hm, hm3⟩ := lte_three_pow_mod hx1 (show (3 : ℤ) ∣ (1 : ℤ) - 1 by norm_num) v
  rw [one_pow] at hm
  set y : ℤ := x ^ 3 ^ v with hy
  have hy1 : y - 1 = 3 ^ (v + 1) * (w * m) := by rw [hm, hxw]; ring
  have hy3 : (3 : ℤ) ∣ y - 1 := by
    rw [hy1, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  set g : ℤ := ∑ i ∈ range q, y ^ i with hg
  have hgq : (3 : ℤ) ∣ g - q := by
    have : g - q = ∑ i ∈ range q, (y ^ i - 1) := by
      rw [hg, sum_sub_distrib]; simp
    rw [this]
    exact dvd_sum fun i _ => by
      have := sub_dvd_pow_sub_pow y 1 i
      rw [one_pow] at this
      exact dvd_trans hy3 this
  have hpow : (2 + 9 * s) ^ (2 * (3 ^ v * q)) = y ^ q := by
    rw [hy, hx, ← pow_mul, ← pow_mul]
  refine ⟨-(w * m * g), ?_, ?_⟩
  · have hgs : (y - 1) * g = y ^ q - 1 := mul_geom_sum y q
    rw [hpow]
    linear_combination hgs - g * hy1
  · intro h3
    rw [dvd_neg] at h3
    have hw3 : (3 : ℤ) ∣ w - 1 := ⟨4 * s + 9 * s ^ 2, by rw [hw]; ring⟩
    have hq3 : ¬ (3 : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq
    -- `w m g ≡ q mod 3`
    have : (3 : ℤ) ∣ w * m * g - q := by
      have e1 : w * m * g - q = (w - 1) * m * g + (m - 1) * g + (g - q) := by ring
      rw [e1]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw3 _) _)
        (dvd_mul_of_dvd_left hm3 _)) hgq
    exact hq3 (by have := dvd_sub h3 this; simpa using this)

theorem wordVal_int_one_add (r : ℤ) : ∀ w : List ℕ, ∃ m : ℤ, wordVal r w = 1 + 3 * m
  | [] => ⟨0, by simp [wordVal]⟩
  | a :: w => ⟨r ^ (a + 1) * wordVal r w, by rw [wordVal]; ring⟩

theorem not_three_dvd_wordVal_int (r : ℤ) (w : List ℕ) : ¬ (3 : ℤ) ∣ wordVal r w := by
  obtain ⟨m, hm⟩ := wordVal_int_one_add r w
  rw [hm]; omega

/-- **The tail pair at a root of the residue level.**  If `e = 3^{L+2} q` (`3 ∤ q`), the words
share a prefix of length `L`, `2e + a' = a + 2f`, and `s` is a collision root of the full pair
mod `3^{n+1}` with `L + 3 ≤ n`, then the tail pair's collision value at gap `f` has valuation
exactly `2` at `s`: the root is a root of the tail problem with the moved target, never of the
tail problem itself. -/
@[blueprint (title := "Zoom sub-recursion, residue level: at every collision root the tail pair's own collision value has 3-adic valuation exactly 2 (the moved target)")]
theorem tail_val_two_of_root {L q e f a a' n : ℕ} (hq : ¬ 3 ∣ q) (he : e = 3 ^ (L + 2) * q)
    (hf : 2 * e + a' = a + 2 * f) {p t t' : List ℕ} (hp : p.length = L) (hn : L + 3 ≤ n)
    {s : ℤ} (hroot : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e (p ++ a :: t) (p ++ a' :: t')).eval s) :
    (3 : ℤ) ^ 2 ∣ (pairPolyS f t t').eval s ∧ ¬ (3 : ℤ) ^ 3 ∣ (pairPolyS f t t').eval s := by
  obtain ⟨u, hu, hu3⟩ := one_sub_disk_pow_exact s (v := L + 2) hq
  rw [← he] at hu
  rw [pairPolyS_moved_target hf, hu, hp] at hroot
  set G := (pairPolyS f t t').eval s
  set W := wordVal (2 + 9 * s) p
  set B := (2 + 9 * s) ^ (letterSum p + a + 1)
  have hW := not_three_dvd_wordVal_int (2 + 9 * s) p
  have hB := not_three_dvd_disk_pow s (letterSum p + a + 1)
  have hF3 : (3 : ℤ) ^ (L + 3) ∣ 3 ^ (L + 2 + 1) * u * W + 3 ^ (L + 1) * B * G :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hroot
  have hBG : (3 : ℤ) ^ (L + 3) ∣ 3 ^ (L + 1) * (B * G) := by
    have h1 : (3 : ℤ) ^ (L + 3) ∣ 3 ^ (L + 2 + 1) * u * W :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _) _
    have := dvd_sub hF3 h1
    rw [add_sub_cancel_left] at this
    rw [← mul_assoc]; exact this
  have h9 : (3 : ℤ) ^ 2 ∣ B * G := by
    rw [show L + 3 = L + 1 + 2 by ring, pow_add] at hBG
    exact (mul_dvd_mul_iff_left (by positivity)).1 hBG
  have hcop : IsCoprime ((3 : ℤ) ^ 2) B :=
    IsCoprime.pow_left ((Int.prime_three.coprime_iff_not_dvd).2 hB)
  refine ⟨hcop.dvd_of_dvd_mul_left h9, fun h27 => ?_⟩
  have hF4 : (3 : ℤ) ^ (L + 4) ∣ 3 ^ (L + 2 + 1) * u * W + 3 ^ (L + 1) * B * G :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hroot
  have hG4 : (3 : ℤ) ^ (L + 4) ∣ 3 ^ (L + 1) * B * G := by
    rw [mul_assoc, show L + 4 = L + 1 + 3 by ring, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h27 _)
  have h4 := dvd_sub hF4 hG4
  rw [add_sub_cancel_right, show L + 2 + 1 = L + 3 by ring, mul_assoc,
    show L + 4 = L + 3 + 1 by ring, pow_succ] at h4
  have h3 : (3 : ℤ) ∣ u * W := (mul_dvd_mul_iff_left (by positivity)).1 h4
  rcases Int.prime_three.dvd_or_dvd h3 with h | h
  · exact hu3 h
  · exact hW h

end NormalNumbers.CollatzMirror.Sibling
