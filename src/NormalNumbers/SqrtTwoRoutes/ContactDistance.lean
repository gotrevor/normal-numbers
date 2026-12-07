/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ContactEleven

/-!
# From bounded contact to a root-distance lower bound, for a fixed family

Read `ContactEleven.lean` and `FiveStageSpliceContact.lean`.  The argument follows a
three-way split (distance / specialization height / cylinder reading).

* `factor`: at a root `α` of `A Y² + B Y + C`, the value at `y` is `(y − α) (A (y + α) + B)`.
  This one-sided bound needs no division by `F_Y` and no derivative order.
* `low_order`: a rational polynomial with a nonzero coefficient below `v¹¹` is at least `κ v¹⁰` in
  absolute value on some `(0, δ)`.
* `bounded`: a rational polynomial is bounded on `[0, 1]`.
* **`distance_of_low`**: if the family composed with `Y` has a nonzero coefficient below `v¹¹`, then
  every real root `α` within `1` of `Y(v)` has `|Y(v) − α| ≥ κ v¹⁰` on `(0, δ)`.
* **`sparse_distance`**: for a nonzero degree-two family with no exact polynomial root, at the
  five-stage `sparse` value (any weakly ordered positions, any shapes, any `s ≠ 0`), via
  `ContactEleven.sparse_eleven`.
* `cylinder`: two reals in one dyadic interval of length `2^(−L)` are within `2^(−L)`, so the
  distance bound caps how long a root can share the walk value's dyadic cylinder.
* **`walk_distance`**: on the actual legal walk (`walk_eval`, dwells `u` times the positions,
  `v = 2^(−u)`), every root `β` of the family recentred at `14/15` and within `1` of the walk
  value is at least `κ 2^(−10u)` away, for all large `u`.
* **`walk_cylinder`**: such a root shares the walk value's length-`L` dyadic interval only for
  `L < 10u + c`; the walk itself has `71 + 13a + 2b + 13c + 4d` bits.
* `two_noroot` (positive instance): `Y² − 2` meets the hypotheses of `sparse_distance`.
* `teeth` (control): with an exact root (`Y²` at `Y = v¹¹`) no `κ v¹⁰` bound holds.

**Weight.**  Fixed family: `κ, δ` depend on the coefficients, positions and shapes.  No
conversion from the family parameter to integer height (the specialization-height lemma),
no `3x` HeightMenu normalization, and no claim that the root's expansion hits `11` anywhere: a
distance bound alone controls only one cylinder, not the surviving cylinders near the anchor.
-/

namespace NormalNumbers.SqrtTwoRoutes.ContactDistance
open Polynomial

theorem factor {A B C y α : ℝ} (root : A * α ^ 2 + B * α + C = 0) :
    A * y ^ 2 + B * y + C = (y - α) * (A * (y + α) + B) := by
  linear_combination root

theorem bounded (P : ℚ[X]) : ∃ M, ∀ v ∈ Set.Icc (0 : ℝ) 1, |aeval v P| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun v : ℝ => aeval v P) (Polynomial.continuous_aeval P).continuousOn
  exact ⟨M, fun v hv => by simpa [Real.norm_eq_abs] using hM v hv⟩

theorem low_order {P : ℚ[X]} (low : ∃ t < 11, P.coeff t ≠ 0) :
    ∃ κ > 0, ∃ δ > 0, ∀ v : ℝ, 0 < v → v < δ → κ * v ^ 10 ≤ |aeval v P| := by
  classical
  have ex : ∃ t, P.coeff t ≠ 0 := by obtain ⟨t, -, ht⟩ := low; exact ⟨t, ht⟩
  set k := Nat.find ex with hk
  have kle : k ≤ 10 := by
    obtain ⟨t, ht, hc⟩ := low
    have := Nat.find_min' ex hc; omega
  have below : ∀ d < k, P.coeff d = 0 := fun d hd => by
    by_contra h; exact Nat.find_min ex hd h
  obtain ⟨R, hR⟩ := (Polynomial.X_pow_dvd_iff).mpr below
  have r0 : R.coeff 0 = P.coeff k := by
    rw [hR, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have r0ne : (R.coeff 0 : ℝ) ≠ 0 := by
    rw [r0]; exact_mod_cast Nat.find_spec ex
  set c : ℝ := |(R.coeff 0 : ℝ)|
  have cpos : 0 < c := abs_pos.mpr r0ne
  have cont := (Polynomial.continuous_aeval (R := ℚ) (A := ℝ) R).continuousAt (x := 0)
  obtain ⟨δ, δpos, hδ⟩ := Metric.continuousAt_iff.mp cont (c / 2) (by linarith)
  have at0 : aeval (0 : ℝ) R = R.coeff 0 := by
    simp [aeval_def, eval₂_at_zero]
  refine ⟨c / 2, by linarith, min δ 1, lt_min δpos one_pos, fun v v0 vδ => ?_⟩
  have vd : dist v 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos v0]; exact lt_of_lt_of_le vδ (min_le_left _ _)
  have close := hδ vd
  rw [Real.dist_eq, at0] at close
  have big : c / 2 ≤ |aeval v R| := by
    have := abs_sub_abs_le_abs_sub (R.coeff 0 : ℝ) (aeval v R)
    rw [abs_sub_comm] at this; linarith
  have v1 : v ≤ 1 := le_trans (le_of_lt vδ) (min_le_right _ _)
  have pw : v ^ 10 ≤ v ^ k := pow_le_pow_of_le_one v0.le v1 kle
  have ev : aeval v P = v ^ k * aeval v R := by rw [hR]; simp
  rw [ev, abs_mul, abs_of_pos (pow_pos v0 k)]
  calc c / 2 * v ^ 10 ≤ c / 2 * v ^ k := by gcongr
    _ ≤ |aeval v R| * v ^ k := by gcongr
    _ = v ^ k * |aeval v R| := by ring

theorem distance_of_low {A B C Y : ℚ[X]} (low : ∃ t < 11, (A * Y ^ 2 + B * Y + C).coeff t ≠ 0) :
    ∃ κ > 0, ∃ δ > 0, ∀ v : ℝ, 0 < v → v < δ → ∀ α : ℝ,
      aeval v A * α ^ 2 + aeval v B * α + aeval v C = 0 → |α - aeval v Y| ≤ 1 →
      κ * v ^ 10 ≤ |aeval v Y - α| := by
  obtain ⟨κ, κpos, δ, δpos, hlow⟩ := low_order low
  obtain ⟨MA, hA⟩ := bounded A
  obtain ⟨MB, hB⟩ := bounded B
  obtain ⟨MY, hY⟩ := bounded Y
  set K := |MA| * (2 * |MY| + 1) + |MB| + 1
  have Kpos : 0 < K := by positivity
  refine ⟨κ / K, div_pos κpos Kpos, min δ 1, lt_min δpos one_pos, fun v v0 vδ α root near => ?_⟩
  have vI : v ∈ Set.Icc (0 : ℝ) 1 := ⟨v0.le, le_trans vδ.le (min_le_right _ _)⟩
  have lowv := hlow v v0 (lt_of_lt_of_le vδ (min_le_left _ _))
  have ev : aeval v (A * Y ^ 2 + B * Y + C) =
      (aeval v Y - α) * (aeval v A * (aeval v Y + α) + aeval v B) := by
    rw [← factor root]; simp
  rw [ev, abs_mul] at lowv
  have yb : |aeval v Y| ≤ |MY| := le_trans (hY v vI) (le_abs_self _)
  have ab : |α| ≤ |MY| + 1 := by
    have := abs_sub_abs_le_abs_sub α (aeval v Y); linarith
  have inner : |aeval v A * (aeval v Y + α) + aeval v B| ≤ K := by
    have h1 : |aeval v A * (aeval v Y + α)| ≤ |MA| * (2 * |MY| + 1) := by
      rw [abs_mul]
      exact mul_le_mul (le_trans (hA v vI) (le_abs_self _))
        (by linarith [abs_add_le (aeval v Y) α]) (abs_nonneg _) (abs_nonneg _)
    have h2 := le_trans (hB v vI) (le_abs_self MB)
    linarith [abs_add_le (aeval v A * (aeval v Y + α)) (aeval v B)]
  have dnn : 0 ≤ |aeval v Y - α| := abs_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ Kpos]
  nlinarith

open ContactEleven in
/-- **Root distance at the five-stage walk value.**  A nonzero degree-two family with no exact
polynomial root stays `κ v¹⁰` away from every nearby real root, for `v` in some `(0, δ)`. -/
theorem sparse_distance {i j k l a b c d : ℕ} {s a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℚ} (hs : s ≠ 0)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (nonzero : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧
      c2 = 0))
    (noroot : ¬∃ r : ℚ[X], quad a0 a1 a2 b0 b1 b2 c0 c1 c2 r = 0) :
    ∃ κ > 0, ∃ δ > 0, ∀ v : ℝ, 0 < v → v < δ → ∀ α : ℝ,
      (a0 + a1 * v + a2 * v ^ 2) * α ^ 2 + (b0 + b1 * v + b2 * v ^ 2) * α +
        (c0 + c1 * v + c2 * v ^ 2) = 0 →
      |α - aeval v (FiveStageSpliceContact.sparse i j k l a b c d s)| ≤ 1 →
      κ * v ^ 10 ≤ |aeval v (FiveStageSpliceContact.sparse i j k l a b c d s) - α| := by
  have low : ∃ t < 11, (quad a0 a1 a2 b0 b1 b2 c0 c1 c2
      (FiveStageSpliceContact.sparse i j k l a b c d s)).coeff t ≠ 0 := by
    by_contra h
    push Not at h
    rcases sparse_eleven hs hij hjk hkl h with z | r
    · exact nonzero z
    · exact noroot r
  obtain ⟨κ, κpos, δ, δpos, H⟩ := distance_of_low (A := C a0 + C a1 * X + C a2 * X ^ 2)
    (B := C b0 + C b1 * X + C b2 * X ^ 2) (C := C c0 + C c1 * X + C c2 * X ^ 2) low
  refine ⟨κ, κpos, δ, δpos, fun v v0 vδ α root near => H v v0 vδ α ?_ near⟩
  simpa using root

/-- **Cylinder reading.**  Two reals in one dyadic interval `[n / 2^L, (n + 1) / 2^L)` are
within `2^(−L)`; with `sparse_distance`, a nearby root shares the walk value's length-`L` dyadic
cylinder only while `2^(−L) > κ v¹⁰`. -/
theorem cylinder {x y : ℝ} {n : ℤ} {L : ℕ} (hx : (n : ℝ) / 2 ^ L ≤ x ∧ x < (n + 1) / 2 ^ L)
    (hy : (n : ℝ) / 2 ^ L ≤ y ∧ y < (n + 1) / 2 ^ L) : |x - y| < 1 / 2 ^ L := by
  have e : ((n : ℝ) + 1) / 2 ^ L = n / 2 ^ L + 1 / 2 ^ L := by ring
  rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

open FiveStageSpliceWalk in
/-- **On the actual legal walk.**  Fix a nonzero degree-two family with no exact polynomial root and
weakly ordered positions `i ≤ j ≤ k ≤ l`.  For every large scale `u` and every walk whose
cumulative dwells are `u` times the positions (`walk_eval`), each real root `β` of the family
recentred at `14/15` and within `1` of the walk value is at least `κ 2^(−10u)` away from it. -/
theorem walk_distance {i j k l : ℕ} {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℚ}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (nonzero : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧
      c2 = 0))
    (noroot : ¬∃ r : ℚ[X], ContactEleven.quad a0 a1 a2 b0 b1 b2 c0 c1 c2 r = 0) :
    ∃ κ > 0, ∃ U : ℕ, ∀ u ≥ U, ∀ a b c d : ℕ, 4 * d = u * i → 4 * d + 13 * c = u * j →
      4 * d + 13 * c + 2 * b = u * k → 4 * d + 13 * c + 2 * b + 13 * a = u * l →
      ∀ β : ℝ, let v : ℝ := (1 / 2) ^ u
      (a0 + a1 * v + a2 * v ^ 2) * (β - 14 / 15) ^ 2 + (b0 + b1 * v + b2 * v ^ 2) * (β - 14 / 15) +
        (c0 + c1 * v + c2 * v ^ 2) = 0 →
      |β - (read 0 (walk a b c d) : ℝ)| ≤ 1 →
      κ * ((1 / 2) ^ u) ^ 10 ≤ |(read 0 (walk a b c d) : ℝ) - β| := by
  obtain ⟨κ, κpos, δ, δpos, H⟩ := sparse_distance (i := i) (j := j) (k := k) (l := l) (a := 53)
    (b := 28) (c := 25) (d := 0) (s := 122865 * 2 ^ 71) (by positivity) hij hjk hkl nonzero noroot
  obtain ⟨U, hU⟩ := exists_pow_lt_of_lt_one δpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨κ, κpos, U, fun u hu a b c d h1 h2 h3 h4 β root near => ?_⟩
  set v : ℝ := (1 / 2) ^ u with hv
  have v0 : 0 < v := by positivity
  have vδ : v < δ := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu) hU
  have val : ((read 0 (walk a b c d) : ℚ) : ℝ) = 14 / 15 +
      aeval v (FiveStageSpliceContact.sparse i j k l 53 28 25 0 (122865 * 2 ^ 71)) := by
    rw [FiveStageSpliceContact.walk_eval a b c d u i j k l h1 h2 h3 h4, hv]
    have e : ((1 / 2 : ℝ) ^ u) = algebraMap ℚ ℝ ((1 / 2 : ℚ) ^ u) := by simp
    rw [e, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp
  have near' : |(β - 14 / 15) - aeval v
      (FiveStageSpliceContact.sparse i j k l 53 28 25 0 (122865 * 2 ^ 71))| ≤ 1 := by
    rw [val] at near; rw [show β - 14 / 15 - aeval v (FiveStageSpliceContact.sparse i j k l 53 28
      25 0 (122865 * 2 ^ 71)) = β - (14 / 15 + aeval v (FiveStageSpliceContact.sparse i j k l 53
      28 25 0 (122865 * 2 ^ 71))) by ring]; exact near
  have := H v v0 vδ (β - 14 / 15) root near'
  rw [val]
  rw [show 14 / 15 + aeval v (FiveStageSpliceContact.sparse i j k l 53 28 25 0 (122865 * 2 ^ 71))
    - β = aeval v (FiveStageSpliceContact.sparse i j k l 53 28 25 0 (122865 * 2 ^ 71)) -
    (β - 14 / 15) by ring]
  exact this

open FiveStageSpliceWalk in
/-- **Agreement length in bits.**  Under `walk_distance`, a root of the recentred family that lies
in the same length-`L` dyadic interval as the walk value has `L < 10u + c`, with `c` depending
only on the family and the positions. -/
theorem walk_cylinder {i j k l : ℕ} {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℚ}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (nonzero : ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ c0 = 0 ∧ c1 = 0 ∧
      c2 = 0))
    (noroot : ¬∃ r : ℚ[X], ContactEleven.quad a0 a1 a2 b0 b1 b2 c0 c1 c2 r = 0) :
    ∃ c U : ℕ, ∀ u ≥ U, ∀ a b c' d : ℕ, 4 * d = u * i → 4 * d + 13 * c' = u * j →
      4 * d + 13 * c' + 2 * b = u * k → 4 * d + 13 * c' + 2 * b + 13 * a = u * l →
      ∀ β : ℝ, let v : ℝ := (1 / 2) ^ u
      (a0 + a1 * v + a2 * v ^ 2) * (β - 14 / 15) ^ 2 + (b0 + b1 * v + b2 * v ^ 2) * (β - 14 / 15) +
        (c0 + c1 * v + c2 * v ^ 2) = 0 →
      ∀ (n : ℤ) (L : ℕ), ((n : ℝ) / 2 ^ L ≤ (read 0 (walk a b c' d) : ℝ) ∧
          (read 0 (walk a b c' d) : ℝ) < (n + 1) / 2 ^ L) →
        ((n : ℝ) / 2 ^ L ≤ β ∧ β < (n + 1) / 2 ^ L) → L < 10 * u + c := by
  obtain ⟨κ, κpos, U, H⟩ := walk_distance hij hjk hkl nonzero noroot
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one κpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨c, U, fun u hu a b c' d h1 h2 h3 h4 β root n L hx hy => ?_⟩
  have close := cylinder hx hy
  have pL : (1 : ℝ) / 2 ^ L ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have near : |β - (read 0 (walk a b c' d) : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]; linarith
  have far := H u hu a b c' d h1 h2 h3 h4 β root near
  by_contra hL
  push Not at hL
  have small : (1 : ℝ) / 2 ^ L ≤ (1 / 2) ^ (10 * u) * (1 / 2) ^ c := by
    rw [← pow_add, div_pow, one_pow, one_div_le_one_div (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hL
  have e : ((1 / 2 : ℝ) ^ u) ^ 10 = (1 / 2) ^ (10 * u) := by rw [← pow_mul, mul_comm]
  rw [e] at far
  have p0 : 0 < (1 / 2 : ℝ) ^ (10 * u) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hc p0]

/-- **Positive instance**: `Y² − 2` is a nonzero family with no exact polynomial root, so
`sparse_distance` applies to it at every five-stage placement. -/
theorem two_noroot : ¬∃ r : ℚ[X], ContactEleven.quad (1 : ℚ) 0 0 0 0 0 (-2) 0 0 r = 0 := by
  rintro ⟨r, hr⟩
  have h0 := congrArg (eval 0) hr
  simp only [ContactEleven.quad, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero] at h0
  have sq : (eval 0 r) ^ 2 = 2 := by linarith
  have e : ((|eval 0 r| : ℚ) : ℝ) = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((|eval 0 r| : ℚ) : ℝ))]
    congr 1; push_cast; rw [sq_abs]; exact_mod_cast sq
  exact irrational_sqrt_two ⟨_, e⟩

/-- **Control**: the hypothesis on low coefficients has teeth.  For `Y = v¹¹` and the family
`Y²` (exact root `0`, contact `22`), no `κ v¹⁰` bound holds near `0`. -/
theorem teeth : ¬∃ κ > 0, ∃ δ > 0, ∀ v : ℝ, 0 < v → v < δ → ∀ α : ℝ,
    aeval v (1 : ℚ[X]) * α ^ 2 + aeval v (0 : ℚ[X]) * α + aeval v (0 : ℚ[X]) = 0 →
    |α - aeval v (X ^ 11 : ℚ[X])| ≤ 1 → κ * v ^ 10 ≤ |aeval v (X ^ 11 : ℚ[X]) - α| := by
  rintro ⟨κ, κpos, δ, δpos, H⟩
  set v := min (min (δ / 2) (κ / 2)) (1 / 2) with hv
  have v0 : 0 < v := by positivity
  have vδ : v < δ := by
    have := min_le_left (min (δ / 2) (κ / 2)) (1 / 2); have := min_le_left (δ / 2) (κ / 2)
    linarith
  have vκ : v < κ := by
    have := min_le_left (min (δ / 2) (κ / 2)) (1 / 2); have := min_le_right (δ / 2) (κ / 2)
    linarith
  have v1 : v ≤ 1 / 2 := min_le_right _ _
  have p10 : 0 < v ^ 10 := pow_pos v0 10
  have p11 : v ^ 11 ≤ 1 := pow_le_one₀ v0.le (by linarith)
  have h := H v v0 vδ 0 (by simp) (by simp [abs_of_pos (pow_pos v0 11)]; exact p11)
  simp only [map_pow, aeval_X, sub_zero, abs_of_pos (pow_pos v0 11)] at h
  have : v ^ 11 = v * v ^ 10 := by ring
  nlinarith

end NormalNumbers.SqrtTwoRoutes.ContactDistance
