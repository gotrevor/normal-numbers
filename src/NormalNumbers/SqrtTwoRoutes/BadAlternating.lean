/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEscape
import NormalNumbers.SqrtTwoRoutes.BlockTreeGeometry

/-!
# Badly approximable paths with every odd bit free

Fix `b = 2 ^ p` with `2 ≤ p`.  A *free* path `f : ℕ → Bool` is encoded as a *physical* path
`enc b f` of the two-block tree of `BlockTreeGeometry`:

* the physical bit at an even depth `2k` is forced by `BadEscape`'s farther-child rule against
  rationals (`BadEscape.Threat`), evaluated at the left endpoint `loA b f (2k)` of the chosen
  interval;
* the physical bit at an odd depth `2k + 1` is `f k`, with no constraint at all.

Results.

* `enc_prefix`: `enc b f` and `enc b g` agree below `n` iff `f` and `g` agree below `n / 2`.
* `zF_enc_far`: the normalized point `z = Σ_i [enc b f i] (b − 1)/b^(i+1)` satisfies
  `|z − P/q| ≥ 1/(16 b^2 q^2)` for every rational `P/q`.  For `P/q` take the least *even* depth
  `j` with `4 q^2 < b^j`; then `b^j ≤ 4 b^2 q^2`, and the far move at depth `j` together with
  interval containment (`zF_bounds`, valid for any bits at later depths) gives `b^(−j)/4`.
* `val_enc_bad`, `xpt_enc_bad`: `BlockTreeGeometry.val p U U' (enc (2^p) f)` and
  `(j₀ + val)/Q` are badly approximable (rational affine images of `z`, via
  `BadEscape.bad_affine`), hence irrational by `BadEscape.irrational_of_bad`.

Scope.  Exactly the above: an injective-on-prefixes encoding of arbitrary Boolean sequences into
paths of the two-block tree whose values (and their rational affine images `(j₀ + ·)/Q`) are all
badly approximable, with an explicit constant uniform in `f`.  Nothing is claimed about which
digit words those values avoid, about any grid lower bound, or about any specific real number.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadAlternating

open NormalNumbers SchmidtGames PeriodicSound BadEscape

/-! ## The normalized point of an arbitrary path -/

section Generic

variable (b : ℕ) (F : ℕ → Bool)

/-- Increment of the normalized point of `F` at level `i`. -/
noncomputable def incF (i : ℕ) : ℝ := if F i then ((b : ℝ) - 1) / (b : ℝ) ^ (i + 1) else 0

/-- Left endpoint of the depth-`j` interval of `F`. -/
noncomputable def loF (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, incF b F i

/-- The normalized point `Σ_i [F i] (b − 1)/b^(i+1)`. -/
noncomputable def zF : ℝ := ∑' i, incF b F i

variable {b F}

theorem incF_nonneg (hb : 4 ≤ b) (i : ℕ) : 0 ≤ incF b F i := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  unfold incF; split_ifs
  · apply div_nonneg <;> [linarith; positivity]
  · rfl

theorem incF_le (hb : 4 ≤ b) (i : ℕ) : incF b F i ≤ ((b : ℝ) - 1) / b * (1 / b) ^ i := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have e : ((b : ℝ) - 1) / b * (1 / b) ^ i = ((b : ℝ) - 1) / (b : ℝ) ^ (i + 1) := by
    rw [one_div_pow, pow_succ]; field_simp
  rw [e]; unfold incF; split_ifs
  · rfl
  · apply div_nonneg <;> [linarith; positivity]

theorem summable_incF (hb : 4 ≤ b) : Summable (incF b F) := by
  have : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Summable.of_nonneg_of_le (incF_nonneg hb) (incF_le hb) ?_
  apply Summable.mul_left
  apply summable_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by linarith)]; linarith

/-- **Interval containment, for any path**: `loF j ≤ z ≤ loF j + b^(−j)`. -/
theorem zF_bounds (hb : 4 ≤ b) (j : ℕ) :
    loF b F j ≤ zF b F ∧ zF b F ≤ loF b F j + 1 / (b : ℝ) ^ j := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := (summable_incF (F := F) hb).sum_add_tsum_nat_add j
  have hsj : Summable (fun i => incF b F (i + j)) := (summable_nat_add_iff j).2 (summable_incF hb)
  have hz : zF b F = loF b F j + ∑' i, incF b F (i + j) := by
    unfold zF loF; rw [← hs]
  have hr : (1 / (b : ℝ)) < 1 := by rw [div_lt_one hb0]; linarith
  have hgeom : ∑' i : ℕ, ((b : ℝ) - 1) / b * (1 / b) ^ (i + j) = 1 / (b : ℝ) ^ j := by
    have : (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ (i + j))
        = fun i => (((b : ℝ) - 1) / b * (1 / b) ^ j) * (1 / b) ^ i := by
      funext i; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [one_div_pow]; field_simp
  have hsum_le : ∑' i, incF b F (i + j) ≤ 1 / (b : ℝ) ^ j := by
    rw [← hgeom]
    refine Summable.tsum_le_tsum (fun i => incF_le hb _) hsj ?_
    have : Summable (fun i : ℕ => ((b : ℝ) - 1) / b * (1 / b) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    exact (summable_nat_add_iff j).2 this
  have hnn : 0 ≤ ∑' i, incF b F (i + j) := tsum_nonneg fun i => incF_nonneg hb _
  constructor <;> linarith

/-- **The affine link**: `val p U U' F = U/(b − 1) + (U' − U)/(b − 1) · zF b F`, `b = 2^p`. -/
theorem val_eq_affine {p : ℕ} (hp : 2 ≤ p) (U U' : ℕ) (F : ℕ → Bool) :
    BlockTreeGeometry.val p U U' F =
      U / ((2 : ℝ) ^ p - 1) + ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * zF (2 ^ p) F := by
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : (1 : ℝ) < 2 ^ p := two_pow_gt_one (by omega)
  have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have hterm : ∀ i, ((BlockTreeGeometry.blk U U' F i : ℕ) : ℝ) / (2 ^ p : ℝ) ^ (i + 1)
      = (U : ℝ) / (2 ^ p : ℝ) ^ (i + 1) + ((U' : ℝ) - U) / ((2 : ℝ) ^ p - 1) * incF (2 ^ p) F i := by
    intro i
    unfold BlockTreeGeometry.blk incF
    push_cast
    split_ifs
    · field_simp
      ring
    · simp
  unfold BlockTreeGeometry.val blockReal zF
  rw [tsum_congr hterm, Summable.tsum_add (summable_geom_c (by omega) _)
    ((summable_incF hb).mul_left _), tsum_mul_left, tsum_geom_c (by omega)]

end Generic

/-! ## The encoding -/

open Classical in
/-- The physical bit at depth `j` given the current left endpoint `a`: forced by the threat rule
at even depths, the free bit `f (j / 2)` at odd depths. -/
noncomputable def bitAt (b : ℕ) (f : ℕ → Bool) (j : ℕ) (a : ℝ) : Bool :=
  if j % 2 = 0 then decide (Threat b j a) else f (j / 2)

/-- Left endpoints of the physical path. -/
noncomputable def loA (b : ℕ) (f : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | j + 1 => loA b f j +
      if bitAt b f j (loA b f j) then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0

/-- **The encoding** of a free path `f` as a physical path. -/
noncomputable def enc (b : ℕ) (f : ℕ → Bool) (j : ℕ) : Bool := bitAt b f j (loA b f j)

variable {b : ℕ}

theorem loA_succ (f : ℕ → Bool) (j : ℕ) :
    loA b f (j + 1) = loA b f j + if enc b f j then ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) else 0 :=
  rfl

theorem loA_eq_loF (f : ℕ → Bool) (j : ℕ) : loA b f j = loF b (enc b f) j := by
  induction j with
  | zero => simp [loA, loF]
  | succ j ih => rw [loA_succ, ih, loF, loF, Finset.sum_range_succ, incF]

theorem enc_even (f : ℕ → Bool) {j : ℕ} (hj : j % 2 = 0) :
    enc b f j = true ↔ Threat b j (loA b f j) := by
  simp [enc, bitAt, hj]

theorem enc_odd (f : ℕ → Bool) (k : ℕ) : enc b f (2 * k + 1) = f k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [enc, bitAt, h1, h2]

/-- **Prefixes**: physical paths agree below `n` iff free paths agree below `n / 2`. -/
theorem enc_prefix (b : ℕ) (f g : ℕ → Bool) (n : ℕ) :
    (∀ k < n, enc b f k = enc b g k) ↔ ∀ k < n / 2, f k = g k := by
  constructor
  · intro h k hk
    rw [← enc_odd (b := b) f k, ← enc_odd (b := b) g k]
    exact h _ (by omega)
  · intro h
    have hbit : ∀ j < n, loA b f j = loA b g j → enc b f j = enc b g j := by
      intro j hj hlo
      unfold enc bitAt
      rw [hlo]
      split_ifs with he
      · rfl
      · exact h _ (by omega)
    have hlo : ∀ j ≤ n, loA b f j = loA b g j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have ih' := ih (by omega)
        rw [loA_succ, loA_succ, ih', hbit j (by omega) ih']
    exact fun k hk => hbit k hk (hlo k hk.le)

/-! ## Distance from rationals -/

/-- **Distance from every rational**, uniform in the free path. -/
theorem zF_enc_far (hb : 4 ≤ b) (f : ℕ → Bool) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    1 / (16 * (b : ℝ) ^ 2 * q ^ 2) ≤ |zF b (enc b f) - p / q| := by
  classical
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set n := 4 * q ^ 2 with hn
  have hn0 : n ≠ 0 := by positivity
  set L := Nat.log b n with hL
  -- the least even depth past `n`
  set j := 2 * (L / 2 + 1) with hj
  have hjev : j % 2 = 0 := by omega
  have hlt : n < b ^ j :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) n)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hle : b ^ j ≤ b ^ 2 * n := by
    calc b ^ j ≤ b ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = b ^ 2 * b ^ L := by ring
      _ ≤ b ^ 2 * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self b hn0)
  set ℓ := 1 / (b : ℝ) ^ j with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hfin : 1 / (16 * (b : ℝ) ^ 2 * q ^ 2) ≤ ℓ / 4 := by
    have h1 : ((b : ℝ) ^ j) ≤ b ^ 2 * (4 * q ^ 2) := by
      have : ((b ^ j : ℕ) : ℝ) ≤ ((b ^ 2 * (4 * q ^ 2) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this; exact this
    rw [hℓ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans hfin ?_
  set a := loA b f j with ha
  set r : ℝ := p / q with hr
  have hz1 := (zF_bounds (F := enc b f) hb j).1
  have hz2 := (zF_bounds (F := enc b f) hb j).2
  have hz3 := (zF_bounds (F := enc b f) hb (j + 1)).1
  have hz4 := (zF_bounds (F := enc b f) hb (j + 1)).2
  rw [← loA_eq_loF] at hz1 hz2 hz3 hz4
  have hlo := loA_succ (b := b) f j
  rw [← ha] at hz1 hz2 hlo
  have hstep : (1 : ℝ) / (b : ℝ) ^ (j + 1) = ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hbig : ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) = ℓ - ℓ / b := by rw [hℓ, pow_succ]; field_simp
  have hℓb : ℓ / b ≤ ℓ / 4 := div_le_div_of_nonneg_left hℓ0.le (by norm_num) hb4
  have hhalf : 1 / (2 * (b : ℝ) ^ j) = ℓ / 2 := by rw [hℓ]; field_simp
  have htwo : 2 / (b : ℝ) ^ j = 2 * ℓ := by rw [hℓ]; ring
  rw [hstep] at hz4
  have hT_iff : enc b f j = true ↔ Threat b j a := enc_even f hjev
  by_cases h1 : r < a - ℓ
  · rw [abs_of_pos (by linarith)]; linarith
  by_cases h2 : a + 2 * ℓ < r
  · rw [abs_of_neg (by linarith)]; linarith
  push Not at h1 h2
  by_cases h3 : r < a + ℓ / 2
  · have hT : Threat b j a := ⟨p, q, hq, hlt, by rw [← hℓ]; exact h1,
      by rw [htwo]; exact h2, by rw [hhalf]; exact h3⟩
    rw [if_pos (hT_iff.2 hT), hbig] at hlo
    rw [abs_of_pos (by linarith)]; linarith
  · push Not at h3
    have hT : ¬ Threat b j a := by
      rintro ⟨p', q', hq', hlt', h1', h2', h3'⟩
      rw [← hℓ] at h1'; rw [htwo] at h2'; rw [hhalf] at h3'
      have hne : (p : ℝ) / q ≠ p' / q' := by rw [← hr]; intro h; linarith
      have hsep := CantorBadNormal.sep_rat hq hq' hne
      have hqq : 4 * (q * q') < b ^ j := by
        have : (4 * (q * q')) ^ 2 < (b ^ j) ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      have hqq' : (4 : ℝ) * (q * q') < (b : ℝ) ^ j := by exact_mod_cast hqq
      have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
      have : 4 * ℓ < 1 / ((q : ℝ) * q') := by
        rw [hℓ, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have : |(p : ℝ) / q - p' / q'| ≤ 3 * ℓ := by
        rw [← hr, abs_le]; constructor <;> linarith
      linarith
    have hF : enc b f j = false := by
      cases h : enc b f j
      · rfl
      · exact absurd (hT_iff.1 h) hT
    rw [hF] at hlo
    simp only [Bool.false_eq_true, if_false, add_zero] at hlo
    rw [abs_of_neg (by linarith)]; linarith

/-- **The normalized point of every encoded path is badly approximable.** -/
theorem zF_enc_bad (hb : 4 ≤ b) (f : ℕ → Bool) : zF b (enc b f) ∈ Bad := by
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  refine Set.mem_iUnion.2 ⟨1 / (32 * (b : ℝ) ^ 2), Set.mem_iUnion.2 ⟨by positivity, ?_⟩⟩
  intro p q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine lt_of_lt_of_le ?_ (zF_enc_far hb f p q hq)
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (b : ℝ) ^ 2 * (q : ℝ) ^ 2 := by positivity
  nlinarith

/-! ## The block-tree values -/

/-- **`(j₀ + val)/Q` is badly approximable for every encoded path.** -/
theorem xpt_enc_bad {p U U' Q j₀ : ℕ} (hp : 2 ≤ p) (hUU' : U < U') (_hU' : U' + 2 ≤ 2 ^ p)
    (hQ : 0 < Q) (f : ℕ → Bool) :
    ((j₀ : ℝ) + BlockTreeGeometry.val p U U' (enc (2 ^ p) f)) / Q ∈ Bad := by
  have hb : (4 : ℕ) ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : 1 < 2 ^ p := by omega
  have h1r : (1 : ℝ) < 2 ^ p := by exact_mod_cast h1
  have hx : ((j₀ : ℝ) + BlockTreeGeometry.val p U U' (enc (2 ^ p) f)) / Q
      = (((j₀ * (2 ^ p - 1) + U : ℕ) : ℤ) +
          (((U' : ℤ) - U : ℤ) : ℝ) * zF (2 ^ p) (enc (2 ^ p) f)) /
        ((Q * (2 ^ p - 1) : ℕ) : ℝ) := by
    rw [val_eq_affine hp]
    have hc : (((2 ^ p - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [Nat.cast_mul, hc]
    have hne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
    have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
    ring
  have hD : ((U' : ℤ) - U) ≠ 0 := by omega
  rw [hx]
  exact bad_affine (zF_enc_bad hb f) _ _ hD (Nat.mul_pos hQ (by omega))

/-- **The value of every encoded path is badly approximable.** -/
theorem val_enc_bad {p U U' : ℕ} (hp : 2 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p)
    (f : ℕ → Bool) :
    BlockTreeGeometry.val p U U' (enc (2 ^ p) f) ∈ Bad := by
  simpa using xpt_enc_bad (Q := 1) (j₀ := 0) hp hUU' hU' one_pos f

/-- Hence irrational. -/
theorem val_enc_irrational {p U U' : ℕ} (hp : 2 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p)
    (f : ℕ → Bool) : Irrational (BlockTreeGeometry.val p U U' (enc (2 ^ p) f)) :=
  irrational_of_bad (val_enc_bad hp hUU' hU' f)

end NormalNumbers.SqrtTwoRoutes.BadAlternating
