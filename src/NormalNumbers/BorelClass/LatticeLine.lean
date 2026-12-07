/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LatticeK

/-!
# The rank-three term: lines of the lattice and the Cantor set (lane E, lap 36)

Lane E, lap 36.

`LatticeK.kCapMark` stops at `≈ 2.1895` because in a cell whose members span `ℤ³` it counts
**members** (`LatticeMark.rank3_card_le`, `≲ H³ 2^-n`), with no `K`-aware saving.  The saving
comes from **lines** of the lattice.  Fix a short integer vector `v` (Dirichlet: `|v| ≲ A`,
`|v(t)| ≲ A^-2`).  The members of a cell fall into classes `f₀ + ℤ v`; on one class the members
`g = f₀ + j v` satisfy, for two of them with roots `x, y` in the cell,

  `a_g (y − x) (y − x̄_g) = (j_g − j_g') v(y)`        (`line_gap`)

so `|x − y| ≈ |j − j'| ρ` with `ρ = |v(x)| / (a |x − x̄|)` up to the factor `17/15` (the roots of
one cell are `2^-n ≤ 1/(16 H)` apart, `a |x − x̄| = √disc ≥ 1`).  Grouping the members of a class
by the dyadic level of `ρ` (`5h + 6` levels: `1/(21 H⁴) ≤ ρ ≤ 3H` by a resultant, `liouville_val`)
each group is a near-arithmetic progression, and `N` points of a near-AP in `K` number
`≲ N^λ` (`LatticeK.kcover_rpow`).  A class has `≲ J` members and there are `≲ H³ 2^-n / J`
classes (each contains `J + 1` points of the doubled body), so a rank-three cell holds

  `≲ h · H³ 2^-n · J^(λ − 1)`,   `J ≈ H 2^(-n/3)`,

exceptions, i.e. `≲ h (H³ 2^-n)^((2 + λ)/3)` (`rank3_exc_le`) instead of `H³ 2^-n`.

Balancing against the plane term of `LatticeK` (unchanged) at `2^n = H^μ`,
`μ = (6 − 3λ)/(2 − λ²) ≈ 2.5805`, gives the cap `λ(8 − 4λ − λ²)/(2 − λ²) ≈ 2.1682`
(`lineCapMark`), and the mark `217/100`.

Paper proof lap 36.  The new
ingredient is one-dimensional: no count of rationals near `K` and no second moment.
-/

namespace NormalNumbers.BorelClass.LatticeLine

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark
open NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.LatticeAssembly
open NormalNumbers.BorelClass.LatticeCap
open NormalNumbers.BorelClass.LatticeK
open Real

/-- The value of the quadratic `(a, b, c)` at `x`. -/
def qv (f : ℤ × ℤ × ℤ) (x : ℝ) : ℝ := (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2

/-! ## One line -/

/-- **A resultant lower bound.**  If `x ∈ (0,1)` is an irrational root of `a x² + b x + c`
(`0 < a ≤ H`, `|b| ≤ H`) and `v` has entries at most `H` with `v(x) ≠ 0`, then
`|v(x)| ≥ 1/(7 H³)`: `a² v(x) v(x̄)` is a nonzero integer and `a² |v(x̄)| ≤ 7 H³`. -/
theorem liouville_val {H : ℕ} {a b c : ℤ} {v : ℤ × ℤ × ℤ} {x : ℝ} (ha : 0 < a)
    (haH : a ≤ H) (hb : |b| ≤ H) (hv1 : |v.1| ≤ H) (hv2 : |v.2.1| ≤ H) (hv3 : |v.2.2| ≤ H)
    (hx : Irrational x) (hx0 : 0 < x) (hx1 : x < 1)
    (hf : (a : ℝ) * x ^ 2 + b * x + c = 0) (hne : qv v x ≠ 0) :
    1 / (7 * (H : ℝ) ^ 3) ≤ |qv v x| := by
  obtain ⟨v1, v2, v3⟩ := v
  simp only at hv1 hv2 hv3
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (show (1 : ℤ) ≤ H by omega)
  set xb : ℝ := -(b : ℝ) / a - x with hxb
  have hs : x + xb = -(b : ℝ) / a := by rw [hxb]; ring
  have hp : x * xb = (c : ℝ) / a := by
    rw [hxb]; field_simp; linear_combination -hf
  set R : ℤ := v1 ^ 2 * c ^ 2 - v1 * v2 * b * c + v1 * v3 * (b ^ 2 - 2 * a * c) + v2 ^ 2 * a * c
    - v2 * v3 * a * b + v3 ^ 2 * a ^ 2 with hR
  have expand : qv (v1, v2, v3) x * qv (v1, v2, v3) xb = (v1 : ℝ) ^ 2 * (x * xb) ^ 2 +
      v1 * v2 * (x * xb) * (x + xb) + v1 * v3 * ((x + xb) ^ 2 - 2 * (x * xb)) +
      v2 ^ 2 * (x * xb) + v2 * v3 * (x + xb) + v3 ^ 2 := by
    unfold qv; ring
  have key : (a : ℝ) ^ 2 * (qv (v1, v2, v3) x * qv (v1, v2, v3) xb) = R := by
    rw [expand, hs, hp, hR]; push_cast; field_simp; ring
  -- `v(x̄) ≠ 0`
  have hxbf : (a : ℝ) * xb ^ 2 + b * xb + c = 0 := by
    rw [hxb]; field_simp; linear_combination a * hf
  have hvb : qv (v1, v2, v3) xb ≠ 0 := by
    intro h0
    unfold qv at h0 hne
    simp only at h0 hne
    have hlin : ((v1 * b - a * v2 : ℤ) : ℝ) * xb + ((v1 * c - a * v3 : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination (v1 : ℝ) * hxbf - (a : ℝ) * h0
    by_cases hc1 : v1 * b - a * v2 = 0
    · have hc2 : v1 * c - a * v3 = 0 := by
        rw [hc1] at hlin; push_cast at hlin; simp at hlin
        exact_mod_cast (show ((v1 * c - a * v3 : ℤ) : ℝ) = 0 by push_cast; linarith)
      apply hne
      have e1 : (v1 : ℝ) * b = a * v2 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hc1; push_cast at this; linarith
      have e2 : (v1 : ℝ) * c = a * v3 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hc2; push_cast at this; linarith
      have : (a : ℝ) * ((v1 : ℝ) * x ^ 2 + v2 * x + v3) = 0 := by
        linear_combination (v1 : ℝ) * hf - x * e1 - e2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    · apply hx
      have hd : ((v1 * b - a * v2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc1
      refine ⟨(-(b : ℚ) / a + (v1 * c - a * v3 : ℤ) / (v1 * b - a * v2 : ℤ)), ?_⟩
      have hxb' : xb = -((v1 * c - a * v3 : ℤ) : ℝ) / ((v1 * b - a * v2 : ℤ) : ℝ) := by
        field_simp; linarith
      have hx' : x = -(b : ℝ) / a - xb := by rw [hxb]; ring
      rw [hx', hxb']
      push_cast
      ring
  have hR0 : R ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at key
    have : qv (v1, v2, v3) x * qv (v1, v2, v3) xb = 0 := by
      have ha2 : (a : ℝ) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp key).resolve_left ha2
    rcases mul_eq_zero.mp this with h | h
    · exact hne h
    · exact hvb h
  have hR1 : (1 : ℝ) ≤ |(R : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hR0
  -- `a² |v(x̄)| ≤ 7 H³`
  have hax : |(a : ℝ) * xb| ≤ 2 * H := by
    have : (a : ℝ) * xb = -b - a * x := by rw [hxb]; field_simp
    rw [this]
    have hbR : |(b : ℝ)| ≤ H := abs_cast_le hb
    have haH' : (a : ℝ) ≤ H := by exact_mod_cast haH
    calc |-(b : ℝ) - a * x| ≤ |(b : ℝ)| + |(a : ℝ) * x| := by
          rw [show -(b : ℝ) - a * x = -(b + a * x) by ring, abs_neg]; exact abs_add_le _ _
      _ ≤ H + H := by
          gcongr
          rw [abs_mul, abs_of_pos haR, abs_of_pos hx0]; nlinarith
      _ = 2 * H := by ring
  have hbnd : (a : ℝ) ^ 2 * |qv (v1, v2, v3) xb| ≤ 7 * (H : ℝ) ^ 3 := by
    have e : (a : ℝ) ^ 2 * qv (v1, v2, v3) xb =
        v1 * ((a : ℝ) * xb) ^ 2 + v2 * a * ((a : ℝ) * xb) + v3 * (a : ℝ) ^ 2 := by
      unfold qv; ring
    have h1 := abs_cast_le hv1
    have h2 := abs_cast_le hv2
    have h3 := abs_cast_le hv3
    have haH' : (a : ℝ) ≤ H := by exact_mod_cast haH
    rw [← abs_of_pos (show (0 : ℝ) < (a : ℝ) ^ 2 by positivity), ← abs_mul, e]
    calc |(v1 : ℝ) * ((a : ℝ) * xb) ^ 2 + v2 * a * ((a : ℝ) * xb) + v3 * (a : ℝ) ^ 2|
        ≤ |(v1 : ℝ)| * |(a : ℝ) * xb| ^ 2 + |(v2 : ℝ)| * a * |(a : ℝ) * xb| +
            |(v3 : ℝ)| * (a : ℝ) ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos haR, abs_pow, sq_abs]
          · rw [abs_mul, abs_of_pos (show (0 : ℝ) < (a : ℝ) ^ 2 by positivity)]
      _ ≤ H * (2 * H) ^ 2 + H * H * (2 * H) + H * (H : ℝ) ^ 2 := by
          have hab := abs_nonneg ((a : ℝ) * xb)
          gcongr
      _ = 7 * (H : ℝ) ^ 3 := by ring
  have hprod : |(R : ℝ)| = |qv (v1, v2, v3) x| * ((a : ℝ) ^ 2 * |qv (v1, v2, v3) xb|) := by
    rw [← key, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < (a : ℝ) ^ 2 by positivity)]; ring
  rw [div_le_iff₀ (by positivity)]
  have := abs_nonneg (qv (v1, v2, v3) x)
  nlinarith

/-- **The gap identity on a line.**  If `g − g' = (j − j') v` and `x, y` are roots of `g, g'`,
then `a_g (y − x)(y − x̄) = (j − j') v(y)` with `x̄ = −b/a − x`. -/
theorem line_gap {g g' v : ℤ × ℤ × ℤ} {j j' : ℤ} {x y : ℝ} (ha : g.1 ≠ 0)
    (h1 : g.1 - g'.1 = (j - j') * v.1) (h2 : g.2.1 - g'.2.1 = (j - j') * v.2.1)
    (h3 : g.2.2 - g'.2.2 = (j - j') * v.2.2) (hx : qv g x = 0) (hy : qv g' y = 0) :
    (g.1 : ℝ) * (y - x) * (y - (-(g.2.1 : ℝ) / g.1 - x)) = ((j - j' : ℤ) : ℝ) * qv v y := by
  have haR : (g.1 : ℝ) ≠ 0 := by exact_mod_cast ha
  have e1 : (g.1 : ℝ) * (y - x) * (y - (-(g.2.1 : ℝ) / g.1 - x)) = qv g y - qv g x := by
    unfold qv; field_simp; ring
  have h1R : (g.1 : ℝ) - g'.1 = ((j : ℝ) - j') * v.1 := by exact_mod_cast h1
  have h2R : (g.2.1 : ℝ) - g'.2.1 = ((j : ℝ) - j') * v.2.1 := by exact_mod_cast h2
  have h3R : (g.2.2 : ℝ) - g'.2.2 = ((j : ℝ) - j') * v.2.2 := by exact_mod_cast h3
  rw [e1, hx]
  unfold qv at hy ⊢
  push_cast
  linear_combination y ^ 2 * h1R + y * h2R + h3R + hy

/-- Two primitive members with `a > 0` and a common irrational root are equal. -/
theorem eq_of_common_root {f g : ℤ × ℤ × ℤ} {x : ℝ} (hx : Irrational x) (ha : 0 < f.1)
    (ha' : 0 < g.1) (hp : Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1)
    (hp' : Int.gcd g.1 (Int.gcd g.2.1 g.2.2) = 1) (hf : qv f x = 0) (hg : qv g x = 0) :
    f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only at ha ha' hp hp'
  unfold qv at hf hg
  simp only at hf hg
  have hlin : ((b * a' - b' * a : ℤ) : ℝ) * x + ((c * a' - c' * a : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination (a' : ℝ) * hf - (a : ℝ) * hg
  have h1 : b * a' - b' * a = 0 := by
    by_contra hne
    apply hx
    have hd : ((b * a' - b' * a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
    refine ⟨-((c * a' - c' * a : ℤ) : ℚ) / ((b * a' - b' * a : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hd]
    linarith
  have h2 : c * a' - c' * a = 0 := by
    rw [h1, Int.cast_zero, zero_mul, zero_add] at hlin
    exact_mod_cast hlin
  exact prim_eq_of_cross ha ha' hp hp' (by linarith) (by linarith)

/-- **The pair bound on a line.**  For members `g, g'` of one cell on a line
(`g − g' = (j − j') v`) with roots `x, y` and root gaps `d, d' ≥ 1`:
`(16/17)² (j − j')² |v(x)| |v(y)| ≤ (x − y)² d d'` and
`(15/16)² (x − y)² d d' ≤ (j − j')² |v(x)| |v(y)|`. -/
theorem line_pair {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) {g g' v : ℤ × ℤ × ℤ} {j j' : ℤ}
    {x y : ℝ} (ha : 0 < g.1) (haH : g.1 ≤ H) (ha' : 0 < g'.1) (haH' : g'.1 ≤ H)
    (h1 : g.1 - g'.1 = (j - j') * v.1) (h2 : g.2.1 - g'.2.1 = (j - j') * v.2.1)
    (h3 : g.2.2 - g'.2.2 = (j - j') * v.2.2) (hx : qv g x = 0) (hy : qv g' y = 0)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxk : ⌊(2 : ℝ) ^ n * x⌋₊ = k) (hyk : ⌊(2 : ℝ) ^ n * y⌋₊ = k)
    {d d' : ℝ} (hd : d = g.1 * |x - (-(g.2.1 : ℝ) / g.1 - x)|)
    (hd' : d' = g'.1 * |y - (-(g'.2.1 : ℝ) / g'.1 - y)|) (hd1 : 1 ≤ d) (hd1' : 1 ≤ d') :
    (16 / 17) ^ 2 * (((j - j' : ℤ) : ℝ) ^ 2 * |qv v x| * |qv v y|) ≤ (x - y) ^ 2 * (d * d') ∧
      (15 / 16) ^ 2 * ((x - y) ^ 2 * (d * d')) ≤ ((j - j' : ℤ) : ℝ) ^ 2 * |qv v x| * |qv v y| := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have haR : (0 : ℝ) < g.1 := by exact_mod_cast ha
  have haR' : (0 : ℝ) < g'.1 := by exact_mod_cast ha'
  have haHR : (g.1 : ℝ) ≤ H := by exact_mod_cast haH
  have haHR' : (g'.1 : ℝ) ≤ H := by exact_mod_cast haH'
  have hH1 : (1 : ℝ) ≤ H := by
    have : (1 : ℤ) ≤ H := by omega
    exact_mod_cast this
  -- same cell
  have hxy : |x - y| ≤ 1 / 2 ^ n := by
    have bx := cell_bounds hx0 hxk
    have by' := cell_bounds hy0 hyk
    rw [abs_le]
    have e1 : ((k : ℝ) + 1) / 2 ^ n = k / 2 ^ n + 1 / 2 ^ n := by ring
    constructor <;> linarith
  have hsmall : (H : ℝ) * (1 / 2 ^ n) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ hp (by norm_num)]; nlinarith
  -- the two gap identities
  have G1 := line_gap (g := g) (g' := g') (v := v) (j := j) (j' := j') (x := x) (y := y)
    ha.ne' h1 h2 h3 hx hy
  have G2 := line_gap (g := g') (g' := g) (v := v) (j := j') (j' := j) (x := y) (y := x)
    ha'.ne' (by linarith) (by linarith) (by linarith) hy hx
  set e := (g.1 : ℝ) * |y - (-(g.2.1 : ℝ) / g.1 - x)| with he
  set e' := (g'.1 : ℝ) * |x - (-(g'.2.1 : ℝ) / g'.1 - y)| with he'
  have A1 : |x - y| * e = |((j - j' : ℤ) : ℝ)| * |qv v y| := by
    have := congrArg abs G1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos haR, abs_sub_comm y x] at this
    rw [he]; linarith
  have A2 : |x - y| * e' = |((j - j' : ℤ) : ℝ)| * |qv v x| := by
    have := congrArg abs G2
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos haR'] at this
    have hjj : |((j' - j : ℤ) : ℝ)| = |((j - j' : ℤ) : ℝ)| := by
      push_cast; exact abs_sub_comm _ _
    rw [hjj] at this
    rw [he']; linarith
  have prod : (x - y) ^ 2 * (e * e') = ((j - j' : ℤ) : ℝ) ^ 2 * |qv v x| * |qv v y| := by
    calc (x - y) ^ 2 * (e * e') = (|x - y| * e) * (|x - y| * e') := by
          rw [← sq_abs (x - y)]; ring
      _ = (|((j - j' : ℤ) : ℝ)| * |qv v y|) * (|((j - j' : ℤ) : ℝ)| * |qv v x|) := by
          rw [A1, A2]
      _ = ((j - j' : ℤ) : ℝ) ^ 2 * |qv v x| * |qv v y| := by
          rw [← sq_abs ((j - j' : ℤ) : ℝ)]; ring
  -- `e` is within `1/16` of `d`
  have hed : |e - d| ≤ 1 / 16 := by
    rw [he, hd, ← mul_sub]
    rw [abs_mul, abs_of_pos haR]
    calc (g.1 : ℝ) * |(|y - (-(g.2.1 : ℝ) / g.1 - x)| - |x - (-(g.2.1 : ℝ) / g.1 - x)|)|
        ≤ (g.1 : ℝ) * |y - x| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (abs_abs_sub_abs_le_abs_sub (y - (-(g.2.1 : ℝ) / g.1 - x))
            (x - (-(g.2.1 : ℝ) / g.1 - x))).trans (le_of_eq ?_)
          congr 1; ring
      _ ≤ H * (1 / 2 ^ n) := by rw [abs_sub_comm]; gcongr
      _ ≤ 1 / 16 := hsmall
  have hed' : |e' - d'| ≤ 1 / 16 := by
    rw [he', hd', ← mul_sub]
    rw [abs_mul, abs_of_pos haR']
    calc (g'.1 : ℝ) * |(|x - (-(g'.2.1 : ℝ) / g'.1 - y)| - |y - (-(g'.2.1 : ℝ) / g'.1 - y)|)|
        ≤ (g'.1 : ℝ) * |x - y| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (abs_abs_sub_abs_le_abs_sub (x - (-(g'.2.1 : ℝ) / g'.1 - y))
            (y - (-(g'.2.1 : ℝ) / g'.1 - y))).trans (le_of_eq ?_)
          congr 1; ring
      _ ≤ H * (1 / 2 ^ n) := by gcongr
      _ ≤ 1 / 16 := hsmall
  rw [abs_le] at hed hed'
  have elo : 15 / 16 * d ≤ e := by linarith
  have ehi : e ≤ 17 / 16 * d := by linarith
  have elo' : 15 / 16 * d' ≤ e' := by linarith
  have ehi' : e' ≤ 17 / 16 * d' := by linarith
  have hsq := sq_nonneg (x - y)
  have hd0 : 0 ≤ d := by linarith
  have hd0' : 0 ≤ d' := by linarith
  constructor
  · have hee : e * e' ≤ (17 / 16) ^ 2 * (d * d') := by
      have := mul_le_mul ehi ehi' (by linarith) (by positivity)
      linarith
    calc (16 / 17) ^ 2 * (((j - j' : ℤ) : ℝ) ^ 2 * |qv v x| * |qv v y|)
        = (16 / 17) ^ 2 * ((x - y) ^ 2 * (e * e')) := by rw [prod]
      _ ≤ (16 / 17) ^ 2 * ((x - y) ^ 2 * ((17 / 16) ^ 2 * (d * d'))) := by gcongr
      _ = (x - y) ^ 2 * (d * d') := by ring
  · have hee : (15 / 16) ^ 2 * (d * d') ≤ e * e' := by
      have := mul_le_mul elo elo' (by positivity) (by linarith)
      linarith
    calc (15 / 16) ^ 2 * ((x - y) ^ 2 * (d * d')) = (x - y) ^ 2 * ((15 / 16) ^ 2 * (d * d')) := by
          ring
      _ ≤ (x - y) ^ 2 * (e * e') := by gcongr
      _ = _ := prod

/-- The root gap `d = a |x − x̄| = |2 a x + b|` of an irrational root lies in `[1, 3H]`. -/
theorem disc_bounds {H : ℕ} {a b c : ℤ} {x : ℝ} (ha : 0 < a) (haH : a ≤ H) (hb : |b| ≤ H)
    (hc : |c| ≤ H) (hx : Irrational x) (hf : (a : ℝ) * x ^ 2 + b * x + c = 0) :
    1 ≤ (a : ℝ) * |x - (-(b : ℝ) / a - x)| ∧ (a : ℝ) * |x - (-(b : ℝ) / a - x)| ≤ 3 * H := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have e : (a : ℝ) * |x - (-(b : ℝ) / a - x)| = |2 * a * x + b| := by
    rw [← abs_of_pos haR, ← abs_mul, abs_of_pos haR]
    congr 1; field_simp; ring
  have hsq : (2 * (a : ℝ) * x + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    push_cast; linear_combination 4 * (a : ℝ) * hf
  rw [e]
  have hne : b ^ 2 - 4 * a * c ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hsq
    have h2 : 2 * (a : ℝ) * x + b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    apply hx
    refine ⟨-(b : ℚ) / (2 * a), ?_⟩
    push_cast
    field_simp
    linarith
  constructor
  · have h1 : (1 : ℝ) ≤ |((b ^ 2 - 4 * a * c : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    rw [← hsq, abs_of_nonneg (sq_nonneg _)] at h1
    by_contra hlt; push Not at hlt
    have := abs_nonneg (2 * (a : ℝ) * x + b)
    have : |2 * (a : ℝ) * x + b| ^ 2 < 1 := by nlinarith
    rw [sq_abs] at this; linarith
  · have hbR := abs_cast_le hb
    have hcR := abs_cast_le hc
    have haHR : (a : ℝ) ≤ H := by exact_mod_cast haH
    have hb2 : (b : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbR 2
    have hac : -(4 * (a : ℝ) * c) ≤ 4 * H * H := by
      have : |(c : ℝ)| * a ≤ H * H := mul_le_mul hcR haHR haR.le (Nat.cast_nonneg _)
      nlinarith [neg_abs_le (c : ℝ)]
    have hs : |2 * (a : ℝ) * x + b| ^ 2 ≤ (3 * (H : ℝ)) ^ 2 := by
      rw [sq_abs, hsq]; push_cast; nlinarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).mp hs

/-- `|v(x)| ≤ 3H` on `(0,1)`. -/
theorem val_le {H : ℕ} {v : ℤ × ℤ × ℤ} {x : ℝ} (hv1 : |v.1| ≤ H) (hv2 : |v.2.1| ≤ H)
    (hv3 : |v.2.2| ≤ H) (hx0 : 0 < x) (hx1 : x < 1) : |qv v x| ≤ 3 * H := by
  have h1 := abs_cast_le hv1
  have h2 := abs_cast_le hv2
  have h3 := abs_cast_le hv3
  unfold qv
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  calc |(v.1 : ℝ) * x ^ 2 + v.2.1 * x + v.2.2| ≤ |(v.1 : ℝ)| * x ^ 2 + |(v.2.1 : ℝ)| * x +
        |(v.2.2 : ℝ)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) le_rfl)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < x ^ 2), abs_of_pos hx0]
    _ ≤ H * 1 + H * 1 + H := by gcongr
    _ = 3 * H := by ring

/-- **Exceptions on one line of a cell.**  Members `g = f₀ + j_g v` of the cell `k` (depth
`n`, `16 H² ≤ 2^n`) with an exception root, `j_g` in a window of `N` integers: at most
`1 + (5h + 6)(2 + 12 (3N)^λ)` of them. -/
theorem line_exc_le {H n k h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    (f₀ v : ℤ × ℤ × ℤ) (hv1 : |v.1| ≤ H) (hv2 : |v.2.1| ≤ H) (hv3 : |v.2.2| ≤ H)
    (S : Finset (ℤ × ℤ × ℤ)) (hS : S ⊆ excPolys H n k) (j : ℤ × ℤ × ℤ → ℤ) (j₀ : ℤ) (N : ℕ)
    (hj : ∀ g ∈ S, g.1 = f₀.1 + j g * v.1 ∧ g.2.1 = f₀.2.1 + j g * v.2.1 ∧
      g.2.2 = f₀.2.2 + j g * v.2.2)
    (hwin : ∀ g ∈ S, j₀ ≤ j g ∧ j g < j₀ + N) :
    (S.card : ℝ) ≤ 1 + (5 * h + 6) * (2 + 12 * (3 * (N : ℝ)) ^ lg) := by
  classical
  obtain ⟨root, hroot⟩ := exc_root H n k
  have hmem : ∀ g ∈ S, 0 < g.1 ∧ g.1 ≤ H ∧ |g.2.1| ≤ H ∧ |g.2.2| ≤ H ∧
      Int.gcd g.1 (Int.gcd g.2.1 g.2.2) = 1 := fun g hg => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_cellPolys.mp (excPolys_subset H n k (hS hg))
    exact ⟨h1, h2, h3, h4, h5⟩
  have hr : ∀ g ∈ S, IsException H (root g) ∧ ⌊(2 : ℝ) ^ n * root g⌋₊ = k ∧
      qv g (root g) = 0 := fun g hg => hroot g (hS hg)
  have hlg0 := lg_nonneg
  have hpow0 : 0 ≤ (3 * (N : ℝ)) ^ lg := by positivity
  have hrest : 0 ≤ (5 * (h : ℝ) + 6) * (2 + 12 * (3 * (N : ℝ)) ^ lg) := by positivity
  by_cases hsmall : S.card ≤ 1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
    linarith
  push Not at hsmall
  obtain ⟨g₀, hg₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hH1 : (1 : ℝ) ≤ H := by
    have := (hmem g₀ hg₀).2.1
    have : (1 : ℤ) ≤ H := by have := (hmem g₀ hg₀).1; omega
    exact_mod_cast this
  have hdiff : ∀ g ∈ S, ∀ g' ∈ S, g.1 - g'.1 = (j g - j g') * v.1 ∧
      g.2.1 - g'.2.1 = (j g - j g') * v.2.1 ∧ g.2.2 - g'.2.2 = (j g - j g') * v.2.2 := by
    intro g hg g' hg'
    obtain ⟨a1, a2, a3⟩ := hj g hg
    obtain ⟨b1, b2, b3⟩ := hj g' hg'
    refine ⟨?_, ?_, ?_⟩ <;> [rw [a1, b1]; rw [a2, b2]; rw [a3, b3]] <;> ring
  have hjinj : ∀ g ∈ S, ∀ g' ∈ S, j g = j g' → g = g' := by
    intro g hg g' hg' he
    obtain ⟨a1, a2, a3⟩ := hj g hg
    obtain ⟨b1, b2, b3⟩ := hj g' hg'
    exact Prod.ext (by rw [a1, b1, he]) (Prod.ext (by rw [a2, b2, he]) (by rw [a3, b3, he]))
  -- the value of a member at another member's root
  have hval : ∀ g ∈ S, ∀ g' ∈ S, qv g' (root g) =
      ((j g' - j g : ℤ) : ℝ) * qv v (root g) := by
    intro g hg g' hg'
    obtain ⟨d1, d2, d3⟩ := hdiff g' hg' g hg
    have e1 : (g'.1 : ℝ) - g.1 = ((j g' : ℝ) - j g) * v.1 := by exact_mod_cast d1
    have e2 : (g'.2.1 : ℝ) - g.2.1 = ((j g' : ℝ) - j g) * v.2.1 := by exact_mod_cast d2
    have e3 : (g'.2.2 : ℝ) - g.2.2 = ((j g' : ℝ) - j g) * v.2.2 := by exact_mod_cast d3
    have h0 := (hr g hg).2.2
    unfold qv at h0 ⊢
    push_cast
    linear_combination (root g) ^ 2 * e1 + root g * e2 + e3 + h0
  by_cases hz : ∃ g ∈ S, qv v (root g) = 0
  · exfalso
    obtain ⟨g, hg, hgz⟩ := hz
    have hsub : S ⊆ {g} := by
      intro g' hg'
      rw [Finset.mem_singleton]
      have h0 : qv g' (root g) = 0 := by rw [hval g hg g' hg', hgz, mul_zero]
      obtain ⟨m1, -, -, -, m5⟩ := hmem g hg
      obtain ⟨m1', -, -, -, m5'⟩ := hmem g' hg'
      exact (eq_of_common_root (hr g hg).1.1 m1 m1' m5 m5' (hr g hg).2.2 h0).symm
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  push Not at hz
  -- the scales
  obtain ⟨d, hd⟩ : ∃ d : ℤ × ℤ × ℤ → ℝ,
      d = fun g => (g.1 : ℝ) * |root g - (-(g.2.1 : ℝ) / g.1 - root g)| := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ × ℤ × ℤ → ℝ, ρ = fun g => |qv v (root g)| / d g := ⟨_, rfl⟩
  have hdb : ∀ g ∈ S, 1 ≤ d g ∧ d g ≤ 3 * H := by
    intro g hg
    obtain ⟨m1, m2, m3, m4, -⟩ := hmem g hg
    have h0 := (hr g hg).2.2
    unfold qv at h0
    rw [hd]
    exact disc_bounds m1 m2 m3 m4 (hr g hg).1.1 h0
  have hub : ∀ g ∈ S, 1 / (7 * (H : ℝ) ^ 3) ≤ |qv v (root g)| ∧ |qv v (root g)| ≤ 3 * H := by
    intro g hg
    obtain ⟨m1, m2, m3, m4, -⟩ := hmem g hg
    obtain ⟨⟨hxi, hx0, hx1, -⟩, -, h0⟩ := hr g hg
    unfold qv at h0
    exact ⟨liouville_val m1 m2 m3 hv1 hv2 hv3 hxi hx0 hx1 h0 (hz g hg),
      val_le hv1 hv2 hv3 hx0 hx1⟩
  have hH4 : (0 : ℝ) < 21 * (H : ℝ) ^ 4 := by positivity
  have hρlo : ∀ g ∈ S, 1 ≤ ρ g * (21 * (H : ℝ) ^ 4) := by
    intro g hg
    obtain ⟨d1, d3⟩ := hdb g hg
    obtain ⟨u1, -⟩ := hub g hg
    rw [hρ]; dsimp only
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : 1 / (7 * (H : ℝ) ^ 3) * (21 * (H : ℝ) ^ 4) = 3 * H := by field_simp; ring
    nlinarith
  have hρhi : ∀ g ∈ S, ρ g * (21 * (H : ℝ) ^ 4) < 2 ^ (5 * h + 6) := by
    intro g hg
    obtain ⟨d1, -⟩ := hdb g hg
    obtain ⟨-, u3⟩ := hub g hg
    have hρ3 : ρ g ≤ 3 * H := by
      rw [hρ]; dsimp only; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hHh : (H : ℝ) ^ 5 ≤ ((2 : ℝ) ^ h) ^ 5 := by
      have : (H : ℝ) ≤ 2 ^ h := by exact_mod_cast hH
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 5
    have e : (2 : ℝ) ^ (5 * h + 6) = 64 * ((2 : ℝ) ^ h) ^ 5 := by ring
    rw [e]
    calc ρ g * (21 * (H : ℝ) ^ 4) ≤ 3 * H * (21 * (H : ℝ) ^ 4) := by gcongr
      _ = 63 * (H : ℝ) ^ 5 := by ring
      _ < 64 * ((2 : ℝ) ^ h) ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < H by linarith) 5]
  -- the level
  obtain ⟨lev, hlev⟩ : ∃ lev : ℤ × ℤ × ℤ → ℕ,
      lev = fun g => Nat.log 2 ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ := ⟨_, rfl⟩
  have hlevb : ∀ g ∈ S, lev g < 5 * h + 6 ∧ (2 : ℝ) ^ lev g ≤ ρ g * (21 * (H : ℝ) ^ 4) ∧
      ρ g * (21 * (H : ℝ) ^ 4) < 2 ^ (lev g + 1) := by
    intro g hg
    have hz1 := hρlo g hg
    have hfl1 : 1 ≤ ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ := Nat.one_le_floor_iff _ |>.mpr hz1
    have hfl0 : ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ ≠ 0 := by omega
    rw [hlev]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · apply Nat.log_lt_of_lt_pow hfl0
      have := hρhi g hg
      have h2 : (⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ : ℝ) < 2 ^ (5 * h + 6) :=
        lt_of_le_of_lt (Nat.floor_le (by linarith)) this
      exact_mod_cast h2
    · have := Nat.pow_log_le_self 2 hfl0
      have h2 : ((2 ^ Nat.log 2 ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ : ℕ) : ℝ) ≤ (⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ : ℝ) :=
        Nat.cast_le.mpr this
      push_cast at h2
      exact h2.trans (Nat.floor_le (by linarith))
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊
      have h2 : ((⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ + 1 : ℕ) : ℝ) ≤
          ((2 ^ (Nat.log 2 ⌊ρ g * (21 * (H : ℝ) ^ 4)⌋₊ + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr this
      push_cast at h2
      linarith [Nat.lt_floor_add_one (ρ g * (21 * (H : ℝ) ^ 4))]
  -- per level
  have hlevel : ∀ i : ℕ, (((S.filter fun g => lev g = i)).card : ℝ) ≤
      2 + 12 * (3 * (N : ℝ)) ^ lg := by
    intro i
    set R : ℝ := 2 ^ i / (21 * (H : ℝ) ^ 4) with hR
    have hR0 : 0 < R := by positivity
    have hρR : ∀ g ∈ S.filter (fun g => lev g = i), R ≤ ρ g ∧ ρ g < 2 * R := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨-, l2, l3⟩ := hlevb g hg.1
      rw [hg.2] at l2 l3
      constructor
      · rw [hR, div_le_iff₀ hH4]; exact l2
      · rw [hR, mul_div_assoc', lt_div_iff₀ hH4]
        have : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
        linarith
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have key := kcover_rpow (H := H) (S.filter fun g => lev g = i) root
      (fun g hg => (hr g (Finset.mem_filter.mp hg).1).1)
      (δ := 16 / 17 * R) (w := 32 / 15 * N * R) (by positivity) (by positivity) ?diam ?sep
    · calc ((S.filter fun g => lev g = i).card : ℝ) ≤
            2 + 12 * (32 / 15 * N * R / (16 / 17 * R)) ^ lg := key
        _ ≤ 2 + 12 * (3 * (N : ℝ)) ^ lg := by
            have e : 32 / 15 * N * R / (16 / 17 * R) = 34 / 15 * (N : ℝ) := by
              field_simp; ring
            rw [e]
            gcongr
            linarith
    case diam =>
      intro g hg g' hg'
      by_cases hgg : g = g'
      · rw [hgg, sub_self, abs_zero]; positivity
      have hgS := (Finset.mem_filter.mp hg).1
      have hgS' := (Finset.mem_filter.mp hg').1
      obtain ⟨m1, m2, -, -, -⟩ := hmem g hgS
      obtain ⟨m1', m2', -, -, -⟩ := hmem g' hgS'
      obtain ⟨⟨-, hx0, -⟩, hxk, hx⟩ := hr g hgS
      obtain ⟨⟨-, hy0, -⟩, hyk, hy⟩ := hr g' hgS'
      obtain ⟨d1, d2, d3⟩ := hdiff g hgS g' hgS'
      have P := (line_pair hn m1 m2 m1' m2' d1 d2 d3 hx hy hx0 hy0 hxk hyk (by rw [hd]) (by rw [hd])
        (hdb g hgS).1 (hdb g' hgS').1).2
      obtain ⟨r1, r2⟩ := hρR g hg
      obtain ⟨r1', r2'⟩ := hρR g' hg'
      have hdg := (hdb g hgS).1
      have hdg' := (hdb g' hgS').1
      have hu : |qv v (root g)| = ρ g * d g := by
        rw [hρ]; dsimp only; rw [div_mul_cancel₀ _ (by linarith : d g ≠ 0)]
      have hu' : |qv v (root g')| = ρ g' * d g' := by
        rw [hρ]; dsimp only; rw [div_mul_cancel₀ _ (by linarith : d g' ≠ 0)]
      have hjN : ((j g - j g' : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        obtain ⟨w1, w2⟩ := hwin g hgS
        obtain ⟨w1', w2'⟩ := hwin g' hgS'
        have : |j g - j g'| ≤ N := by rw [abs_le]; constructor <;> omega
        rw [← sq_abs]
        have : |((j g - j g' : ℤ) : ℝ)| ≤ N := by
          rw [← Int.cast_abs]; exact_mod_cast this
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hρρ : ρ g * ρ g' ≤ (2 * R) ^ 2 := by
        have := mul_le_mul r2.le r2'.le (by linarith) (by linarith)
        rw [sq]; exact this
      have hdd : 0 < d g * d g' := mul_pos (by linarith) (by linarith)
      have hsq : (root g - root g') ^ 2 ≤ (32 / 15 * N * R) ^ 2 := by
        rw [hu, hu'] at P
        have P' : (15 / 16) ^ 2 * (root g - root g') ^ 2 * (d g * d g') ≤
            (((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g')) * (d g * d g') := by
          linarith
        have P'' := le_of_mul_le_mul_right P' hdd
        have hJ : ((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g') ≤ (N : ℝ) ^ 2 * (2 * R) ^ 2 :=
          mul_le_mul hjN hρρ (mul_pos (by linarith) (by linarith)).le (by positivity)
        calc (root g - root g') ^ 2 = (16 / 15) ^ 2 * ((15 / 16) ^ 2 * (root g - root g') ^ 2) := by
              ring
          _ ≤ (16 / 15) ^ 2 * ((N : ℝ) ^ 2 * (2 * R) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              linarith
          _ = (32 / 15 * N * R) ^ 2 := by ring
      rw [← sq_abs] at hsq
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).mp hsq
    case sep =>
      intro g hg g' hg' hgg
      have hgS := (Finset.mem_filter.mp hg).1
      have hgS' := (Finset.mem_filter.mp hg').1
      obtain ⟨m1, m2, -, -, -⟩ := hmem g hgS
      obtain ⟨m1', m2', -, -, -⟩ := hmem g' hgS'
      obtain ⟨⟨-, hx0, -⟩, hxk, hx⟩ := hr g hgS
      obtain ⟨⟨-, hy0, -⟩, hyk, hy⟩ := hr g' hgS'
      obtain ⟨d1, d2, d3⟩ := hdiff g hgS g' hgS'
      have P := (line_pair hn m1 m2 m1' m2' d1 d2 d3 hx hy hx0 hy0 hxk hyk (by rw [hd]) (by rw [hd])
        (hdb g hgS).1 (hdb g' hgS').1).1
      obtain ⟨r1, r2⟩ := hρR g hg
      obtain ⟨r1', r2'⟩ := hρR g' hg'
      have hdg := (hdb g hgS).1
      have hdg' := (hdb g' hgS').1
      have hu : |qv v (root g)| = ρ g * d g := by
        rw [hρ]; dsimp only; rw [div_mul_cancel₀ _ (by linarith : d g ≠ 0)]
      have hu' : |qv v (root g')| = ρ g' * d g' := by
        rw [hρ]; dsimp only; rw [div_mul_cancel₀ _ (by linarith : d g' ≠ 0)]
      have hj1 : (1 : ℝ) ≤ ((j g - j g' : ℤ) : ℝ) ^ 2 := by
        have hne : j g - j g' ≠ 0 := fun h0 => hgg (hjinj g hgS g' hgS' (by omega))
        have : (1 : ℤ) ≤ (j g - j g') ^ 2 := by
          have := Int.one_le_abs hne
          nlinarith [sq_abs (j g - j g')]
        exact_mod_cast this
      have hρρ : R ^ 2 ≤ ρ g * ρ g' := by
        have := mul_le_mul r1 r1' hR0.le (by linarith)
        rw [sq]; exact this
      have hdd : 0 < d g * d g' := mul_pos (by linarith) (by linarith)
      have hsq : (16 / 17 * R) ^ 2 ≤ (root g - root g') ^ 2 := by
        rw [hu, hu'] at P
        have P' : ((16 / 17) ^ 2 * (((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g'))) * (d g * d g') ≤
            (root g - root g') ^ 2 * (d g * d g') := by
          linarith
        have P'' := le_of_mul_le_mul_right P' hdd
        have hJ : R ^ 2 ≤ ((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g') :=
          calc R ^ 2 ≤ ρ g * ρ g' := hρρ
            _ = 1 * (ρ g * ρ g') := (one_mul _).symm
            _ ≤ ((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g') :=
                mul_le_mul_of_nonneg_right hj1 (mul_pos (by linarith) (by linarith)).le
        calc (16 / 17 * R) ^ 2 = (16 / 17) ^ 2 * R ^ 2 := by ring
          _ ≤ (16 / 17) ^ 2 * (((j g - j g' : ℤ) : ℝ) ^ 2 * (ρ g * ρ g')) :=
              mul_le_mul_of_nonneg_left hJ (by norm_num)
          _ ≤ _ := P''
      rw [← sq_abs (root g - root g')] at hsq
      exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).mp hsq
  -- sum over levels
  have hmaps : (S : Set (ℤ × ℤ × ℤ)).MapsTo lev (Finset.range (5 * h + 6)) := by
    intro g hg
    rw [Finset.coe_range, Set.mem_Iio]
    exact (hlevb g hg).1
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hcardR : (S.card : ℝ) = ∑ i ∈ Finset.range (5 * h + 6),
      (((S.filter fun g => lev g = i)).card : ℝ) := by
    rw [hcard]; push_cast; rfl
  rw [hcardR]
  calc ∑ i ∈ Finset.range (5 * h + 6), (((S.filter fun g => lev g = i)).card : ℝ)
      ≤ ∑ _i ∈ Finset.range (5 * h + 6), (2 + 12 * (3 * (N : ℝ)) ^ lg) :=
        Finset.sum_le_sum fun i _ => hlevel i
    _ = (5 * h + 6) * (2 + 12 * (3 * (N : ℝ)) ^ lg) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 1 + (5 * h + 6) * (2 + 12 * (3 * (N : ℝ)) ^ lg) := by linarith

/-! ## A short vector and the classes of a rank-three cell -/

/-- **Dirichlet.**  For `t ∈ [0,1]` and `A ≥ 1` there is a nonzero primitive integer triple with
`|v₁|, |v₂| ≤ A`, `|v₃| ≤ 2A + 1` and `|v(t)| A (A + 2) ≤ 1`. -/
theorem dirichlet_vec (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ v : ℤ × ℤ × ℤ, Int.gcd v.1 (Int.gcd v.2.1 v.2.2) = 1 ∧ |v.1| ≤ A ∧ |v.2.1| ≤ A ∧
      |v.2.2| ≤ 2 * A + 1 ∧ |qv v t| * ((A : ℝ) * (A + 2)) ≤ 1 := by
  classical
  set M : ℕ := A * (A + 2) with hM
  have hM0 : (0 : ℝ) < M := by rw [hM]; push_cast; positivity
  let u : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) * t ^ 2 + p.2 * t
  let bin : ℕ × ℕ → ℕ := fun p => ⌊Int.fract (u p) * M⌋₊
  have hmaps : Set.MapsTo bin (Finset.range (A + 1) ×ˢ Finset.range (A + 1) : Finset _)
      (Finset.range M : Finset ℕ) := by
    intro p _
    simp only [Finset.coe_range, Set.mem_Iio, bin]
    have h1 := Int.fract_lt_one (u p)
    have h0 := Int.fract_nonneg (u p)
    apply (Nat.floor_lt (by positivity)).mpr
    nlinarith
  have hcard : (Finset.range M).card < (Finset.range (A + 1) ×ˢ Finset.range (A + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, hM]; nlinarith
  obtain ⟨p, hp, p', hp', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hp'
  -- the fractional parts are close
  have hclose : |Int.fract (u p) - Int.fract (u p')| < 1 / M := by
    have b1 := Nat.floor_le (show 0 ≤ Int.fract (u p) * M by
      have := Int.fract_nonneg (u p); positivity)
    have b2 := Nat.lt_floor_add_one (Int.fract (u p) * M)
    have b1' := Nat.floor_le (show 0 ≤ Int.fract (u p') * M by
      have := Int.fract_nonneg (u p'); positivity)
    have b2' := Nat.lt_floor_add_one (Int.fract (u p') * M)
    simp only [bin] at heq
    rw [heq] at b1 b2
    rw [abs_sub_lt_iff, lt_div_iff₀ hM0, lt_div_iff₀ hM0, sub_mul, sub_mul]
    constructor <;> linarith
  set w : ℤ × ℤ × ℤ := ((p.1 : ℤ) - p'.1, (p.2 : ℤ) - p'.2, ⌊u p'⌋ - ⌊u p⌋) with hw
  have hwt : qv w t = Int.fract (u p) - Int.fract (u p') := by
    simp only [qv, hw, Int.fract, u]; push_cast; ring
  have hw1 : |w.1| ≤ A := by simp only [hw]; rw [abs_le]; constructor <;> omega
  have hw2 : |w.2.1| ≤ A := by simp only [hw]; rw [abs_le]; constructor <;> omega
  have hw3 : |w.2.2| ≤ 2 * A + 1 := by
    have hc : ((w.2.2 : ℤ) : ℝ) = (u p' - u p) + (Int.fract (u p) - Int.fract (u p')) := by
      simp only [hw, Int.fract]; push_cast; ring
    have hdu : |u p' - u p| ≤ 2 * A := by
      simp only [u]
      have e : (p'.1 : ℝ) * t ^ 2 + p'.2 * t - (p.1 * t ^ 2 + p.2 * t) =
          ((p'.1 : ℝ) - p.1) * t ^ 2 + ((p'.2 : ℝ) - p.2) * t := by ring
      rw [e]
      have q1 : (p.1 : ℝ) ≤ A := by exact_mod_cast Nat.lt_succ_iff.mp hp.1
      have q1' : (p'.1 : ℝ) ≤ A := by exact_mod_cast Nat.lt_succ_iff.mp hp'.1
      have q2 : (p.2 : ℝ) ≤ A := by exact_mod_cast Nat.lt_succ_iff.mp hp.2
      have q2' : (p'.2 : ℝ) ≤ A := by exact_mod_cast Nat.lt_succ_iff.mp hp'.2
      have z1 := (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)
      have z1' := (Nat.cast_nonneg p'.1 : (0 : ℝ) ≤ p'.1)
      have z2 := (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)
      have z2' := (Nat.cast_nonneg p'.2 : (0 : ℝ) ≤ p'.2)
      have a1 : |(p'.1 : ℝ) - p.1| ≤ A := by rw [abs_le]; constructor <;> linarith
      have a2 : |(p'.2 : ℝ) - p.2| ≤ A := by rw [abs_le]; constructor <;> linarith
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      calc |((p'.1 : ℝ) - p.1) * t ^ 2 + ((p'.2 : ℝ) - p.2) * t|
          ≤ |(p'.1 : ℝ) - p.1| * t ^ 2 + |(p'.2 : ℝ) - p.2| * t := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg ht0]
        _ ≤ A * 1 + A * 1 := by gcongr
        _ = 2 * A := by ring
    have hM1 : 1 / (M : ℝ) ≤ 1 := by
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
      rw [div_le_one hM0]; rw [hM]; push_cast; nlinarith
    have : |((w.2.2 : ℤ) : ℝ)| < 2 * A + 1 := by
      rw [hc]
      calc |u p' - u p + (Int.fract (u p) - Int.fract (u p'))|
          ≤ |u p' - u p| + |Int.fract (u p) - Int.fract (u p')| := abs_add_le _ _
        _ < 2 * A + 1 := by linarith
    have : |w.2.2| < 2 * A + 1 := by
      rw [← Int.cast_abs] at this; exact_mod_cast this
    omega
  have hw0 : Int.gcd w.1 (Int.gcd w.2.1 w.2.2) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    have h2' : Int.gcd w.2.1 w.2.2 = 0 := by exact_mod_cast h2
    rw [Int.gcd_eq_zero_iff] at h2'
    obtain ⟨h2, h3⟩ := h2'
    apply hne
    simp only [hw] at h1 h2
    exact Prod.ext (by omega) (by omega)
  obtain ⟨g, q1, q2, q3, hg, e1, e2, e3, hprim⟩ :=
    NormalNumbers.BorelClass.PlaneCentre.exists_primitive w.1 w.2.1 w.2.2 hw0
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have shrink : ∀ {z q : ℤ} {B : ℤ}, z = g * q → |z| ≤ B → |q| ≤ B := by
    intro z q B hz hzB
    have : |q| ≤ |z| := by
      rw [hz, abs_mul]
      have : (1 : ℤ) ≤ |(g : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hg
      nlinarith [abs_nonneg q]
    omega
  refine ⟨(q1, q2, q3), hprim, shrink e1 hw1, shrink e2 hw2, shrink e3 hw3, ?_⟩
  have hqt : qv w t = g * qv (q1, q2, q3) t := by
    simp only [qv]; rw [e1, e2, e3]; push_cast; ring
  have hlt : |qv w t| * M ≤ 1 := by
    rw [hwt]; have := hclose; rw [lt_div_iff₀ hM0] at this; linarith
  have : |qv (q1, q2, q3) t| ≤ |qv w t| := by
    rw [hqt, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)]
    nlinarith [abs_nonneg (qv (q1, q2, q3) t)]
  have hMeq : ((A : ℝ) * (A + 2)) = M := by rw [hM]; push_cast; ring
  rw [hMeq]
  nlinarith

/-- The cross product with `v`. -/
def crs (v f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (f.2.1 * v.2.2 - f.2.2 * v.2.1, f.2.2 * v.1 - f.1 * v.2.2, f.1 * v.2.1 - f.2.1 * v.1)

/-- Same cross product with a primitive `v`: the difference is an integer multiple of `v`. -/
theorem line_coord {v f g : ℤ × ℤ × ℤ} {s₁ s₂ s₃ : ℤ}
    (hs : s₁ * v.1 + s₂ * v.2.1 + s₃ * v.2.2 = 1) (h : crs v g = crs v f) :
    g.1 = f.1 + (s₁ * (g.1 - f.1) + s₂ * (g.2.1 - f.2.1) + s₃ * (g.2.2 - f.2.2)) * v.1 ∧
      g.2.1 = f.2.1 + (s₁ * (g.1 - f.1) + s₂ * (g.2.1 - f.2.1) + s₃ * (g.2.2 - f.2.2)) * v.2.1 ∧
      g.2.2 = f.2.2 + (s₁ * (g.1 - f.1) + s₂ * (g.2.1 - f.2.1) + s₃ * (g.2.2 - f.2.2)) * v.2.2 := by
  simp only [crs, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(g.1 - f.1)) * hs + s₂ * h3 - s₃ * h2
  · linear_combination (-(g.2.1 - f.2.1)) * hs - s₁ * h3 + s₃ * h1
  · linear_combination (-(g.2.2 - f.2.2)) * hs + s₁ * h2 - s₂ * h1

/-- Members of a cell lie in the body around its centre. -/
theorem cell_body {H n k : ℕ} {f : ℤ × ℤ × ℤ} (hf : f ∈ cellPolys H n k) :
    f ∈ bodyPoints H (((k : ℝ) + 1 / 2) / 2 ^ n) (3 * H / (2 * 2 ^ n)) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨ha, haH, hb, hc, -, x, -, hx0, hx1, hxk, hx⟩ := mem_cellPolys.mp hf
  have k1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * x by positivity)
  have k2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x)
  rw [hxk] at k1 k2
  have hkn : (k : ℝ) + 1 ≤ 2 ^ n := by
    have : (k : ℝ) < 2 ^ n := by nlinarith
    have : k < 2 ^ n := by exact_mod_cast this
    exact_mod_cast this
  set t : ℝ := ((k : ℝ) + 1 / 2) / 2 ^ n with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hp]; linarith
  have hd : |x - t| ≤ 1 / (2 * 2 ^ n) := by
    have e : x - t = ((2 : ℝ) ^ n * x - (k + 1 / 2)) / 2 ^ n := by
      rw [ht]; field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity)]
    have : |(2 : ℝ) ^ n * x - (k + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  have hv := NormalNumbers.BorelClass.CubicCell.value_bound (H := H) (a := f.1) (b := f.2.1) (c := f.2.2)
    (by rw [abs_of_pos ha]; exact haH) hb ht0 ht1 hx0.le hx1.le hx hd
  refine ⟨by rw [abs_of_pos ha]; exact haH, hb, hc, ?_⟩
  calc |(f.1 : ℝ) * t ^ 2 + f.2.1 * t + f.2.2| ≤ 1 / (2 * 2 ^ n) * (3 * H) := hv
    _ = 3 * H / (2 * 2 ^ n) := by ring

/-- The trichotomy of `LatticeAssembly.cell_trichotomy`, with the rank-three case named. -/
theorem cell_trichotomy' {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) :
    (cellPolys H n k).card ≤ 1 ∨
      (∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0) ∨
      ∃ (p₁ p₂ : ℤ) (q : ℕ), PlaneCell H n k p₁ p₂ q := by
  classical
  by_cases h1 : (cellPolys H n k).card ≤ 1
  · exact Or.inl h1
  right
  obtain ⟨root, hroot⟩ := cell_root H n k
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  obtain ⟨f₀, hf₀⟩ : (cellPolys H n k).Nonempty := Finset.card_pos.mp (by omega)
  have hH1 : (1 : ℝ) ≤ H := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp hf₀
    exact_mod_cast (show (1 : ℤ) ≤ H by omega)
  by_cases h3 : ∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k,
      det3 f g m ≠ 0
  · left; exact h3
  right
  push Not at h3
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp (by omega : 1 < (cellPolys H n k).card)
  obtain ⟨ha, haH, hb, hc, hpf, -⟩ := mem_cellPolys.mp hf
  obtain ⟨ha', haH', hb', hc', hpg, -⟩ := mem_cellPolys.mp hg
  obtain ⟨hxi, hx0, hx1, hxk, hx⟩ := hroot f hf
  obtain ⟨-, hy0, hy1, hyk, hy⟩ := hroot g hg
  -- the third cross-product entry is nonzero
  have hN₃ : f.1 * g.2.1 - f.2.1 * g.1 ≠ 0 := by
    intro h0
    have hconst : g.1 * f.2.2 - f.1 * g.2.2 ≠ 0 := by
      intro hc0
      apply hfg
      have := prim_eq_of_cross ha ha' hpf hpg (by linarith [h0]) (by linarith [hc0])
      simpa using this
    have hval : (g.1 : ℝ) * 0 - f.1 * ((g.1 : ℝ) * root f ^ 2 + g.2.1 * root f + g.2.2) =
        ((g.1 * f.2.2 - f.1 * g.2.2 : ℤ) : ℝ) := by
      have h0R : ((f.1 * g.2.1 - f.2.1 * g.1 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h0R ⊢
      linear_combination (-(g.1 : ℝ)) * hx - root f * h0R
    have hgx : |(g.1 : ℝ) * root f ^ 2 + g.2.1 * root f + g.2.2| ≤ 1 / 2 ^ n * (3 * H) :=
      CubicCell.value_bound (H := H) (by rw [abs_of_pos ha']; exact haH') hb' hx0.le hx1.le
        hy0.le hy1.le hy (CubicCell.abs_sub_le_of_same_cell hx0.le hy0.le (hxk.trans hyk.symm))
    have hone : (1 : ℝ) ≤ |((g.1 * f.2.2 - f.1 * g.2.2 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hconst
    rw [← hval, mul_zero, zero_sub, abs_neg, abs_mul] at hone
    have hfa : |(f.1 : ℝ)| ≤ H := by
      rw [abs_of_pos (by exact_mod_cast ha)]; exact_mod_cast haH
    have hprod := mul_le_mul hfa hgx (abs_nonneg _) (by positivity)
    have : (H : ℝ) * (1 / 2 ^ n * (3 * H)) ≤ 3 / 16 := by
      rw [show (H : ℝ) * (1 / 2 ^ n * (3 * H)) = 3 * H ^ 2 / 2 ^ n by ring,
        div_le_div_iff₀ hp (by norm_num)]
      linarith
    linarith
  have hg0 : Int.gcd (f.2.1 * g.2.2 - f.2.2 * g.2.1)
      (Int.gcd (f.2.2 * g.1 - f.1 * g.2.2) (f.1 * g.2.1 - f.2.1 * g.1)) ≠ 0 := by
    intro h0
    obtain ⟨-, h2⟩ := Int.gcd_eq_zero_iff.mp h0
    have h2' : Int.gcd (f.2.2 * g.1 - f.1 * g.2.2) (f.1 * g.2.1 - f.2.1 * g.1) = 0 := by
      exact_mod_cast h2
    exact hN₃ (Int.gcd_eq_zero_iff.mp h2').2
  obtain ⟨g₀, r₁, r₂, r₃, hg₀, e₁, e₂, e₃, hprim⟩ := PlaneCentre.exists_primitive _ _ _ hg0
  have hperpN : ∀ m ∈ cellPolys H n k, m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃ = 0 := by
    intro m hm
    have hd := h3 f hf g hg m hm
    have e : det3 f g m = (g₀ : ℤ) * (m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃) := by
      have : (g₀ : ℤ) * (m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃) =
          m.1 * ((g₀ : ℤ) * r₁) + m.2.1 * ((g₀ : ℤ) * r₂) + m.2.2 * ((g₀ : ℤ) * r₃) := by ring
      rw [this, ← e₁, ← e₂, ← e₃]
      simp only [det3]; ring
    rw [e] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by exact_mod_cast hg₀.ne')
  have hr₃ : r₃ ≠ 0 := by rintro rfl; apply hN₃; rw [e₃, mul_zero]
  obtain ⟨s₁, s₂, s₃, hs₃, hsprim, hsperp⟩ : ∃ s₁ s₂ s₃ : ℤ, 0 < s₃ ∧
      Int.gcd s₁ (Int.gcd s₂ s₃) = 1 ∧
      ∀ m ∈ cellPolys H n k, m.1 * s₁ + m.2.1 * s₂ + m.2.2 * s₃ = 0 := by
    rcases lt_or_gt_of_ne hr₃ with hneg | hpos
    · refine ⟨-r₁, -r₂, -r₃, by omega, by simpa using hprim, fun m hm => ?_⟩
      linear_combination -(hperpN m hm)
    · exact ⟨r₁, r₂, r₃, hpos, hprim, hperpN⟩
  have hq : ((s₃.toNat : ℕ) : ℤ) = s₃ := Int.toNat_of_nonneg hs₃.le
  refine ⟨s₁, s₂, s₃.toNat, by omega, by rw [hq]; exact hsprim, ?_,
    fun m hm => by rw [hq]; exact hsperp m hm⟩
  rw [hq]
  intro hD0
  have hs₃R : (s₃ : ℝ) ≠ 0 := by exact_mod_cast hs₃.ne'
  have hint : f.1 * s₂ ^ 2 + f.2.1 * s₂ * s₃ + f.2.2 * s₃ ^ 2 = 0 := by
    linear_combination f.1 * hD0 + s₃ * (hsperp f hf)
  have hintR : (f.1 : ℝ) * s₂ ^ 2 + f.2.1 * s₂ * s₃ + f.2.2 * s₃ ^ 2 = 0 := by
    exact_mod_cast hint
  have hprod : ((s₃ : ℝ) * root f - s₂) * ((f.1 : ℝ) * (s₃ * root f + s₂) + f.2.1 * s₃) = 0 := by
    linear_combination (s₃ : ℝ) ^ 2 * hx - hintR
  rcases mul_eq_zero.mp hprod with h | h
  · apply hxi
    refine ⟨(s₂ : ℚ) / s₃, ?_⟩
    push_cast
    rw [div_eq_iff hs₃R]; linarith
  · apply hxi
    have hf1 : (f.1 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨(-(f.2.1 * s₃ + f.1 * s₂) : ℚ) / (f.1 * s₃), ?_⟩
    push_cast
    rw [div_eq_iff (mul_ne_zero hf1 hs₃R)]; linarith


set_option maxHeartbeats 4000000 in
/-- **Exceptions in a rank-three cell.**  If three members of the cell are independent, and
`A, J ≥ 1` satisfy `J (2A + 1) ≤ H`, `2^(n+1) J ≤ 3 H A (A + 2)` (so `J v` lies in the body),
the members with an exception root number at most `2^21 (5h + 7) H³ 2^-n (J + 1)^(λ − 1)`. -/
theorem rank3_exc_le {H n k h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    (h3 : ∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k, det3 f g m ≠ 0)
    {A J : ℕ} (hA : 1 ≤ A) (hJ : 1 ≤ J) (hJA : J * (2 * A + 1) ≤ H)
    (hJη : 2 * (2 : ℝ) ^ n * J ≤ 3 * H * (A * (A + 2))) :
    ((excPolys H n k).card : ℝ) ≤
      2 ^ 21 * (5 * h + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) := by
  classical
  obtain ⟨f₁, hf₁, g₁, hg₁, m₁, hm₁, hdet⟩ := h3
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨ha₁, haH₁, -, -, -, x₁, -, hx0, hx1, hxk, -⟩ := mem_cellPolys.mp hf₁
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (show (1 : ℤ) ≤ H by omega)
  have k1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * x₁ by positivity)
  have k2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x₁)
  rw [hxk] at k1 k2
  have hkn : (k : ℝ) + 1 ≤ 2 ^ n := by
    have : (k : ℝ) < 2 ^ n := by nlinarith
    have : k < 2 ^ n := by exact_mod_cast this
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((k : ℝ) + 1 / 2) / 2 ^ n := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 3 * H / (2 * 2 ^ n) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hp]; linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hbody : ∀ f ∈ cellPolys H n k, f ∈ bodyPoints H t η := fun f hf => by
    rw [ht, hη]; exact cell_body hf
  obtain ⟨v, hvp, hv1, hv2, hv3, hvt⟩ := dirichlet_vec t ht0 ht1 A hA
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  -- the multiples of `v` in the body
  let P : ℕ → Prop := fun m => |(m : ℤ) * v.1| ≤ H ∧ |(m : ℤ) * v.2.1| ≤ H ∧
    |(m : ℤ) * v.2.2| ≤ H ∧ |(m : ℝ) * qv v t| ≤ η
  have hJH : J ≤ H := by nlinarith
  have hPJ : P J := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ J)]; nlinarith [abs_nonneg v.1]
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ J)]; nlinarith [abs_nonneg v.2.1]
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ J)]
      have : (J : ℤ) * (2 * A + 1) ≤ H := by exact_mod_cast hJA
      nlinarith [abs_nonneg v.2.2]
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ J)]
      have hAA : (0 : ℝ) < A * (A + 2) := by positivity
      have h1 : (J : ℝ) * (|qv v t| * (A * (A + 2))) ≤ J := by nlinarith
      have h2 : (J : ℝ) ≤ η * (A * (A + 2)) := by
        rw [hη, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      have : (J : ℝ) * |qv v t| * (A * (A + 2)) ≤ η * (A * (A + 2)) := by nlinarith
      exact le_of_mul_le_mul_right this hAA
  obtain ⟨J', hJ'⟩ : ∃ J' : ℕ, J' = Nat.findGreatest P H := ⟨_, rfl⟩
  have hJ'J : J ≤ J' := by rw [hJ']; exact Nat.le_findGreatest hJH hPJ
  have hPJ' : P J' := by rw [hJ']; exact Nat.findGreatest_spec hJH hPJ
  have hvne : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    rw [c1, c2, c3] at hvp
    simp at hvp
  have hmax : ∀ m : ℕ, P m → m ≤ J' := by
    intro m hm
    by_cases hmH : m ≤ H
    · rw [hJ']; exact Nat.le_findGreatest hmH hm
    · exfalso
      push Not at hmH
      obtain ⟨m1, m2, m3, -⟩ := hm
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)] at m1 m2 m3
      have hmH' : (H : ℤ) < m := by exact_mod_cast hmH
      rcases hvne with h0 | h0 | h0
      · have := Int.one_le_abs h0; nlinarith
      · have := Int.one_le_abs h0; nlinarith
      · have := Int.one_le_abs h0; nlinarith
  have hvH : |v.1| ≤ H ∧ |v.2.1| ≤ H ∧ |v.2.2| ≤ H := by
    obtain ⟨p1, p2, p3, -⟩ := hPJ
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ J)] at p1 p2 p3
    have : (1 : ℤ) ≤ J := by exact_mod_cast hJ
    exact ⟨le_trans (le_mul_of_one_le_left (abs_nonneg _) this) p1,
      le_trans (le_mul_of_one_le_left (abs_nonneg _) this) p2,
      le_trans (le_mul_of_one_le_left (abs_nonneg _) this) p3⟩
  obtain ⟨s₁, s₂, s₃, hs⟩ := NormalNumbers.BorelClass.CrowdedK.bezout3' hvp
  set E := excPolys H n k with hE
  have hEB : ∀ f ∈ E, f ∈ bodyPoints H t η := fun f hf => hbody f (excPolys_subset H n k hf)
  set C := E.image (crs v) with hC
  have hrep : ∀ c ∈ C, ∃ f ∈ E, crs v f = c := fun c hc => by
    obtain ⟨f, hf, e⟩ := Finset.mem_image.mp hc; exact ⟨f, hf, e⟩
  choose! rep hrepE hrepc using hrep
  -- the value identity on a line
  have hqv : ∀ (f : ℤ × ℤ × ℤ) (i : ℤ) (g : ℤ × ℤ × ℤ), g.1 = f.1 + i * v.1 →
      g.2.1 = f.2.1 + i * v.2.1 → g.2.2 = f.2.2 + i * v.2.2 →
      qv g t = qv f t + i * qv v t := by
    intro f i g e1 e2 e3
    simp only [qv]; rw [e1, e2, e3]; push_cast; ring
  -- one fiber
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, Mf = 1 + (5 * h + 6) * (2 + 12 * (3 * ((4 * J' + 3 : ℕ) : ℝ)) ^ lg) :=
    ⟨_, rfl⟩
  have hfib : ∀ c ∈ C, (((E.filter fun f => crs v f = c)).card : ℝ) ≤ Mf := by
    intro c hc
    set f₀ := rep c
    have hf₀ := hEB f₀ (hrepE c hc)
    rw [hMf]
    refine line_exc_le hn hH f₀ v hvH.1 hvH.2.1 hvH.2.2 _ (Finset.filter_subset _ _)
      (fun g => s₁ * (g.1 - f₀.1) + s₂ * (g.2.1 - f₀.2.1) + s₃ * (g.2.2 - f₀.2.2))
      (-(2 * J' + 1 : ℤ)) (4 * J' + 3) ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg
      exact line_coord hs (hg.2.trans (hrepc c hc).symm)
    · intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨e1, e2, e3⟩ := line_coord hs (hg.2.trans (hrepc c hc).symm)
      set i := s₁ * (g.1 - f₀.1) + s₂ * (g.2.1 - f₀.2.1) + s₃ * (g.2.2 - f₀.2.2) with hi
      have hgB := hEB g hg.1
      obtain ⟨b1, b2, b3, b4⟩ := hgB
      obtain ⟨c1, c2, c3, c4⟩ := hf₀
      have q := hqv f₀ i g e1 e2 e3
      have i1 : |i * v.1| ≤ 2 * H := by
        have : i * v.1 = g.1 - f₀.1 := by linarith
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have i2 : |i * v.2.1| ≤ 2 * H := by
        have : i * v.2.1 = g.2.1 - f₀.2.1 := by linarith
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have i3 : |i * v.2.2| ≤ 2 * H := by
        have : i * v.2.2 = g.2.2 - f₀.2.2 := by linarith
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have i4 : |(i : ℝ) * qv v t| ≤ 2 * η := by
        have : (i : ℝ) * qv v t = qv g t - qv f₀ t := by linarith
        rw [this]
        exact (abs_sub _ _).trans (by simp only [qv] at b4 c4 ⊢; linarith)
      set m : ℕ := i.natAbs / 2 with hm
      have hm2 : 2 * (m : ℤ) ≤ |i| := by
        rw [Int.abs_eq_natAbs]; have := Nat.div_mul_le_self i.natAbs 2; omega
      have hPm : P m := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
          rw [abs_mul] at i1; nlinarith [abs_nonneg v.1]
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
          rw [abs_mul] at i2; nlinarith [abs_nonneg v.2.1]
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
          rw [abs_mul] at i3; nlinarith [abs_nonneg v.2.2]
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
          rw [abs_mul] at i4
          have hm2R : 2 * (m : ℝ) ≤ |(i : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast hm2
          nlinarith [abs_nonneg (qv v t)]
      have hmJ := hmax m hPm
      have : i.natAbs ≤ 2 * J' + 1 := by omega
      constructor <;> omega
  -- the number of fibers
  let Φ : (ℤ × ℤ × ℤ) × ℕ → ℤ × ℤ × ℤ := fun p =>
    ((rep p.1).1 + p.2 * v.1, (rep p.1).2.1 + p.2 * v.2.1, (rep p.1).2.2 + p.2 * v.2.2)
  have hcrsΦ : ∀ p : (ℤ × ℤ × ℤ) × ℕ, p.1 ∈ C → crs v (Φ p) = p.1 := by
    intro p hp
    rw [← hrepc p.1 hp]
    simp only [crs, Φ]
    ext <;> simp <;> ring
  have hinj : Set.InjOn Φ (C ×ˢ Finset.range (J' + 1) : Finset _) := by
    intro p hp p' hp' he
    rw [Finset.coe_product, Set.mem_prod] at hp hp'
    have hc : p.1 = p'.1 := by
      rw [← hcrsΦ p hp.1, ← hcrsΦ p' hp'.1, he]
    have e := he
    simp only [Φ, Prod.mk.injEq] at e
    rw [hc] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hm : p.2 = p'.2 := by
      rcases hvne with h0 | h0 | h0
      · have : ((p.2 : ℤ) - p'.2) * v.1 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right h0; omega
      · have : ((p.2 : ℤ) - p'.2) * v.2.1 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right h0; omega
      · have : ((p.2 : ℤ) - p'.2) * v.2.2 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right h0; omega
    exact Prod.ext hc hm
  have hT : ∀ y ∈ (C ×ˢ Finset.range (J' + 1)).image Φ, y ∈ bodyPoints (2 * H) t (2 * η) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨r1, r2, r3, r4⟩ := hEB _ (hrepE p.1 hp.1)
    obtain ⟨w1, w2, w3, w4⟩ := hPJ'
    have hmJ : (p.2 : ℤ) ≤ J' := by exact_mod_cast Nat.lt_succ_iff.mp hp.2
    have hmJR : (p.2 : ℝ) ≤ J' := by exact_mod_cast Nat.lt_succ_iff.mp hp.2
    have sc : ∀ z : ℤ, |(p.2 : ℤ) * z| ≤ |(J' : ℤ) * z| := fun z => by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p.2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ J')]
      exact mul_le_mul_of_nonneg_right hmJ (abs_nonneg _)
    have hq := hqv (rep p.1) p.2 (Φ p) rfl rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · push_cast
      exact (abs_add_le _ _).trans (by linarith [sc v.1])
    · push_cast
      exact (abs_add_le _ _).trans (by linarith [sc v.2.1])
    · push_cast
      exact (abs_add_le _ _).trans (by linarith [sc v.2.2])
    · have : |((p.2 : ℤ) : ℝ) * qv v t| ≤ |(J' : ℝ) * qv v t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p.2 : ℤ) : ℝ)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ J')]
        push_cast
        exact mul_le_mul_of_nonneg_right hmJR (abs_nonneg _)
      have e : (Φ p).1 * t ^ 2 + (Φ p).2.1 * t + (Φ p).2.2 = qv (Φ p) t := rfl
      show |((Φ p).1 : ℝ) * t ^ 2 + (Φ p).2.1 * t + (Φ p).2.2| ≤ 2 * η
      rw [e, hq]
      have r4' : |qv (rep p.1) t| ≤ η := r4
      exact (abs_add_le _ _).trans (by linarith)
  have hind : ∃ f ∈ bodyPoints (2 * H) t (2 * η), ∃ g ∈ bodyPoints (2 * H) t (2 * η),
      ∃ m ∈ bodyPoints (2 * H) t (2 * η), det3 f g m ≠ 0 := by
    have sub : ∀ f ∈ cellPolys H n k, f ∈ bodyPoints (2 * H) t (2 * η) := by
      intro f hf
      obtain ⟨b1, b2, b3, b4⟩ := hbody f hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · push_cast; linarith [abs_nonneg f.1]
      · push_cast; linarith [abs_nonneg f.2.1]
      · push_cast; linarith [abs_nonneg f.2.2]
      · linarith
    exact ⟨f₁, sub f₁ hf₁, g₁, sub g₁ hg₁, m₁, sub m₁ hm₁, hdet⟩
  have hcount := rank3_card_le (2 * H) t (2 * η) (by positivity) _ hT hind
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range] at hcount
  push_cast at hcount
  -- `#C (J' + 1) ≤ 6144 H³ / 2^n`
  have hCJ : (C.card : ℝ) * ((J' : ℝ) + 1) ≤ 6144 * (H : ℝ) ^ 3 / 2 ^ n := by
    calc (C.card : ℝ) * ((J' : ℝ) + 1) ≤ 512 * (2 * (H : ℝ)) ^ 2 * (2 * η) := hcount
      _ = 6144 * (H : ℝ) ^ 3 / 2 ^ n := by rw [hη]; field_simp; ring
  -- sum over fibers
  have hmaps : (E : Set (ℤ × ℤ × ℤ)).MapsTo (crs v) C := fun f hf =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hf)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hER : (E.card : ℝ) ≤ C.card * Mf := by
    have : (E.card : ℝ) = ∑ c ∈ C, (((E.filter fun f => crs v f = c)).card : ℝ) := by
      rw [hsum]; push_cast; rfl
    rw [this]
    calc ∑ c ∈ C, (((E.filter fun f => crs v f = c)).card : ℝ) ≤ ∑ _c ∈ C, Mf :=
          Finset.sum_le_sum hfib
      _ = C.card * Mf := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the arithmetic
  have hlg0 := lg_nonneg
  have hlg1 := lg_le_one
  have hX1 : (1 : ℝ) ≤ ((J' : ℝ) + 1) ^ lg :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg J' : (0 : ℝ) ≤ J')]) hlg0
  have hJ'0 : (0 : ℝ) < (J' : ℝ) + 1 := by positivity
  have hMf : Mf ≤ 183 * (5 * h + 7) * ((J' : ℝ) + 1) ^ lg := by
    rw [hMf]
    have h15 : (3 * ((4 * J' + 3 : ℕ) : ℝ)) ^ lg ≤ 15 * ((J' : ℝ) + 1) ^ lg := by
      calc (3 * ((4 * J' + 3 : ℕ) : ℝ)) ^ lg ≤ (15 * ((J' : ℝ) + 1)) ^ lg := by
            apply Real.rpow_le_rpow (by positivity) _ hlg0
            push_cast; linarith [(Nat.cast_nonneg J' : (0 : ℝ) ≤ J')]
        _ = (15 : ℝ) ^ lg * ((J' : ℝ) + 1) ^ lg := Real.mul_rpow (by norm_num) hJ'0.le
        _ ≤ 15 * ((J' : ℝ) + 1) ^ lg := by
            gcongr; exact rpow_lg_le_self (by norm_num)
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    nlinarith
  have hsplit : ((J' : ℝ) + 1) ^ lg = ((J' : ℝ) + 1) ^ (lg - 1) * ((J' : ℝ) + 1) := by
    rw [← Real.rpow_add_one hJ'0.ne']; ring_nf
  have hmono : ((J' : ℝ) + 1) ^ (lg - 1) ≤ ((J : ℝ) + 1) ^ (lg - 1) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · have : (J : ℝ) ≤ J' := by exact_mod_cast hJ'J
      linarith
    · linarith
  have hY0 : 0 ≤ ((J' : ℝ) + 1) ^ (lg - 1) := by positivity
  calc (E.card : ℝ) ≤ C.card * Mf := hER
    _ ≤ C.card * (183 * (5 * h + 7) * ((J' : ℝ) + 1) ^ lg) := by gcongr
    _ = (C.card * ((J' : ℝ) + 1)) * (183 * (5 * h + 7) * ((J' : ℝ) + 1) ^ (lg - 1)) := by
        rw [hsplit]; ring
    _ ≤ (6144 * (H : ℝ) ^ 3 / 2 ^ n) * (183 * (5 * h + 7) * ((J' : ℝ) + 1) ^ (lg - 1)) := by
        gcongr
    _ ≤ (6144 * (H : ℝ) ^ 3 / 2 ^ n) * (183 * (5 * h + 7) * ((J : ℝ) + 1) ^ (lg - 1)) := by
        gcongr
    _ ≤ 2 ^ 21 * (5 * h + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) := by
        have : 0 ≤ (5 * (h : ℝ) + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) := by
          positivity
        have e1 : (6144 * (H : ℝ) ^ 3 / 2 ^ n) * (183 * (5 * h + 7) * ((J : ℝ) + 1) ^ (lg - 1)) =
            1124352 * ((5 * (h : ℝ) + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1)) := by
          ring
        have e2 : 2 ^ 21 * (5 * h + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) =
            2097152 * ((5 * (h : ℝ) + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1)) := by
          ring
        rw [e1, e2]; nlinarith

/-! ## The layer cake with a rank-three bound `R₃` -/

/-- The cell trichotomy for exceptions, with rank-three bound `R₃`. -/
def ExcTri (H n : ℕ) (R₃ : ℝ) : Prop :=
  ∀ k : ℕ, (cellPolys H n k).card ≤ 1 ∨ ((excPolys H n k).card : ℝ) ≤ R₃ ∨
    ∃ (p₁ p₂ : ℤ) (q : ℕ), PlaneCell H n k p₁ p₂ q

/-- `rank3_exc_le` gives the trichotomy. -/
theorem excTri_line {H n h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    {A J : ℕ} (hA : 1 ≤ A) (hJ : 1 ≤ J) (hJA : J * (2 * A + 1) ≤ H)
    (hJη : 2 * (2 : ℝ) ^ n * J ≤ 3 * H * (A * (A + 2))) :
    ExcTri H n (2 ^ 21 * (5 * h + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1)) := by
  intro k
  rcases cell_trichotomy' (k := k) hn with h1 | h3 | hP
  · exact Or.inl h1
  · exact Or.inr (Or.inl (rank3_exc_le hn hH h3 hA hJ hJA hJη))
  · exact Or.inr (Or.inr hP)

/-- `big_exc_normal` with the rank-three bound `R₃`. -/
theorem big_exc_normal_R {H n k h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hk : k < 2 ^ n)
    (hH : H ≤ 2 ^ h) {R₃ : ℝ} (hR : ExcTri H n R₃) {E : ℝ} (hE : 64 ≤ E)
    (h3 : R₃ < Vexc h E) (hs : Vexc h E ≤ (excPolys H n k).card) :
    ∃ (q : ℕ) (p₂ D : ℤ), 0 < q ∧ E * q ≤ (H : ℝ) ^ 2 ∧ |p₂| ≤ 2 * (q : ℤ) ∧ D ≠ 0 ∧
      E * |(D : ℝ)| * 2 ^ n ≤ 64 * (H : ℝ) ^ 2 * q ∧ (q : ℤ) ∣ p₂ ^ 2 - D ∧
      |(q : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p₂| ≤ q / 2 + 8 * (H : ℝ) ^ 2 / E := by
  have hE0 : 0 < E := by linarith
  have hEl : 0 ≤ E ^ lg := by positivity
  have hV : Vexc h E = 14 * h + 81 + 1600 * E ^ lg := rfl
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hsC : ((excPolys H n k).card : ℝ) ≤ (cellPolys H n k).card := by
    exact_mod_cast Finset.card_le_card (excPolys_subset H n k)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  rcases hR k with h1 | h3' | ⟨p₁, p₂, q, hP⟩
  · have : ((cellPolys H n k).card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · linarith
  have hPc := hP
  obtain ⟨hq, hprim, hD, hperp⟩ := hPc
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- (P1)
  have hP1 := plane_exc_q hn hH hP
  have hq1 : E * q ≤ (H : ℝ) ^ 2 := by
    have hlt : E ^ lg < ((H : ℝ) ^ 2 / q) ^ lg := by linarith
    have := (Real.rpow_lt_rpow_iff hE0.le (by positivity) lg_pos).mp hlt
    rw [lt_div_iff₀ hqR] at this; linarith
  -- (P2)
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD0 : 0 < AD := by
    rw [hAD]; apply abs_pos.mpr
    have : ((p₂ ^ 2 - p₁ * q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast at this; exact this
  have hP2 := plane_exc_B hn hP
  rw [← hAD] at hP2
  have hDE : E * AD * 2 ^ n ≤ 64 * (H : ℝ) ^ 2 * q := by
    have hB0 : 0 ≤ 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by positivity
    have hr := one_add_rpow_lg_le hB0
    have hlt : E ^ lg < (64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD)) ^ lg := by
      by_contra hc; push Not at hc; linarith
    have := (Real.rpow_lt_rpow_iff hE0.le hB0 lg_pos).mp hlt
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  -- (P3): the distance to the cell
  have hfar_bound : ∀ v : ℝ, 0 < v → (∀ x : ℝ, 0 < x → ⌊(2 : ℝ) ^ n * x⌋₊ = k →
      v ≤ |(q : ℝ) * (2 ^ n * x) - 2 ^ n * p₂|) → v ≤ 8 * (H : ℝ) ^ 2 / E := by
    intro v hv hfar
    have hf := plane_exc_far hn hP hv hfar
    rw [← hAD] at hf
    have hY0 : 0 ≤ (H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2) := by positivity
    have hr := one_add_rpow_lg_le hY0
    have hlt : E ^ lg < ((H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2)) ^ lg := by
      by_contra hc; push Not at hc; linarith
    have hEY := (Real.rpow_lt_rpow_iff hE0.le hY0 lg_pos).mp hlt
    rw [lt_div_iff₀ (by positivity)] at hEY
    have k2 : E ^ 2 * q * v ^ 2 ≤ 64 * (H : ℝ) ^ 4 * q := by
      have h2 := mul_le_mul_of_nonneg_left hEY.le hE0.le
      have h3 := mul_le_mul_of_nonneg_left hDE (sq_nonneg (H : ℝ))
      nlinarith
    have k3 : (E * v) ^ 2 ≤ (8 * (H : ℝ) ^ 2) ^ 2 := by
      have : (E * v) ^ 2 * q ≤ (8 * (H : ℝ) ^ 2) ^ 2 * q := by nlinarith
      exact le_of_mul_le_mul_right this hqR
    have k4 : E * v ≤ 8 * (H : ℝ) ^ 2 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp k3
    rw [le_div_iff₀ hE0]; linarith
  have hR0 : 0 ≤ 8 * (H : ℝ) ^ 2 / E := by positivity
  have hpos : |(q : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p₂| ≤ q / 2 + 8 * (H : ℝ) ^ 2 / E := by
    rcases lt_or_ge ((2 : ℝ) ^ n * p₂) ((q : ℝ) * k) with hlt | hge
    · have hv := hfar_bound ((q : ℝ) * k - 2 ^ n * p₂) (by linarith) (fun x hx0 hxk => by
        have hb := (cell_bounds hx0 hxk).1
        have h1 : (k : ℝ) ≤ 2 ^ n * x := by rw [div_le_iff₀ hp] at hb; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hqR.le
        rw [abs_of_nonneg (by linarith)]
        linarith)
      rw [abs_le]; constructor <;> linarith
    · rcases le_or_gt ((2 : ℝ) ^ n * p₂) ((q : ℝ) * (k + 1)) with hle | hgt
      · rw [abs_le]; constructor <;> linarith
      · have hv := hfar_bound (2 ^ n * p₂ - (q : ℝ) * (k + 1)) (by linarith) (fun x hx0 hxk => by
          have hb := (cell_bounds hx0 hxk).2
          have h1 : 2 ^ n * x ≤ (k : ℝ) + 1 := by rw [lt_div_iff₀ hp] at hb; linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hqR.le
          rw [abs_of_nonpos (by linarith)]
          linarith)
        rw [abs_le]; constructor <;> linarith
  -- `|p₂| ≤ 2 q`
  have hR : 8 * (H : ℝ) ^ 2 / E ≤ 9 / 64 * 2 ^ n := by
    rw [div_le_iff₀ hE0]; nlinarith
  have hk1 : (k : ℝ) + 1 ≤ 2 ^ n := by
    have : k + 1 ≤ 2 ^ n := hk
    exact_mod_cast this
  have hpos' := abs_le.mp hpos
  have hp2lo : (-1 : ℝ) < p₂ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hqR.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      mul_le_mul_of_nonneg_left hc hp.le]
  have hp2hi : (p₂ : ℝ) < q + 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_left hk1 hqR.le]
  have hp2lo' : -1 < p₂ := by exact_mod_cast hp2lo
  have hp2hi' : p₂ < (q : ℤ) + 1 := by exact_mod_cast hp2hi
  refine ⟨q, p₂, p₂ ^ 2 - p₁ * q, hq, hq1, ?_, hD, ?_, ⟨p₁, by ring⟩, hpos⟩
  · rw [abs_le]; constructor <;> omega
  · push_cast; rw [← hAD]; exact hDE

/-- `excCells_card_le` with the rank-three bound `R₃`. -/
theorem excCells_card_le_R {H n h T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    {R₃ : ℝ} (hR : ExcTri H n R₃) {E : ℝ} (hE : 64 ≤ E) (h3 : R₃ < Vexc h E)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) :
    ((excCells H n h E).card : ℝ) ≤ 2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * E ^ 3) := by
  classical
  have hE0 : 0 < E := by linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have hnorm : ∀ k ∈ excCells H n h E, ∃ ν : ℕ × ℤ × ℤ, 0 < ν.1 ∧
      E * ν.1 ≤ (H : ℝ) ^ 2 ∧ |ν.2.1| ≤ 2 * (ν.1 : ℤ) ∧ ν.2.2 ≠ 0 ∧
      E * |(ν.2.2 : ℝ)| * 2 ^ n ≤ 64 * (H : ℝ) ^ 2 * ν.1 ∧
      (ν.1 : ℤ) ∣ ν.2.1 ^ 2 - ν.2.2 ∧
      |(ν.1 : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * ν.2.1| ≤ ν.1 / 2 + 8 * (H : ℝ) ^ 2 / E := by
    intro k hk
    unfold excCells at hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨q, p₂, D, h1, h2, h3, h4, h5, h6, h7⟩ := big_exc_normal_R hn hk.1 hH hR hE h3 hk.2
    exact ⟨(q, p₂, D), h1, h2, h3, h4, h5, h6, h7⟩
  choose! ν hν using hnorm
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊(H : ℝ) ^ 2 / E⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 64 * (H : ℝ) ^ 2 / (2 ^ n * E) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hQR : (Q : ℝ) ≤ (H : ℝ) ^ 2 / E := by
    rw [hQ]; exact Nat.floor_le (by positivity)
  have hmaps : ∀ k ∈ excCells H n h E, ν k ∈ normalSet Q c := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hν k hk
    have hqR : (0 : ℝ) < (ν k).1 := by exact_mod_cast h1
    have hqQ : (ν k).1 ≤ Q := by
      rw [hQ]; apply Nat.le_floor
      rw [le_div_iff₀ hE0]; linarith
    have hqQR : ((ν k).1 : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hDc : |((ν k).2.2 : ℝ)| ≤ c * (ν k).1 := by
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hDQ : |(ν k).2.2| ≤ ⌊c * Q⌋ := by
      apply Int.le_floor.mpr
      rw [Int.cast_abs]
      exact hDc.trans (mul_le_mul_of_nonneg_left hqQR hc0)
    have hpQ : |(ν k).2.1| ≤ 2 * (Q : ℤ) := by
      have : ((ν k).1 : ℤ) ≤ Q := by exact_mod_cast hqQ
      linarith
    unfold normalSet
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨h1, hqQ⟩, abs_le.mp hpQ, abs_le.mp hDQ⟩, h3, Int.one_le_abs h4, hDc, h6⟩
  -- the fibres
  have hfib : ∀ μ ∈ normalSet Q c, (((excCells H n h E).filter fun k => ν k = μ).card : ℝ) ≤
      18 * (H : ℝ) ^ 2 / E * (1 / μ.1) := by
    intro μ _
    rcases ((excCells H n h E).filter fun k => ν k = μ).eq_empty_or_nonempty with he | ⟨k₀, hk₀⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hk₀B, hk₀μ⟩ := Finset.mem_filter.mp hk₀
    obtain ⟨h1, h2, -⟩ := hν k₀ hk₀B
    rw [hk₀μ] at h1 h2
    have hqR : (0 : ℝ) < μ.1 := by exact_mod_cast h1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 8 * (H : ℝ) ^ 2 / E := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    have hmem : ∀ k ∈ (excCells H n h E).filter (fun k => ν k = μ),
        (2 ^ n * μ.2.1 - μ.1 - R) / μ.1 ≤ (k : ℝ) ∧
          (k : ℝ) ≤ (2 ^ n * μ.2.1 - μ.1 - R) / μ.1 + (μ.1 + 2 * R) / μ.1 := by
      intro k hk
      obtain ⟨hkB, hkμ⟩ := Finset.mem_filter.mp hk
      obtain ⟨-, -, -, -, -, -, h7⟩ := hν k hkB
      rw [hkμ, ← hR, abs_le] at h7
      constructor
      · rw [div_le_iff₀ hqR]; linarith
      · rw [← add_div, le_div_iff₀ hqR]; linarith
    have hsep : ∀ i ∈ (excCells H n h E).filter (fun k => ν k = μ),
        ∀ j ∈ (excCells H n h E).filter (fun k => ν k = μ), i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := by
      intro i _ j _ hij
      have h0 : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs h0
      have h2 : (1 : ℝ) ≤ ((|(i : ℤ) - j| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h2
      exact h2
    have hcard := card_le_of_gap ((excCells H n h E).filter fun k => ν k = μ) (fun k => (k : ℝ))
      one_pos (by positivity) hmem hsep
    have e : ((μ.1 : ℝ) + 2 * R) / μ.1 / 1 + 1 = 2 + 2 * R / μ.1 := by
      field_simp; ring
    rw [e] at hcard
    have h2' : 2 ≤ 2 * (H : ℝ) ^ 2 / E * (1 / μ.1) := by
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      nlinarith
    have h3' : 2 * R / μ.1 = 16 * (H : ℝ) ^ 2 / E * (1 / μ.1) := by
      rw [hR]; field_simp; ring
    calc _ ≤ 2 + 2 * R / μ.1 := hcard
      _ ≤ 2 * (H : ℝ) ^ 2 / E * (1 / μ.1) + 16 * (H : ℝ) ^ 2 / E * (1 / μ.1) := by
          rw [h3']; linarith
      _ = 18 * (H : ℝ) ^ 2 / E * (1 / μ.1) := by ring
  -- the sum over normals
  have hcardsum : ((excCells H n h E).card : ℝ) =
      ∑ μ ∈ normalSet Q c, (((excCells H n h E).filter fun k => ν k = μ).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ν) (t := normalSet Q c)
      (fun k hk => Finset.mem_coe.mpr (hmaps k (Finset.mem_coe.mp hk)))]
    push_cast
    rfl
  have hsum1 := Finset.sum_le_sum hfib
  rw [← Finset.mul_sum] at hsum1
  have hQ64 : (Q : ℝ) ≤ (H : ℝ) ^ 2 / 64 :=
    hQR.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hE)
  have hc' : c ≤ 1 / 16 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hH24 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 4 := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ H := by exact_mod_cast h0
      have h1 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ this
      calc (H : ℝ) ^ 2 = (H : ℝ) ^ 2 * 1 := by ring
        _ ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 2 := by gcongr
        _ = (H : ℝ) ^ 4 := by ring
  have hM : 4 * (Q : ℝ) ^ 2 + c * Q ≤ ((577 * H ^ 4 : ℕ) : ℝ) := by
    have a1 : (Q : ℝ) ^ 2 ≤ ((H : ℝ) ^ 2 / 64) ^ 2 := pow_le_pow_left₀ hQ0 hQ64 2
    have a2 : c * Q ≤ 1 / 16 * ((H : ℝ) ^ 2 / 64) := mul_le_mul hc' hQ64 hQ0 (by norm_num)
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H) 4]
  have hns := normal_sum_le Q T (577 * H ^ 4) hc0 hM hT
  have hcQ : c * Q ≤ 64 * (H : ℝ) ^ 2 / (2 ^ n * E) * ((H : ℝ) ^ 2 / E) := by
    rw [hc]; exact mul_le_mul_of_nonneg_left hQR (by positivity)
  have step1 : ((excCells H n h E).card : ℝ) ≤
      18 * (H : ℝ) ^ 2 / E * (8 * (9 * T + 1) * (64 * (H : ℝ) ^ 2 / (2 ^ n * E) *
        ((H : ℝ) ^ 2 / E))) := by
    rw [hcardsum]
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc _ ≤ 8 * (9 * T + 1) * c * Q := hns
      _ = 8 * (9 * T + 1) * (c * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcQ (by positivity)
  have eL : 18 * (H : ℝ) ^ 2 / E * (8 * (9 * T + 1) * (64 * (H : ℝ) ^ 2 / (2 ^ n * E) *
        ((H : ℝ) ^ 2 / E))) = 9216 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * E ^ 3) := by
    field_simp; ring
  rw [eL] at step1
  refine step1.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (0 : ℝ) ≤ (9 * T + 1) * (H : ℝ) ^ 6 := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `exceptions_le_K` with the rank-three bound `R₃`. -/
theorem exceptions_le_R {H n h T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) {R₃ : ℝ}
    (hR : ExcTri H n R₃) {E₀ : ℝ} (hE₀ : 64 ≤ E₀) (h3 : R₃ < Vexc h E₀) :
    ((exceptions H).ncard : ℝ) ≤
      2 * (Vexc h E₀ * Nat.fib (n + 2) +
        2 ^ 26 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3)) := by
  classical
  have hE0 : 0 < E₀ := by linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → ℝ, V = fun j => Vexc h (E₀ * 2 ^ j) := ⟨_, rfl⟩
  have hEj : ∀ j : ℕ, E₀ ≤ E₀ * 2 ^ j := fun j =>
    le_mul_of_one_le_right hE0.le (one_le_pow₀ (by norm_num))
  have hVmono : Monotone V := by
    intro i j hij
    rw [hVdef]; simp only [Vexc]
    have : (E₀ * 2 ^ i) ^ lg ≤ (E₀ * 2 ^ j) ^ lg :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hE0.le) lg_nonneg
    linarith
  have hV0 : V 0 = Vexc h E₀ := by rw [hVdef]; simp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * H + 1) ^ 3 := ⟨_, rfl⟩
  -- `V N > N`
  have hVN : (N : ℝ) < V N := by
    have hφ1 : (1 / 2 : ℝ) ≤ goldenRatio - 1 := by
      nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two, Real.one_lt_goldenRatio]
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ goldenRatio - 1 by linarith) N
    rw [add_sub_cancel] at hb
    have h1 : goldenRatio ^ N ≤ (E₀ * 2 ^ N) ^ lg := by
      rw [golden_pow_eq N]
      exact Real.rpow_le_rpow (by positivity)
        (le_mul_of_one_le_left (by positivity) (by linarith)) lg_nonneg
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hVdef]; simp only [Vexc]
    nlinarith
  -- each free cell
  have hcell : ∀ k ∈ F n, ((excPolys H n k).card : ℝ) ≤ V 0 + ∑ j ∈ Finset.range N,
      (V (j + 1) - V j) * (if V j ≤ ((excPolys H n k).card : ℝ) then 1 else 0) := by
    intro k _
    have hsN : ((excPolys H n k).card : ℝ) ≤ N := by
      have := (Finset.card_le_card (excPolys_subset H n k)).trans (cellPolys_card_le H n k)
      rw [hN]; exact_mod_cast this
    have := telescope_le V hVmono ((excPolys H n k).card : ℝ) N
    rwa [min_eq_left (hsN.trans hVN.le)] at this
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- each level
  have hlevel : ∀ j ∈ Finset.range N, ∑ k ∈ F n,
      (V (j + 1) - V j) * (if V j ≤ ((excPolys H n k).card : ℝ) then 1 else 0) ≤
      1600 * K * (1 / 2) ^ j := by
    intro j _
    have hd0 : 0 ≤ V (j + 1) - V j := sub_nonneg.mpr (hVmono (Nat.le_succ j))
    rw [← Finset.mul_sum, Finset.sum_boole]
    have hsub : ((F n).filter fun k => V j ≤ ((excPolys H n k).card : ℝ)) ⊆
        excCells H n h (E₀ * 2 ^ j) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      unfold excCells
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨(mem_F.mp hk.1).1, ?_⟩
      have := hk.2; rw [hVdef] at this; exact this
    have hc1 : ((((F n).filter fun k => V j ≤ ((excPolys H n k).card : ℝ)).card : ℕ) : ℝ) ≤
        (excCells H n h (E₀ * 2 ^ j)).card := by exact_mod_cast Finset.card_le_card hsub
    have h3j : R₃ < Vexc h (E₀ * 2 ^ j) := by
      have := hVmono (Nat.zero_le j); rw [hV0] at this; rw [hVdef] at this; linarith
    have hc2 := excCells_card_le_R hn hH hR (le_trans hE₀ (hEj j)) h3j hT
    -- the increment
    have hd : V (j + 1) - V j ≤ 1600 * (E₀ ^ lg * 2 ^ j) := by
      rw [hVdef]; simp only [Vexc]
      have e : E₀ * 2 ^ (j + 1) = 2 * (E₀ * 2 ^ j) := by ring
      rw [e]
      have h1 := mul_rpow_lg_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show 0 ≤ E₀ * 2 ^ j by positivity)
      have h2 : (E₀ * 2 ^ j) ^ lg ≤ E₀ ^ lg * 2 ^ j := by
        rw [Real.mul_rpow hE0.le (by positivity)]
        exact mul_le_mul_of_nonneg_left (rpow_lg_le_self (one_le_pow₀ (by norm_num)))
          (by positivity)
      have h0 : 0 ≤ (E₀ * 2 ^ j) ^ lg := by positivity
      linarith
    have hcube : (E₀ * 2 ^ j) ^ 3 = E₀ ^ 3 * (2 ^ j) ^ 3 := by ring
    rw [hcube] at hc2
    have hfin : 1600 * (E₀ ^ lg * 2 ^ j) *
        (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ ^ 3 * (2 ^ j) ^ 3))) ≤
        1600 * K * (1 / 2) ^ j := by
      rw [hK]
      have e : 1600 * (E₀ ^ lg * 2 ^ j) *
          (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ ^ 3 * (2 ^ j) ^ 3))) =
          1600 * (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3)) *
            (1 / (2 : ℝ) ^ j * (1 / 2 ^ j)) := by
        field_simp
      rw [e]
      have : (1 : ℝ) / 2 ^ j * (1 / 2 ^ j) ≤ (1 / 2) ^ j := by
        rw [one_div_pow]
        exact mul_le_of_le_one_left (by positivity)
          (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      have hK' : 0 ≤ 1600 * (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3)) := by
        positivity
      exact mul_le_mul_of_nonneg_left this hK'
    calc (V (j + 1) - V j) * (((F n).filter fun k => V j ≤ ((excPolys H n k).card : ℝ)).card : ℝ)
        ≤ (V (j + 1) - V j) * (excCells H n h (E₀ * 2 ^ j)).card :=
          mul_le_mul_of_nonneg_left hc1 hd0
      _ ≤ (V (j + 1) - V j) *
          (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ ^ 3 * (2 ^ j) ^ 3))) :=
          mul_le_mul_of_nonneg_left hc2 hd0
      _ ≤ 1600 * (E₀ ^ lg * 2 ^ j) *
          (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ ^ 3 * (2 ^ j) ^ 3))) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ 1600 * K * (1 / 2) ^ j := hfin
  -- assembly
  have hsum : (∑ k ∈ F n, ((excPolys H n k).card : ℝ)) ≤
      V 0 * Nat.fib (n + 2) + 3200 * K := by
    calc (∑ k ∈ F n, ((excPolys H n k).card : ℝ)) ≤ ∑ k ∈ F n, (V 0 + ∑ j ∈ Finset.range N,
          (V (j + 1) - V j) * (if V j ≤ ((excPolys H n k).card : ℝ) then 1 else 0)) :=
          Finset.sum_le_sum hcell
      _ = V 0 * (F n).card + ∑ j ∈ Finset.range N, ∑ k ∈ F n,
          (V (j + 1) - V j) * (if V j ≤ ((excPolys H n k).card : ℝ) then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm, nsmul_eq_mul, mul_comm]
      _ ≤ V 0 * (F n).card + ∑ j ∈ Finset.range N, 1600 * K * (1 / 2 : ℝ) ^ j := by
          gcongr with j hj; exact hlevel j hj
      _ ≤ V 0 * (F n).card + 1600 * K * 2 := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_geometric_two_le _
      _ = V 0 * Nat.fib (n + 2) + 3200 * K := by
          rw [TopFloor.card_F_eq]; ring
  have hA := exceptions_ncard_le_exc H n
  have hAR : ((exceptions H).ncard : ℝ) ≤ 2 * ∑ k ∈ F n, ((excPolys H n k).card : ℝ) := by
    exact_mod_cast hA
  have hK2 : 3200 * K ≤ 2 ^ 26 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3) := by
    rw [hK]
    have e : 3200 * (2 ^ 14 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3)) =
        3200 / 4096 * (2 ^ 26 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3)) := by
      ring
    rw [e]
    have : 0 ≤ 2 ^ 26 * (9 * T + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (2 ^ n * E₀ ^ 3) := by positivity
    nlinarith
  rw [hV0] at hsum
  linarith

/-! ## The new cap -/

/-- The line parameters: `A = ⌈x^(1/3)⌉`, `J = ⌊H/(3A)⌋` satisfy the hypotheses of
`rank3_exc_le` once `216 x ≤ H³`, and `(J + 1)^(λ−1) ≤ H^(λ−1) (6 x^(1/3))^(1−λ)`. -/
theorem aj_choice {x : ℝ} (hx : 1 ≤ x) {H : ℕ} (hHx : 216 * x ≤ (H : ℝ) ^ 3) :
    ∃ A J : ℕ, 1 ≤ A ∧ 1 ≤ J ∧ J * (2 * A + 1) ≤ H ∧
      2 * x * J ≤ 3 * H * (A * (A + 2)) ∧
      ((J : ℝ) + 1) ^ (lg - 1) ≤ (H : ℝ) ^ (lg - 1) * (6 * x ^ ((1 : ℝ) / 3)) ^ (1 - lg) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hy3 : y ^ 3 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_rpow hx (by norm_num)
  have hy0 : 0 < y := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈y⌉₊ := ⟨_, rfl⟩
  have hyA : y ≤ A := by rw [hA]; exact Nat.le_ceil y
  have hAy : (A : ℝ) < y + 1 := by rw [hA]; exact Nat.ceil_lt_add_one hy0.le
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ A := hy1.trans hyA
    exact_mod_cast this
  have hA1R : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h6y : 6 * y ≤ H := by
    have h : (6 * y) ^ 3 ≤ (H : ℝ) ^ 3 := by rw [mul_pow, hy3]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hH0 (by norm_num)).mp h
  have h3A : 3 * (A : ℝ) ≤ H := by linarith
  have h3A0 : (0 : ℝ) < 3 * A := by positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊(H : ℝ) / (3 * A)⌋₊ := ⟨_, rfl⟩
  have hJle : (J : ℝ) ≤ H / (3 * A) := by rw [hJ]; exact Nat.floor_le (by positivity)
  have hJ3 : (J : ℝ) * (3 * A) ≤ H := by rwa [le_div_iff₀ h3A0] at hJle
  have hJ1 : 1 ≤ J := by
    rw [hJ]; apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ h3A0]; linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨A, J, hA1, hJ1, ?_, ?_, ?_⟩
  · have : (J : ℝ) * (2 * A + 1) ≤ H := by nlinarith
    exact_mod_cast this
  · have hxA : x ≤ (A : ℝ) ^ 3 := by rw [← hy3]; exact pow_le_pow_left₀ hy0.le hyA 3
    have h1 : 2 * x * J ≤ 2 * (A : ℝ) ^ 3 * J := by nlinarith
    have h2 : 2 * (A : ℝ) ^ 3 * J = 2 / 3 * (A : ℝ) ^ 2 * (J * (3 * A)) := by ring
    have h3 : 2 / 3 * (A : ℝ) ^ 2 * (J * (3 * A)) ≤ 2 / 3 * (A : ℝ) ^ 2 * H :=
      mul_le_mul_of_nonneg_left hJ3 (by positivity)
    nlinarith
  · have hJH : (H : ℝ) / (3 * A) ≤ J + 1 := by rw [hJ]; exact (Nat.lt_floor_add_one _).le
    have hHA0 : 0 < (H : ℝ) / (3 * A) := by
      apply div_pos _ h3A0; linarith
    have hl1 : lg - 1 ≤ 0 := by linarith [lg_le_one]
    have s1 := Real.rpow_le_rpow_of_nonpos hHA0 hJH hl1
    rw [Real.div_rpow hH0 h3A0.le] at s1
    have s2 : (6 * y) ^ (lg - 1) ≤ (3 * (A : ℝ)) ^ (lg - 1) :=
      Real.rpow_le_rpow_of_nonpos h3A0 (by linarith) hl1
    have e1 : (6 * y) ^ (lg - 1) = ((6 * y) ^ (1 - lg))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    have hp6 : 0 < (6 * y) ^ (1 - lg) := by positivity
    calc ((J : ℝ) + 1) ^ (lg - 1) ≤ (H : ℝ) ^ (lg - 1) / (3 * (A : ℝ)) ^ (lg - 1) := s1
      _ ≤ (H : ℝ) ^ (lg - 1) / (6 * y) ^ (lg - 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) s2
      _ = (H : ℝ) ^ (lg - 1) * (6 * y) ^ (1 - lg) := by rw [e1, div_inv_eq_mul]
      _ = _ := by rw [hy]

/-- The exponent arithmetic of `lineCapMark`: with `μ (2 − λ²) = 6 − 3λ` the plane term at
level `E₀ ≈ H^a`, `a λ = σ + s`, has exponent at most `e`. -/
theorem line_exponent {l e μ σ s a k : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hk0 : 0 < k)
    (hμ : μ * (2 - l ^ 2) = 6 - 3 * l) (hσ : σ = (2 + l) * (3 - μ) / 3)
    (hs : s = e - (2 + l - 2 / 3 * μ * (1 - l))) (hs0 : 0 ≤ s) (ha : a * l = σ + s)
    (hk : 1 / k ≤ s / 2) :
    6 + 4 / k + a * (l - 3) - μ ≤ e := by
  have key : (6 - μ) * l + σ * (l - 3) = l * (2 + l - 2 / 3 * μ * (1 - l)) := by
    rw [hσ]; linear_combination hμ
  have h4 : 4 / k ≤ 2 * s := by
    have : 4 / k = 4 * (1 / k) := by ring
    linarith
  have e1 : (6 + 4 / k + a * (l - 3) - μ) * l = l * e - 3 * s + 4 / k * l := by
    have : a * (l - 3) * l = (σ + s) * (l - 3) := by rw [← ha]; ring
    linear_combination this + key + l * hs
  have h5 : 4 / k * l ≤ 4 / k := by
    have : 0 ≤ 4 / k := by positivity
    nlinarith
  have : (6 + 4 / k + a * (l - 3) - μ) * l ≤ e * l := by rw [e1]; nlinarith
  exact le_of_mul_le_mul_right this hl0

/-- The rank-three bound in powers of `H`: at depth `2^n ∈ [16 H^μ, 32 H^μ]`, with the `J` of
`aj_choice`, `R₃ ≤ K₁ H^(2 + λ − μ(2+λ)/3 + μδ)` (the depth `n` through `log x ≤ x^δ/δ`). -/
theorem r3_le {H n J : ℕ} {μ δ : ℝ} (hH1 : (1 : ℝ) ≤ H) (hδ : 0 < δ) (hμ0 : 0 ≤ μ)
    (hx1 : 16 * (H : ℝ) ^ μ ≤ 2 ^ n) (hx2 : (2 : ℝ) ^ n ≤ 32 * (H : ℝ) ^ μ)
    (hJ : ((J : ℝ) + 1) ^ (lg - 1) ≤ (H : ℝ) ^ (lg - 1) * (6 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 3)) ^ (1 - lg)) :
    2 ^ 21 * (5 * n + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) ≤
      72 * 2 ^ 21 * 32 ^ δ / (δ * Real.log 2) *
        (H : ℝ) ^ (2 + lg - μ * (2 + lg) / 3 + μ * δ) := by
  have hl1 : lg ≤ 1 := lg_le_one
  have hl0 : 0 < lg := lg_pos
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2 hJ ⊢
  have hB1 : 1 ≤ (H : ℝ) ^ μ := Real.one_le_rpow hH1 hμ0
  have hx0 : 0 < x := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [hxd, h0, pow_zero] at hx1; linarith
    · exact_mod_cast h0
  -- the depth through the log
  have hlog := Real.log_le_rpow_div hx0.le hδ
  rw [hxd, Real.log_pow, ← hxd] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnb : (n : ℝ) ≤ 32 ^ δ / (δ * Real.log 2) * (H : ℝ) ^ (μ * δ) := by
    have hn1 : (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hδ] at hlog
      linarith
    have hxδ : x ^ δ ≤ 32 ^ δ * (H : ℝ) ^ (μ * δ) := by
      calc x ^ δ ≤ (32 * (H : ℝ) ^ μ) ^ δ := Real.rpow_le_rpow hx0.le hx2 hδ.le
        _ = 32 ^ δ * (H : ℝ) ^ (μ * δ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hH0.le]
    calc (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := hn1
      _ ≤ 32 ^ δ * (H : ℝ) ^ (μ * δ) / (δ * Real.log 2) :=
          div_le_div_of_nonneg_right hxδ (by positivity)
      _ = _ := by ring
  -- the cube-root factor
  have h6 : (6 * x ^ ((1 : ℝ) / 3)) ^ (1 - lg) ≤ 6 * x ^ ((1 - lg) / 3) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
    have : (6 : ℝ) ^ (1 - lg) ≤ 6 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
        (show 1 - lg ≤ 1 by linarith)
    have e : (1 : ℝ) / 3 * (1 - lg) = (1 - lg) / 3 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hxq : x ^ ((1 - lg) / 3) / x ≤ ((H : ℝ) ^ (μ * (2 + lg) / 3))⁻¹ := by
    have e : x ^ ((1 - lg) / 3) / x = (x ^ ((2 + lg) / 3))⁻¹ := by
      rw [← Real.rpow_neg hx0.le]
      have h := (Real.rpow_sub hx0 ((1 - lg) / 3) 1).symm
      rw [Real.rpow_one] at h
      rw [h]; ring_nf
    rw [e]
    apply inv_anti₀ (by positivity)
    calc (H : ℝ) ^ (μ * (2 + lg) / 3) = ((H : ℝ) ^ μ) ^ ((2 + lg) / 3) := by
          rw [← Real.rpow_mul hH0.le]; ring_nf
      _ ≤ x ^ ((2 + lg) / 3) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hH3 : (H : ℝ) ^ 3 * (H : ℝ) ^ (lg - 1) = (H : ℝ) ^ (2 + lg) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hH0]; norm_num; ring_nf
  have hexpo : (H : ℝ) ^ (2 + lg) * ((H : ℝ) ^ (μ * (2 + lg) / 3))⁻¹ * (H : ℝ) ^ (μ * δ) =
      (H : ℝ) ^ (2 + lg - μ * (2 + lg) / 3 + μ * δ) := by
    rw [← Real.rpow_neg hH0.le, ← Real.rpow_add hH0, ← Real.rpow_add hH0]; ring_nf
  have hJ0 : 0 ≤ ((J : ℝ) + 1) ^ (lg - 1) := by positivity
  have h57 : (5 * (n : ℝ) + 7) ≤ 12 * n := by linarith
  calc 2 ^ 21 * (5 * n + 7) * (H : ℝ) ^ 3 / x * ((J : ℝ) + 1) ^ (lg - 1)
      ≤ 2 ^ 21 * (12 * n) * (H : ℝ) ^ 3 / x *
          ((H : ℝ) ^ (lg - 1) * (6 * x ^ ((1 - lg) / 3))) := by
        gcongr
        exact hJ.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    _ = 72 * 2 ^ 21 * n * ((H : ℝ) ^ 3 * (H : ℝ) ^ (lg - 1)) * (x ^ ((1 - lg) / 3) / x) := by ring
    _ ≤ 72 * 2 ^ 21 * (32 ^ δ / (δ * Real.log 2) * (H : ℝ) ^ (μ * δ)) *
          (H : ℝ) ^ (2 + lg) * ((H : ℝ) ^ (μ * (2 + lg) / 3))⁻¹ := by
        rw [hH3]
        have a1 : 72 * 2 ^ 21 * (n : ℝ) ≤ 72 * 2 ^ 21 * (32 ^ δ / (δ * Real.log 2) * (H : ℝ) ^ (μ * δ)) :=
          mul_le_mul_of_nonneg_left hnb (by norm_num)
        have a2 := mul_le_mul_of_nonneg_right a1 (show (0 : ℝ) ≤ (H : ℝ) ^ (2 + lg) by positivity)
        exact mul_le_mul a2 hxq (by positivity) (by positivity)
    _ = _ := by rw [← hexpo]; ring


set_option maxHeartbeats 4000000 in
/-- The count of `lineCapMark` for `H^(3 − μ) ≥ 6912`: depth `2^n ≈ 16 H^μ`, lines from
`aj_choice`, level `E₀ = c₀ H^a` with `E₀^λ` above `R₃` (`r3_le`). -/
theorem line_large {H : ℕ} (hH : 0 < H) {e μ σ s δ a : ℝ} {k Ck : ℕ}
    (hμ2 : 2 ≤ μ) (hσ0 : 0 ≤ σ) (hσdef : σ = (2 + lg) * (3 - μ) / 3)
    (hσc : σ + μ * lg = e - s) (hμδ : μ * δ = s) (hδ0 : 0 < δ) (ha : a * lg = σ + s)
    (ha0 : 0 ≤ a) (hk0 : (0 : ℝ) < k) (hk1 : 1 ≤ k) (hexp : 6 + 4 / k + a * (lg - 3) - μ ≤ e)
    (hCk : ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ k ≤ Ck * m)
    (hsmall : 6912 ≤ (H : ℝ) ^ (3 - μ)) :
    ((exceptions H).ncard : ℝ) ≤
      2 * (28 * ((32 : ℝ) ^ (lg + δ) / (δ * Real.log 2)) + 5184 +
        6553600 * (72 * 2 ^ 21 * 32 ^ δ / (δ * Real.log 2) + 1) +
        2 ^ 26 * (((Ck + 1) * 577 : ℕ) : ℝ)) * (H : ℝ) ^ e := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hl0 : 0 < lg := lg_pos
  have hμ0 : 0 < μ := by linarith
  have hs0 : 0 < s := by rw [← hμδ]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (32 : ℝ) ^ (lg + δ) / (δ * Real.log 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 72 * 2 ^ 21 * 32 ^ δ / (δ * Real.log 2) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 64 * (K₁ + 1) ^ (1 / lg) := ⟨_, rfl⟩
  have hc₀l : c₀ ^ lg = 64 ^ lg * (K₁ + 1) := by
    rw [hc₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hl0.ne', Real.rpow_one]
  have hc₀1 : 64 ≤ c₀ := by
    rw [hc₀]
    have : 1 ≤ (K₁ + 1) ^ (1 / lg) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * C₁ + 5184 + 6553600 * (K₁ + 1) + 2 ^ 26 * D) :=
    ⟨_, rfl⟩
  rw [← hC₁, ← hK₁, ← hD, ← hC₂]
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℝ, Ae = (H : ℝ) ^ e := ⟨_, rfl⟩
  rw [← hAe]
  have hAe0 : 0 ≤ Ae := by rw [hAe]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (H : ℝ) ^ μ := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact Real.one_le_rpow hH1 hμ0.le
  have hB0 : 0 < B := by linarith
  -- the depth
  have hexn : ∃ n : ℕ, 16 * B ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * B) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.find hexn := ⟨_, rfl⟩
  have hx1 : 16 * B ≤ (2 : ℝ) ^ n := by rw [hn]; exact Nat.find_spec hexn
  have hx2 : (2 : ℝ) ^ n ≤ 32 * B := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · have hmin := Nat.find_min hexn (show n - 1 < Nat.find hexn by omega)
      have hlt : (2 : ℝ) ^ (n - 1) < 16 * B := not_le.mp hmin
      have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  have hH2B : (H : ℝ) ^ 2 ≤ B := by
    rw [hB, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by push_cast; linarith)
  have hnH : 16 * H ^ 2 ≤ 2 ^ n := by
    have : (16 : ℝ) * (H : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by linarith
    exact_mod_cast this
  have hHn : H ≤ 2 ^ n := by
    have := Nat.le_self_pow (two_ne_zero) H
    omega
  obtain ⟨T, hT1, hTb, hTk⟩ := divisor_T (H := H) hH hCk
  -- the line parameters
  have hHx : 216 * (2 : ℝ) ^ n ≤ (H : ℝ) ^ 3 := by
    have e : (H : ℝ) ^ 3 = (H : ℝ) ^ (3 - μ) * B := by
      rw [hB, ← Real.rpow_add hH0, sub_add_cancel]; norm_cast
    rw [e]
    calc 216 * (2 : ℝ) ^ n ≤ 6912 * B := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hB0.le
  obtain ⟨A, J, hA, hJ, hJA, hJη, hJl⟩ := aj_choice (one_le_pow₀ (by norm_num)) hHx
  have hR := excTri_line hnH hHn hA hJ hJA hJη
  have hR3 := r3_le (J := J) hH1 hδ0 hμ0.le (by rw [← hB]; exact hx1) (by rw [← hB]; exact hx2) hJl
  have eσ : 2 + lg - μ * (2 + lg) / 3 + μ * δ = σ + s := by rw [hσdef, ← hμδ]; ring
  rw [eσ, ← hK₁] at hR3
  -- the level
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = c₀ * (H : ℝ) ^ a := ⟨_, rfl⟩
  have hHa : 1 ≤ (H : ℝ) ^ a := Real.one_le_rpow hH1 ha0
  have hE₀64 : 64 ≤ E₀ := by rw [hE₀]; exact hc₀1.trans (le_mul_of_one_le_right (by linarith) hHa)
  have hE₀0 : 0 < E₀ := by linarith
  have h64l1 : (1 : ℝ) ≤ 64 ^ lg := Real.one_le_rpow (by norm_num) hl0.le
  have h64l : (64 : ℝ) ^ lg ≤ 64 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hl1
  have hE₀l : E₀ ^ lg = 64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (σ + s) := by
    rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le, ha, hc₀l]
  have hHσ0 : 0 ≤ (H : ℝ) ^ (σ + s) := by positivity
  have hV : Vexc n E₀ = 14 * n + 81 + 1600 * E₀ ^ lg := rfl
  have h3 : 2 ^ 21 * (5 * n + 7) * (H : ℝ) ^ 3 / 2 ^ n * ((J : ℝ) + 1) ^ (lg - 1) <
      Vexc n E₀ := by
    rw [hV, hE₀l]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : K₁ * (H : ℝ) ^ (σ + s) ≤ 1600 * (64 ^ lg * (K₁ + 1) * (H : ℝ) ^ (σ + s)) := by
      have h2 : K₁ + 1 ≤ 64 ^ lg * (K₁ + 1) := le_mul_of_one_le_left (by linarith) h64l1
      have : K₁ ≤ 1600 * (64 ^ lg * (K₁ + 1)) := by linarith
      exact (mul_le_mul_of_nonneg_right this hHσ0).trans_eq (by ring)
    linarith
  have hcount := exceptions_le_R hnH hHn hTb hR hE₀64 h3
  rw [hV] at hcount
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2 hcount
  have hx0 : 0 < x := by linarith
  -- the Fibonacci count
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF] at hcount
  have hFR : (F : ℝ) ≤ 2 * x ^ lg := by
    rw [hF, hxd, ← golden_pow_eq n]; exact fib_le_two_golden n
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hxl : x ^ lg ≤ 32 * (H : ℝ) ^ (μ * lg) := by
    calc x ^ lg ≤ (32 * B) ^ lg := Real.rpow_le_rpow hx0.le hx2 hl0.le
      _ = (32 : ℝ) ^ lg * B ^ lg := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 32 * (H : ℝ) ^ (μ * lg) := by
        rw [hB, ← Real.rpow_mul hH0.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hl1
  have hμlA : (H : ℝ) ^ (μ * lg) ≤ Ae := by
    rw [hAe]; exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hP3 : (H : ℝ) ^ (σ + s) * (H : ℝ) ^ (μ * lg) = Ae := by
    rw [← Real.rpow_add hH0, hAe]; congr 1; linarith
  have hxl0 : 0 ≤ x ^ lg := by positivity
  -- the depth term `n x^λ`
  have hnx : (n : ℝ) * x ^ lg ≤ C₁ * Ae := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    rw [hxd, Real.log_pow, ← hxd] at hlog
    have hn1 : (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hδ0] at hlog
      linarith
    have hxlδ : x ^ δ * x ^ lg = x ^ (lg + δ) := by rw [← Real.rpow_add hx0]; ring_nf
    have hxB : x ^ (lg + δ) ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
      calc x ^ (lg + δ) ≤ (32 * B) ^ (lg + δ) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
        _ = (32 : ℝ) ^ (lg + δ) * B ^ (lg + δ) := Real.mul_rpow (by norm_num) hB0.le
        _ ≤ (32 : ℝ) ^ (lg + δ) * Ae := by
          rw [hB, ← Real.rpow_mul hH0.le, hAe]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hH1 (by rw [mul_add]; linarith)
    calc (n : ℝ) * x ^ lg ≤ x ^ δ / (δ * Real.log 2) * x ^ lg :=
          mul_le_mul_of_nonneg_right hn1 hxl0
      _ = x ^ (lg + δ) / (δ * Real.log 2) := by rw [← hxlδ]; ring
      _ ≤ (32 : ℝ) ^ (lg + δ) * Ae / (δ * Real.log 2) :=
          div_le_div_of_nonneg_right hxB (by positivity)
      _ = C₁ * Ae := by rw [hC₁]; ring
  -- the free-cell term
  have term1 : (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
      (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by
    have hE : E₀ ^ lg ≤ 64 * (K₁ + 1) * (H : ℝ) ^ (σ + s) := by
      rw [hE₀l]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64l (by linarith)) hHσ0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (14 * n + 81 + 1600 * E₀ ^ lg) * F ≤
          (14 * n + 81 + 1600 * (64 * (K₁ + 1) * (H : ℝ) ^ (σ + s))) * (2 * x ^ lg) := by
          apply mul_le_mul _ hFR hF0 (by positivity)
          linarith
      _ = 28 * ((n : ℝ) * x ^ lg) + 162 * x ^ lg +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (σ + s) * x ^ lg) := by ring
      _ ≤ 28 * (C₁ * Ae) + 162 * (32 * (H : ℝ) ^ (μ * lg)) +
          204800 * (K₁ + 1) * ((H : ℝ) ^ (σ + s) * (32 * (H : ℝ) ^ (μ * lg))) := by gcongr
      _ = 28 * (C₁ * Ae) + 5184 * (H : ℝ) ^ (μ * lg) +
          6553600 * (K₁ + 1) * ((H : ℝ) ^ (σ + s) * (H : ℝ) ^ (μ * lg)) := by ring
      _ ≤ 28 * (C₁ * Ae) + 5184 * Ae + 6553600 * (K₁ + 1) * Ae := by rw [hP3]; gcongr
      _ = (28 * C₁ + 5184 + 6553600 * (K₁ + 1)) * Ae := by ring
  -- the plane term
  have hTR : (T : ℝ) ≤ D * (H : ℝ) ^ ((4 : ℝ) / k) := by
    have hTkR : (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := by
      have : T ^ k ≤ ((Ck + 1) * 577) * H ^ 4 := by rw [mul_assoc]; exact hTk
      rw [hD]; exact_mod_cast this
    have hpow : (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k = D ^ k * (H : ℝ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ ((4 : ℝ) / k)) k, ← Real.rpow_mul hH0.le,
        div_mul_cancel₀ _ hk0.ne']
      norm_num
    have hDk : D ≤ D ^ k := le_self_pow₀ hD1 (by omega)
    have h : (T : ℝ) ^ k ≤ (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k := by
      rw [hpow]
      calc (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := hTkR
        _ ≤ D ^ k * (H : ℝ) ^ 4 := by gcongr
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h
  have hE3 : E₀ ^ lg / (x * E₀ ^ 3) ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) := by
    have e1 : E₀ ^ lg / (x * E₀ ^ 3) = E₀ ^ (lg - 3) / x := by
      rw [Real.rpow_sub hE₀0, show (E₀ ^ (3 : ℝ)) = E₀ ^ 3 by norm_cast]
      field_simp
    have e2 : E₀ ^ (lg - 3) ≤ (H : ℝ) ^ (a * (lg - 3)) := by
      rw [hE₀, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hH0.le]
      have : c₀ ^ (lg - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have h0 : 0 ≤ (H : ℝ) ^ (a * (lg - 3)) := by positivity
      calc c₀ ^ (lg - 3) * (H : ℝ) ^ (a * (lg - 3)) ≤ 1 * (H : ℝ) ^ (a * (lg - 3)) :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := one_mul _
    rw [e1]
    calc E₀ ^ (lg - 3) / x ≤ (H : ℝ) ^ (a * (lg - 3)) / x :=
          div_le_div_of_nonneg_right e2 hx0.le
      _ ≤ (H : ℝ) ^ (a * (lg - 3)) / (16 * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx1
  have hexpH : (H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3)) ≤ Ae * B := by
    rw [hAe, hB, ← Real.rpow_natCast (H : ℝ) 6, ← Real.rpow_add hH0, ← Real.rpow_add hH0,
      ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    push_cast
    linarith
  have term2 : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) ≤
      2 ^ 26 * D * Ae := by
    have hT10 : 9 * (T : ℝ) + 1 ≤ 10 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have e : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ lg / (x * E₀ ^ 3) =
        2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) := by ring
    rw [e]
    have hH6 : 0 ≤ (H : ℝ) ^ 6 := by positivity
    calc 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ lg / (x * E₀ ^ 3)) ≤
          2 ^ 26 * (10 * (D * (H : ℝ) ^ ((4 : ℝ) / k))) * (H : ℝ) ^ 6 *
            ((H : ℝ) ^ (a * (lg - 3)) / (16 * B)) := by
          gcongr
          linarith
      _ = 2 ^ 26 * (10 / 16) * D *
          ((H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (lg - 3))) / B := by
          field_simp
      _ ≤ 2 ^ 26 * (10 / 16) * D * (Ae * B) / B := by gcongr
      _ = 2 ^ 26 * (10 / 16) * D * Ae := by field_simp
      _ ≤ 2 ^ 26 * D * Ae := by
          have : 0 ≤ D * Ae := mul_nonneg (by linarith) hAe0
          linarith
  have hC₂A : ((exceptions H).ncard : ℝ) ≤ C₂ * Ae := by
    rw [hC₂]
    linarith [hcount, term1, term2]
  exact hC₂A


set_option maxHeartbeats 4000000 in
/-- **The ruler with lines.**  Every exponent `p/q` above `λ(8 − 4λ − λ²)/(2 − λ²) ≈ 2.1682`
(`λ = log₂ φ`) is a mark.  Paper proof (lap 36): `exceptions_le_R` with
`R₃ = rank3_exc_le`, `2^n ≈ H^μ`, `A ≈ 2^(n/3)`, `J ≈ H 2^(-n/3)`, `E₀^λ ≈ R₃`. -/
@[blueprint (title := "Every exponent above lam (8 - 4 lam - lam^2)/(2 - lam^2) ~ 2.1682 is a mark")]
theorem lineCapMark {p q : ℕ} (hq : 0 < q)
    (hpq : (q : ℝ) * (lg * (8 - 4 * lg - lg ^ 2)) < p * (2 - lg ^ 2)) :
    ExceptionExponent p q := by
  classical
  have hl1 : lg ≤ 1 := lg_le_one
  have hlh : 1 / 2 ≤ lg := half_le_lg
  have hl23 : lg < 16 / 23 := logb_golden_lt
  have hl0 : 0 < lg := lg_pos
  -- the crude bound for small `H`
  obtain ⟨C₃, hC₃⟩ : ExceptionExponent 3 1 := capMark one_pos (by push_cast; linarith)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p : ℝ) / q := ⟨_, rfl⟩
  have hep : e * q = p := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h2l : 0 < 2 - lg ^ 2 := by nlinarith
  have hS : lg * (8 - 4 * lg - lg ^ 2) < e * (2 - lg ^ 2) := by
    have h1 : e * (2 - lg ^ 2) * q = p * (2 - lg ^ 2) := by rw [← hep]; ring
    have h : lg * (8 - 4 * lg - lg ^ 2) * q < e * (2 - lg ^ 2) * q := by rw [h1]; linarith
    exact lt_of_mul_lt_mul_right h hq'.le
  -- the depth exponent `μ`
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (6 - 3 * lg) / (2 - lg ^ 2) := ⟨_, rfl⟩
  have hμ : μ * (2 - lg ^ 2) = 6 - 3 * lg := by rw [hμdef]; field_simp
  have hμ2 : 2 ≤ μ := by rw [hμdef, le_div_iff₀ h2l]; nlinarith
  have hμ3 : μ < 3 := by rw [hμdef, div_lt_iff₀ h2l]; nlinarith
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 + lg - 2 / 3 * μ * (1 - lg) := ⟨_, rfl⟩
  have hc : c * (2 - lg ^ 2) = lg * (8 - 4 * lg - lg ^ 2) := by
    rw [hcdef]; linear_combination (-(2 : ℝ) / 3 * (1 - lg)) * hμ
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = e - c := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    have : 0 < (e - c) * (2 - lg ^ 2) := by nlinarith
    rw [hsdef]; exact (mul_pos_iff_of_pos_right h2l).mp this
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (2 + lg) * (3 - μ) / 3 := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσdef]; apply div_nonneg _ (by norm_num); nlinarith
  have hσc : σ + μ * lg = c := by rw [hσdef, hcdef]; ring
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s / μ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hμδ : μ * δ = s := by rw [hδdef]; field_simp
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (σ + s) / lg := ⟨_, rfl⟩
  have ha : a * lg = σ + s := by rw [hadef]; field_simp
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  -- the divisor exponent `k`
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / s)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hks : 1 / (k : ℝ) ≤ s / 2 := by
    rw [div_lt_iff₀ hs0] at hk
    rw [div_le_iff₀ hk0]; linarith
  have hexp := line_exponent (e := e) hl0 hl1 hk0 hμ hσdef (by rw [hsdef, hcdef]) hs0.le ha hks
  obtain ⟨Ck, hCk⟩ := card_divisors_pow_le k
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (32 : ℝ) ^ (lg + δ) / (δ * Real.log 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 72 * 2 ^ 21 * 32 ^ δ / (δ * Real.log 2) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 64 * (K₁ + 1) ^ (1 / lg) := ⟨_, rfl⟩
  have hc₀l : c₀ ^ lg = 64 ^ lg * (K₁ + 1) := by
    rw [hc₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hl0.ne', Real.rpow_one]
  have hc₀1 : 64 ≤ c₀ := by
    rw [hc₀]
    have : 1 ≤ (K₁ + 1) ^ (1 / lg) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * (28 * C₁ + 5184 + 6553600 * (K₁ + 1) + 2 ^ 26 * D) :=
    ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = C₂ + C₃ * (6912 : ℝ) ^ (3 / (3 - μ)) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨⌈C₀ ^ q⌉₊, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero, Set.ncard_empty, zero_pow hq.ne']; exact Nat.zero_le _
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℝ, Ae = (H : ℝ) ^ e := ⟨_, rfl⟩
  have hAe1 : 1 ≤ Ae := by rw [hAe]; exact Real.one_le_rpow hH1 he0
  have htot : ((exceptions H).ncard : ℝ) ≤ C₀ * Ae := by
    by_cases hsmall : (H : ℝ) ^ (3 - μ) < 6912
    · -- small `H`: the crude bound
      have h3 : ((exceptions H).ncard : ℝ) ≤ C₃ * (H : ℝ) ^ 3 := by
        have := hC₃ H; rw [pow_one] at this; exact_mod_cast this
      have hH3 : (H : ℝ) ^ 3 ≤ (6912 : ℝ) ^ (3 / (3 - μ)) := by
        have e : (H : ℝ) ^ 3 = ((H : ℝ) ^ (3 - μ)) ^ (3 / (3 - μ)) := by
          rw [← Real.rpow_mul hH0.le, mul_div_cancel₀ _ (by linarith : (3 : ℝ) - μ ≠ 0)]
          norm_cast
        rw [e]
        exact Real.rpow_le_rpow (by positivity) hsmall.le (by apply div_nonneg <;> linarith)
      have hC30 : (0 : ℝ) ≤ C₃ := Nat.cast_nonneg _
      calc ((exceptions H).ncard : ℝ) ≤ C₃ * (6912 : ℝ) ^ (3 / (3 - μ)) := by
            calc _ ≤ C₃ * (H : ℝ) ^ 3 := h3
              _ ≤ _ := mul_le_mul_of_nonneg_left hH3 hC30
        _ ≤ C₀ := by rw [hC₀]; linarith
        _ ≤ C₀ * Ae := le_mul_of_one_le_right (by rw [hC₀]; positivity) hAe1
    push Not at hsmall
    have h := line_large (e := e) (k := k) hH hμ2 hσ0 hσdef (by rw [hσc, hsdef]; ring) hμδ hδ0 ha
      ha0 hk0 hk1 hexp hCk hsmall
    rw [← hC₁, ← hK₁, ← hD, ← hC₂, ← hAe] at h
    have hC3A : 0 ≤ C₃ * (6912 : ℝ) ^ (3 / (3 - μ)) * Ae := by positivity
    rw [hC₀, add_mul]; linarith
  have hAq : Ae ^ q = (H : ℝ) ^ p := by
    rw [hAe, ← Real.rpow_natCast ((H : ℝ) ^ e) q, ← Real.rpow_mul hH0.le, hep, Real.rpow_natCast]
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have hfin : ((exceptions H).ncard : ℝ) ^ q ≤ C₀ ^ q * (H : ℝ) ^ p := by
    rw [← hAq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htot q
  have hceil : C₀ ^ q * (H : ℝ) ^ p ≤ (⌈C₀ ^ q⌉₊ : ℝ) * (H : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hfin.trans hceil

open Real in
/-- `log₂ φ < 25/36`, from `φ^36 = 14930352 φ + 9227465 < 2^25`. -/
theorem logb_golden_lt_25_36 : Real.logb 2 goldenRatio < 25 / 36 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) goldenRatio_pos]
  have h36 : goldenRatio ^ 36 < ((2 : ℝ) ^ ((25 : ℝ) / 36)) ^ 36 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((25 : ℝ) / 36)) 36, ← Real.rpow_mul (by norm_num)]
    have hφ : goldenRatio * (Nat.fib 36 : ℝ) + Nat.fib 35 = goldenRatio ^ 36 :=
      Real.goldenRatio_mul_fib_succ_add_fib 35
    have h36 : Nat.fib 36 = 14930352 := by decide
    have h35 : Nat.fib 35 = 9227465 := by decide
    rw [h36, h35] at hφ
    have hs5 : √5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφlt : goldenRatio < 1.62 := by
      rw [Real.goldenRatio]; linarith
    rw [← hφ]
    norm_num
    linarith
  exact lt_of_pow_lt_pow_left₀ 36 (by positivity) h36

/-- **The mark `217/100`.**  The exceptions of height `≤ H` number `O(H^2.17)` (`lineCapMark`,
with `log₂ φ < 25/36`: `100 λ(8 − 4λ − λ²) < 217 (2 − λ²)`). -/
@[blueprint (title := "The exception count of the ruler is O(H^2.17)")]
theorem exceptionExponent_217_100 : ExceptionExponent 217 100 := by
  apply lineCapMark (by norm_num)
  have h1 := logb_golden_lt_25_36
  have h2 := half_le_lg
  push_cast
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1),
    mul_nonneg (sub_nonneg.mpr h2) (sub_pos.mpr h1).le]

end NormalNumbers.BorelClass.LatticeLine
