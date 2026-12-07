/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CubePrefix
import NormalNumbers.SqrtTwoRoutes.PlasticRigidity

/-!
# Cube roots `∛(1 - 2^-L)`: prefix frequencies by complementing the cubic family

Read `../../../MAZE.md` (row "Cube roots of 1 - 2^-L").

`x_L = ∛(1 - 2^-L) = 1 - z_L` is irrational for every `L ≥ 1` (`x3_irrational`: `Y = 2^L x_L`
has `Y^3 = 8^L - 4^L`, strictly between the cubes of `2^L - 1` and `2^L`), so its binary digits are
the bitwise complement of those of `z_L` (`PlasticRigidity.digitOf_one_sub`).  Complementing a
word is a length-preserving bijection on binary words, so the uniform-in-the-word prefix theorems
for `z_L` transfer verbatim.  For `L = 3r`, `2^r x_{3r} = ∛(8^r - 1)` (`cbrt_eight_pow`), so
these are, up to a shift by `r`, the binary expansions of `∛7, ∛63, ∛511, ...`.

**POSITIVE (prefix frequency, family statement, every `L`, uniform in the word)**
(`cbrt_prefix_freq`, `cbrt_prefix_corridor_N`).  Each `x_L` is one fixed algebraic irrational,
but the prefix length is tied to `L` (`J L`, or `N` with `K 9^(N/L) ≤ L`): this is not normality,
nor even a single frequency, of any fixed number.
-/

namespace NormalNumbers.SqrtTwoRoutes.CubeRoot

open Finset

/-- The cube roots `x_L = (1 - 2^-L)^(1/3)`. -/
noncomputable def x3 (L : ℕ) : ℝ := (1 - 1 / 2 ^ L) ^ ((1 : ℝ) / 3)

theorem x3_eq (L : ℕ) : x3 L = 1 - z L := by simp [x3, z]

theorem base_bounds (L : ℕ) (hL : 1 ≤ L) : 0 < 1 - 1 / (2 : ℝ) ^ L ∧ 1 - 1 / (2 : ℝ) ^ L < 1 := by
  have h2 : (2 : ℝ) ≤ 2 ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have h1 : 1 / (2 : ℝ) ^ L ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have h0 : 0 < 1 / (2 : ℝ) ^ L := by positivity
  constructor <;> linarith

theorem x3_pos (L : ℕ) (hL : 1 ≤ L) : 0 < x3 L :=
  Real.rpow_pos_of_pos (base_bounds L hL).1 _

theorem x3_lt_one (L : ℕ) (hL : 1 ≤ L) : x3 L < 1 :=
  Real.rpow_lt_one (base_bounds L hL).1.le (base_bounds L hL).2 (by norm_num)

theorem x3_cube (L : ℕ) (hL : 1 ≤ L) : x3 L ^ 3 = 1 - 1 / 2 ^ L := by
  have h : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [x3, h]
  exact Real.rpow_inv_natCast_pow (base_bounds L hL).1.le (by norm_num)

/-- `2^r x_{3r} = ∛(8^r - 1)`. -/
theorem cbrt_eight_pow (r : ℕ) (hr : 1 ≤ r) : (2 ^ r * x3 (3 * r)) ^ 3 = 8 ^ r - 1 := by
  rw [mul_pow, x3_cube _ (by omega), ← pow_mul, mul_comm r 3, pow_mul]
  have : (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [this]
  have h8 : (8 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

/-- **Irrationality.**  `Y = 2^L x_L` has `Y^3 = 8^L - 4^L`, strictly between `(2^L - 1)^3` and
`(2^L)^3`. -/
theorem x3_irrational (L : ℕ) (hL : 1 ≤ L) : Irrational (x3 L) := by
  set Y := (2 : ℝ) ^ L * x3 L
  have hY3 : Y ^ 3 = ((8 ^ L - 4 ^ L : ℤ) : ℝ) := by
    simp only [Y]
    rw [mul_pow, x3_cube L hL]
    push_cast
    have e8 : (8 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e8, e4]
    have : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp
  have hYpos : 0 < Y := mul_pos (by positivity) (x3_pos L hL)
  have hnot : ¬ ∃ n : ℤ, Y = n := by
    rintro ⟨n, hn⟩
    set T : ℤ := 2 ^ L
    have hT : 2 ≤ T := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
      simpa [T] using this
    have hcube : n ^ 3 = T ^ 3 - T ^ 2 := by
      have h := hY3
      rw [hn] at h
      have h' : ((n ^ 3 : ℤ) : ℝ) = ((8 ^ L - 4 ^ L : ℤ) : ℝ) := by push_cast at h ⊢; exact h
      have h'' := Int.cast_injective h'
      rw [h'']
      simp only [T]
      rw [← pow_mul, ← pow_mul, mul_comm L 3, mul_comm L 2, pow_mul, pow_mul]; norm_num
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := hn ▸ hYpos
      exact_mod_cast this
    have hlt : n < T := by
      by_contra h
      push Not at h
      have := pow_le_pow_left₀ (by omega) h 3
      nlinarith
    have hgt : T - 1 < n := by
      by_contra h
      push Not at h
      have := pow_le_pow_left₀ (by omega) h 3
      nlinarith
    omega
  have hirr := irrational_nrt_of_notint_nrt 3 (8 ^ L - 4 ^ L) hY3 hnot (by norm_num)
  have hx : x3 L = Y * ((1 / 2 ^ L : ℚ) : ℝ) := by
    simp only [Y]; push_cast
    have : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp
  rw [hx]
  exact hirr.mul_ratCast (by positivity)

/-- The bitwise complement of a word. -/
def wcomp (w : List ℕ) : List ℕ := w.map fun d => 1 - d

theorem wcomp_binary (w : List ℕ) : ∀ d ∈ wcomp w, d < 2 := by
  intro d hd
  simp only [wcomp, List.mem_map] at hd
  obtain ⟨a, -, rfl⟩ := hd
  omega

/-- **Complement.**  `w` occurs in `x_L` at `n` iff the complement of `w` occurs in `z_L` at `n`. -/
theorem occurs_x3_iff (L : ℕ) (hL : 1 ≤ L) (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (n : ℕ) :
    OccursAt 2 (x3 L) w n ↔ OccursAt 2 (z L) (wcomp w) n := by
  have hx0 := x3_pos L hL
  have hx1 := x3_lt_one L hL
  have hz0 : 0 < z L := by rw [x3_eq] at hx1; linarith
  have hz1 : z L < 1 := by rw [x3_eq] at hx0; linarith
  have hzirr : Irrational (z L) := by
    have := Irrational.ratCast_sub (q := 1) (x3_irrational L hL)
    rw [x3_eq] at this; simpa using this
  have fx : Int.fract (x3 L) = 1 - z L := by
    rw [Int.fract_eq_self.2 ⟨hx0.le, hx1⟩, x3_eq]
  have fz : Int.fract (z L) = z L := Int.fract_eq_self.2 ⟨hz0.le, hz1⟩
  have hd : ∀ i, digitOf 2 (Int.fract (x3 L)) i = 1 - digitOf 2 (Int.fract (z L)) i := by
    intro i
    rw [fx, fz]
    exact PlasticRigidity.digitOf_one_sub hzirr hz0 hz1 i
  have hlt : ∀ i, digitOf 2 (Int.fract (z L)) i < 2 := fun i => Nat.mod_lt _ (by norm_num)
  simp only [OccursAt, wcomp, List.length_map, List.getElem_map]
  constructor
  · intro h j hj
    have := h j hj
    have hw' := hw _ (List.getElem_mem hj)
    have := hlt (n + j)
    rw [hd] at *
    omega
  · intro h j hj
    have := h j hj
    have hw' := hw _ (List.getElem_mem hj)
    have := hlt (n + j)
    rw [hd]
    omega

open Classical in
theorem count_x3 (L N : ℕ) (hL : 1 ≤ L) (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    ((range N).filter fun n => OccursAt 2 (x3 L) w n).card
      = ((range N).filter fun n => OccursAt 2 (z L) (wcomp w) n).card := by
  congr 1
  exact filter_congr fun n _ => occurs_x3_iff L hL w hw n

open Classical in
/-- **POSITIVE (prefix frequencies in the cube roots `∛(1 - 2^-L)`, every `L`, family statement,
uniform in the word).**  For every `ε > 0` there is `J₀ ≥ 1` such that for every `J ≥ J₀` there
is `L₀` with: for every binary word `w` and every `L ≥ L₀`, the number of starts `n < J L` at which
`w` occurs in `x_L = ∛(1 - 2^-L)` is within `ε J L` of `J L / 2^|w|`.  The prefix length is tied
to `L`: not normality, nor a single frequency, of any fixed number. -/
theorem cbrt_prefix_freq (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ : ℕ, 0 < J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∃ L₀ : ℕ, ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      ∀ L : ℕ, L₀ ≤ L →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (x3 L) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (x3 L) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  obtain ⟨J₀, hJ₀, H⟩ := cube_prefix_freq ε hε
  refine ⟨J₀, hJ₀, fun J hJ => ?_⟩
  obtain ⟨L₀, HL⟩ := H J hJ
  refine ⟨max 1 L₀, fun w hw L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have := HL (wcomp w) (wcomp_binary w) L (le_trans (le_max_right _ _) hL)
  rw [count_x3 L _ hL1 w hw]
  simpa [wcomp] using this

open Classical in
/-- **POSITIVE (every prefix length in the corridor, cube roots `∛(1 - 2^-L)`).**  For every
`ε > 0` there are `J₀ ≥ 1` and `K ≥ 1` such that for all `L`, `N` with `J₀ L ≤ N` and
`K · 9^(N / L) ≤ L`, and every binary word `w`, the number of starts `n < N` at which `w` occurs in
`x_L = ∛(1 - 2^-L)` is within `ε N` of `N / 2^|w|`. -/
theorem cbrt_prefix_corridor_N (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ K : ℕ, 0 < J₀ ∧ 0 < K ∧ ∀ L N : ℕ, J₀ * L ≤ N → K * 9 ^ (N / L) ≤ L →
      ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      (1 / 2 ^ w.length - ε) * N ≤ (((range N).filter fun n =>
          OccursAt 2 (x3 L) w n).card : ℝ) ∧
      (((range N).filter fun n => OccursAt 2 (x3 L) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * N := by
  obtain ⟨J₀, K, hJ₀, hK, H⟩ := cube_prefix_corridor_N ε hε
  refine ⟨J₀, K, hJ₀, hK, fun L N hN hKL w hw => ?_⟩
  have hL1 : 1 ≤ L := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hKL
  have := H L N hN hKL (wcomp w) (wcomp_binary w)
  rw [count_x3 L _ hL1 w hw]
  simpa [wcomp] using this

/-! ## The unscaled integer radical `∛(8^r - 1)` -/

/-- `2^r x_{3r}` is the real cube root of `8^r - 1`. -/
theorem cbrt_eq (r : ℕ) (hr : 1 ≤ r) :
    2 ^ r * x3 (3 * r) = ((8 : ℝ) ^ r - 1) ^ ((1 : ℝ) / 3) := by
  have h : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [← cbrt_eight_pow r hr, h]
  exact (Real.pow_rpow_inv_natCast (mul_pos (by positivity) (x3_pos _ (by omega))).le
    (by norm_num)).symm

/-- Digit `k` of the fractional part of `2^r u` is digit `k + r` of `u`. -/
theorem digitOf_fract_two_pow (u : ℝ) (hu : 0 ≤ u) (r k : ℕ) :
    digitOf 2 (Int.fract (2 ^ r * u)) k = digitOf 2 u (k + r) := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  set y := (2 : ℝ) ^ r * u
  have hy : y * 2 ^ (k + 1) = u * 2 ^ (k + r + 1) := by simp only [y]; ring
  have hf : Int.fract y * 2 ^ (k + 1) = y * 2 ^ (k + 1) - ((2 * (⌊y⌋ * 2 ^ k) : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊Int.fract y * 2 ^ (k + 1)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg (Int.fract_nonneg _) (by positivity))
  have hm : 0 ≤ ⌊y⌋ * 2 ^ k := mul_nonneg (Int.floor_nonneg.2 (by positivity)) (by positivity)
  rw [hf, Int.floor_sub_intCast, hy] at h0 ⊢
  generalize ⌊y⌋ * 2 ^ k = m at h0 hm ⊢
  omega

/-- Shifting by `2^r`: `w` occurs in `2^r u` at `n` iff it occurs in `u` at `n + r`. -/
theorem occurs_two_pow_mul (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (r : ℕ) (w : List ℕ) (n : ℕ) :
    OccursAt 2 (2 ^ r * u) w n ↔ OccursAt 2 u w (n + r) := by
  have fu : Int.fract u = u := Int.fract_eq_self.2 ⟨hu0, hu1⟩
  simp only [OccursAt, digitOf_fract_two_pow u hu0, fu]
  constructor
  · intro h j hj; rw [show n + r + j = n + j + r by omega]; exact h j hj
  · intro h j hj; rw [show n + j + r = n + r + j by omega]; exact h j hj

/-- **The radical interface.**  A binary word `w` occurs at position `n` of the binary expansion
of the fractional part of `∛(8^r - 1)` iff its bitwise complement occurs at position `n + r` of
`z_{3r} = 1 - (1 - 8^-r)^(1/3)`. -/
theorem occurs_cbrt_iff (r : ℕ) (hr : 1 ≤ r) (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (n : ℕ) :
    OccursAt 2 (((8 : ℝ) ^ r - 1) ^ ((1 : ℝ) / 3)) w n ↔
      OccursAt 2 (z (3 * r)) (wcomp w) (n + r) := by
  rw [← cbrt_eq r hr, occurs_two_pow_mul _ (x3_pos _ (by omega)).le (x3_lt_one _ (by omega))]
  exact occurs_x3_iff _ (by omega) w hw _

end NormalNumbers.SqrtTwoRoutes.CubeRoot
