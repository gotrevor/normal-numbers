/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LacunarySharp

/-!
# The cube lemma: no exception in the pencil `x² - 2^L x + c` below `c ≈ 2^(L/2)`

Lane E, lap 3.

The small root of `x² - 2^L x + c` displays the Catalan blocks `c, c², 2c³, 5c⁴, 14c⁵, …` at
stride `2L` (`LacunarySharp.floor_blockY_sharp`).  Lap 2 read blocks `2` and `4` and got no
exception for `c ≲ 2^(L/3)`.  Block `2` alone, read against block `0`, does better:

* `odd_cube_pair` (**the cube lemma**): an odd `c > 1` with no two adjacent ones has a cube
  with two adjacent ones.  Write `c = 1 + 2^α y`, `y` odd.  If `y ≡ 3 (mod 4)` the pair is in
  `c`; if `α = 1` it is in `c` at bits `0, 1`; otherwise `α ≥ 2`, `y ≡ 1 (mod 4)` and
  `c³ ≡ 1 + 3·2^α (mod 2^(α+2))`, a pair at bits `α, α + 1`.
* `pair_of_not_pow_two`: so `c` or `2c³` has a pair whenever `c` is not a power of two.
* `pencil_hit_pow_two`: the powers of two, by rescaling `x = 2^j w` to the pencils `c ∈ {1, 2}`,
  whose block `4` is `14` or `448`.
* `cubePencil_hit`, `cubePencil_no_exception`: **for `L ≥ 10` and `15c⁴ + 5c < 4^L` the small
  root has an `11`**, so it is not an `Amplify.IsException` at any height.

**The carry.**  Over `𝔽₂` the same pencil `X^L f² + f + X^L c` has root
`f = ∑ X^((2^(i+1)-1)L) c^(2^i)`: block `2` vanishes (`C₂ = 2`), the surviving blocks are the
Frobenius spreads of `c`, and every `11`-free `c` of degree `< L` gives a sibling exception
(the Frobenius part is `CharTwoCount.sq_no_adjacent`; the sibling root itself is not formalized
here).  The cube lemma also fails there: `(1 + X^α)³ = 1 + X^α + X^(2α)
+ X^(3α)` has no adjacent ones (`sibling_cube`).  Both facts the proof uses, `C₂ = 2 ≠ 0` and the binomial
`3 = 0b11` in `c³`, are carries.  So this is a count over `ℝ` that fails in the sibling: in the
range `c < 2^(L/2)/2` the real pencil has no exception and the sibling has about `φ^(L/2)`.

**Weight.**  One pencil per `L`, so `log H` pencils of height `H` out of `H²`; the ruler
(`ExceptionCount`) does not move.  The range is the full displayed range of block `2`
(`LacunarySharp.blockY_lt_floor_of_overlap` ends the display at `B₃ ≈ 4^L`).  Past it the
low bits of block `2` are polluted by block `3`, and for `c ∈ [2^(L/2), 2^(2L/3))` only `c` and
`c²` are displayed, whose joint condition does not collapse (`experiments/ruler_zero/
probe3_square_joint.py`: rate about `1.38`, against `φ`).  General `a` is the open node
`FourBlockRigidity`.  Nothing here touches `√2`.
-/

namespace NormalNumbers.BorelClass.CubeBlock

open NormalNumbers
open NormalNumbers.BorelClass.LacunaryQuadratic (HasPair)
open NormalNumbers.BorelClass.LacunaryZero (hasPair_of_div)
open NormalNumbers.BorelClass.LacunarySharp (block block_mono lacunary_hit_window_sharp)
open NormalNumbers.BorelClass.Amplify (IsException)
open NormalNumbers.SqrtTwoRoutes

/-! ## The cube lemma -/

/-- A pair at bits `i, i + 1` moves to bits `i + e, i + e + 1` under `n ↦ 2^e n`. -/
theorem pair_shift {n i : ℕ} (h : n / 2 ^ i % 4 = 3) (e : ℕ) :
    2 ^ e * n / 2 ^ (i + e) % 4 = 3 := by
  rw [show (2 : ℕ) ^ (i + e) = 2 ^ e * 2 ^ i by rw [pow_add, mul_comm],
    Nat.mul_div_mul_left _ _ (by positivity)]
  exact h

/-- **The cube lemma.**  An odd `c > 1` has two adjacent ones in `c` or in `c³`. -/
@[blueprint (title := "Cube lemma: an odd c > 1 has 11 in c or in c^3")]
theorem odd_cube_pair (c : ℕ) (hc : c % 2 = 1) (h1 : 1 < c) :
    (∃ i, c / 2 ^ i % 4 = 3) ∨ (∃ i, c ^ 3 / 2 ^ i % 4 = 3) := by
  obtain ⟨α, y, hy, hcy⟩ := Nat.exists_eq_two_pow_mul_odd (n := c - 1) (by omega)
  rw [Nat.odd_iff] at hy
  have hc' : c = 1 + 2 ^ α * y := by omega
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp only [pow_zero, one_mul] at hcy
    omega
  have h2α : 2 ≤ 2 ^ α := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
  have hdiv : ∀ K, (1 + 2 ^ α * K) / 2 ^ α = K := fun K => by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
  rcases hy4 with hy1 | hy3
  · rcases Nat.lt_or_ge α 2 with hα2 | hα2
    · -- `α = 1`: the pair is in `c` at bits `0, 1`
      left
      refine ⟨0, ?_⟩
      have : α = 1 := by omega
      subst this
      rw [pow_zero, Nat.div_one, hc', pow_one]
      omega
    · -- `α ≥ 2`: the pair is in `c³` at bits `α, α + 1`
      right
      refine ⟨α, ?_⟩
      obtain ⟨β, rfl⟩ : ∃ β, α = β + 2 := ⟨α - 2, by omega⟩
      have e3 : c ^ 3 = 1 + 2 ^ (β + 2) *
          (3 * y + 4 * (2 ^ β * (3 * y ^ 2 + 2 ^ (β + 2) * y ^ 3))) := by
        rw [hc']; ring
      rw [e3, hdiv]
      generalize 2 ^ β * (3 * y ^ 2 + 2 ^ (β + 2) * y ^ 3) = K
      omega
  · -- `y ≡ 3 (mod 4)`: the pair is in `c` at bits `α, α + 1`
    left
    exact ⟨α, by rw [hc', hdiv]; exact hy3⟩

/-- If `c > 0` is not a power of two, then `c` or `2c³` has two adjacent ones. -/
theorem pair_of_not_pow_two (c : ℕ) (hc : 0 < c) (hne : ∀ e, c ≠ 2 ^ e) :
    HasPair c ∨ HasPair (2 * c ^ 3) := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  rw [Nat.odd_iff] at hm
  have hm1 : 1 < m := by
    by_contra h
    have : m = 1 := by omega
    exact hne e (by rw [this, mul_one])
  rcases odd_cube_pair m hm hm1 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl (hasPair_of_div (pair_shift hi e))
  · right
    have e1 : 2 * (2 ^ e * m) ^ 3 = 2 ^ (3 * e + 1) * m ^ 3 := by ring
    rw [e1]
    exact hasPair_of_div (pair_shift hi _)

/-! ## The pencil `x² - 2^L x + c` -/

theorem block_one_zero (c : ℕ) : block 1 c 0 = c := by
  simp [block, catalan_zero]

theorem block_one_two (c : ℕ) : block 1 c 2 = 2 * c ^ 3 := by
  simp [block, catalan_two]

theorem block_one_three (c : ℕ) : block 1 c 3 = 5 * c ^ 4 := by
  simp [block, catalan_three]

theorem catalan_four : catalan 4 = 14 := by
  rw [catalan_eq_centralBinom_div]; decide

theorem catalan_five : catalan 5 = 42 := by
  rw [catalan_eq_centralBinom_div]; decide

/-- Not a power of two: the pair is in block `0` or block `2`, both displayed. -/
theorem pencil_hit_of_not_pow_two (L c : ℕ) (hc : 0 < c) (hne : ∀ e, c ≠ 2 ^ e)
    (hL : 2 ≤ 2 ^ L) (hS : 15 * c ^ 4 + 5 * c < 4 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, OccursAt 2 x [1, 1] n := by
  have hroot' : ((1 : ℕ) : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
    rw [Nat.cast_one, one_mul]; exact hroot
  have hS3 : 3 * block 1 c (2 + 1) + 5 * (1 * c) < 4 ^ L := by
    rw [show 2 + 1 = 3 from rfl, block_one_three, one_mul]; omega
  have hmono := block_mono 1 c (by norm_num) hc
  have hS1 : 3 * block 1 c (0 + 1) + 5 * (1 * c) < 4 ^ L := by
    have : block 1 c (0 + 1) ≤ block 1 c (2 + 1) := hmono (by norm_num)
    omega
  rcases pair_of_not_pow_two c hc hne with h | h
  · obtain ⟨n, -, -, hn⟩ := lacunary_hit_window_sharp 1 c L 0 (by norm_num) hc (by omega) hS1
      (by rw [block_one_zero]; exact h) x hx1 hroot'
    exact ⟨n, hn⟩
  · obtain ⟨n, -, -, hn⟩ := lacunary_hit_window_sharp 1 c L 2 (by norm_num) hc (by omega) hS3
      (by rw [block_one_two]; exact h) x hx1 hroot'
    exact ⟨n, hn⟩

/-- Digits under `x ↦ 2^j x`: a pair at position `n ≥ j` of `w` is at `n - j` in `2^j w`. -/
theorem occurs_two_pow_mul (w : ℝ) (j n : ℕ) (hjn : j ≤ n) (h : OccursAt 2 w [1, 1] n) :
    OccursAt 2 (2 ^ j * w) [1, 1] (n - j) := by
  rw [QuadHeight.occurs_iff_floor] at h ⊢
  have e1 : (2 : ℝ) ^ (n - j + 2) * (2 ^ j * w) = 2 ^ (n + 2) * w := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [e1]; exact h

/-- **Powers of two.**  `x² - 2^L x + 2^e` rescales (`x = 2^j w`, `j = ⌊e/2⌋`) to
`w² - 2^(L-j) w + 2^(e mod 2)`, whose block `4` is `14` or `448`. -/
theorem pencil_hit_pow_two (L e : ℕ) (hL : 10 ≤ L) (he : 2 * e < L)
    (x : ℝ) (hx1 : x < 1) (hroot : x ^ 2 - 2 ^ L * x + (2 : ℝ) ^ e = 0) :
    ∃ n, OccursAt 2 x [1, 1] n := by
  set j := e / 2 with hj
  set c₀ : ℕ := 2 ^ (e % 2) with hc₀
  set L' := L - j with hL'
  have hL'7 : 7 ≤ L' := by omega
  have hc₀pos : 0 < c₀ := by positivity
  have hc₀le : c₀ ≤ 2 := by
    have : e % 2 ≤ 1 := by omega
    calc c₀ = 2 ^ (e % 2) := rfl
      _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
      _ = 2 := by norm_num
  set w : ℝ := x / 2 ^ j with hw
  have hpj : (0 : ℝ) < 2 ^ j := by positivity
  have hxw : x = 2 ^ j * w := by rw [hw]; field_simp
  have hLj : (2 : ℝ) ^ L = 2 ^ L' * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have he' : (2 : ℝ) ^ e = (2 ^ j) ^ 2 * (c₀ : ℝ) := by
    rw [hc₀, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]; congr 1; omega
  have hwroot : ((1 : ℕ) : ℝ) * w ^ 2 - 2 ^ L' * w + (c₀ : ℝ) = 0 := by
    rw [hxw, hLj, he'] at hroot
    have hq : (2 : ℝ) ^ j * 2 ^ j ≠ 0 := by positivity
    rw [Nat.cast_one, one_mul]
    have : (2 ^ j * 2 ^ j) * (w ^ 2 - 2 ^ L' * w + c₀) = 0 := by
      linear_combination hroot
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hq
    · exact h
  have hw1 : w < 1 := by
    rw [hw, div_lt_one hpj]
    exact lt_of_lt_of_le hx1 (one_le_pow₀ (by norm_num))
  have h2a : 2 * 1 ≤ 2 ^ L' := by
    calc 2 * 1 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS : 3 * block 1 c₀ (4 + 1) + 5 * (1 * c₀) < 4 ^ L' := by
    have hb : block 1 c₀ (4 + 1) = 42 * c₀ ^ 6 := by
      simp [block, catalan_five]
    have h6 : c₀ ^ 6 ≤ 64 := by
      calc c₀ ^ 6 ≤ 2 ^ 6 := Nat.pow_le_pow_left hc₀le 6
        _ = 64 := by norm_num
    have h47 : 4 ^ 7 ≤ 4 ^ L' := Nat.pow_le_pow_right (by norm_num) hL'7
    rw [hb]
    have : (4 : ℕ) ^ 7 = 16384 := by norm_num
    omega
  have hk : HasPair (block 1 c₀ 4) := by
    have hb : block 1 c₀ 4 = 14 * c₀ ^ 5 := by simp [block, catalan_four]
    rw [hb]
    have hcase : c₀ = 1 ∨ c₀ = 2 := by omega
    rcases hcase with h | h <;> rw [h]
    · exact hasPair_of_div (i := 1) (by norm_num)
    · exact hasPair_of_div (i := 6) (by norm_num)
  obtain ⟨n, hn1, -, hn⟩ := lacunary_hit_window_sharp 1 c₀ L' 4 (by norm_num) hc₀pos h2a hS hk
    w hw1 hwroot
  have hjn : j ≤ n := by
    have : 2 * 4 * L' ≤ n + L' := hn1
    omega
  refine ⟨n - j, ?_⟩
  rw [hxw]
  exact occurs_two_pow_mul w j n hjn hn

/-- **The pencil `x² - 2^L x + c` has no exception below `c ≈ 2^(L/2)`.**  For `L ≥ 10` and
`15c⁴ + 5c < 4^L`, every root `x < 1` has two adjacent ones. -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for 15c^4 + 5c < 4^L")]
theorem cubePencil_hit (L c : ℕ) (hL : 10 ≤ L) (hc : 0 < c) (hS : 15 * c ^ 4 + 5 * c < 4 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, OccursAt 2 x [1, 1] n := by
  by_cases hpow : ∃ e, c = 2 ^ e
  · obtain ⟨e, rfl⟩ := hpow
    have he : 2 * e < L := by
      have h1 : (2 : ℕ) ^ (4 * e) < 2 ^ (2 * L) := by
        have e1 : (2 : ℕ) ^ (4 * e) = (2 ^ e) ^ 4 := by rw [← pow_mul, mul_comm]
        have e2 : (2 : ℕ) ^ (2 * L) = 4 ^ L := by rw [pow_mul]; norm_num
        rw [e1, e2]; omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
      omega
    refine pencil_hit_pow_two L e hL he x hx1 ?_
    exact_mod_cast hroot
  · push_neg at hpow
    have h2L : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact pencil_hit_of_not_pow_two L c hc hpow h2L hS x hx1 hroot

/-- No member of the pencil in the range is an `Amplify.IsException`, at any height. -/
theorem cubePencil_no_exception (L c H : ℕ) (hL : 10 ≤ L) (hc : 0 < c)
    (hS : 15 * c ^ 4 + 5 * c < 4 ^ L) (x : ℝ) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) : ¬ IsException H x := by
  rintro ⟨-, -, -, hfree, -⟩
  obtain ⟨n, hn⟩ := cubePencil_hit L c hL hc hS x hx1 hroot
  exact hfree n hn

/-! ## The sibling: the cube lemma fails when `2 = 0` -/

theorem two_eq_zero_polyZMod2 : (2 : Polynomial (ZMod 2)) = 0 := by
  simpa using CharP.cast_eq_zero (Polynomial (ZMod 2)) 2

/-- **The cube lemma consumes a carry.**  Over `𝔽₂`, `(1 + X^α)³ = 1 + X^α + X^(2α) + X^(3α)`:
the binomial `3 = 0b11` that puts the pair at bits `α, α + 1` of `(1 + 2^α y)³` is `1` here, and
for `α ≥ 2` the four exponents are pairwise at distance `≥ 2`. -/
theorem sibling_cube (α : ℕ) :
    ((1 + Polynomial.X ^ α) ^ 3 : Polynomial (ZMod 2)) =
      1 + Polynomial.X ^ α + Polynomial.X ^ (2 * α) + Polynomial.X ^ (3 * α) := by
  linear_combination (Polynomial.X ^ α + Polynomial.X ^ (2 * α)) * two_eq_zero_polyZMod2

/-! ## Past block `2`: only `c` and `c²` are displayed -/

/-- **Refuted: a top-bit cube lemma.**  Candidate for pushing past `2^(L/2)`: in the range
`2^(L/2) ≤ c < 2^((2L-1)/3)` the bits of `2c³` above the carry `δ = ⌊5c⁴/4^L⌋` are displayed
cleanly, so a pair among them would give an `11`.  They need not contain one: `L = 24`,
`c = 10785 = 0b10101000100001` (itself `11`-free), `δ < 2^8`, and `2c³ / 2^10` has no pair.
`experiments/ruler_zero/probe3_topcube.py` finds 3 to 6 such `c` for each `L ∈ {24, 30, 36, 40}`;
in every one of the about `3.8·10⁵` cases the full window `[0, 2L)` of `⌊2^(5L) x⌋` still has a
pair, so the range is probably exception-free, but not by reading block `2` alone. -/
theorem topCube_counterexample :
    ¬ HasPair (2 * 10785 ^ 3 / 2 ^ 10) ∧ ¬ HasPair 10785 ∧ 5 * 10785 ^ 4 / 4 ^ 24 < 2 ^ 8 ∧
      2 ^ 12 ≤ 10785 ∧ 10785 < 2 ^ 15 := by
  unfold HasPair
  decide


/-- Residues `r < 2^k` with `r` and `r² mod 2^k` both free of adjacent ones. -/
def jointRes (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r =>
    r &&& (r >>> 1) = 0 ∧ (r * r % 2 ^ k) &&& ((r * r % 2 ^ k) >>> 1) = 0

/-- **Node (proved, lane E lap 5: `CubeBlock.squareJointRate` in `SquareJointRateProved.lean`): the
joint square rate.**  `#{r < 2^k : r, r² mod 2^k both 11-free} = O((3/2)^k)`.  The proof is the
tile certificate of `SquareTile.lean` / `SquareRate.lean` (`SquareRate.J_card_le`), not the Fourier
route sketched below.  The text that follows is the node as stated in lap 3,
kept for the record.

For `c ∈ [2^(L/2), 2^(2L/3))` the pencil `x² - 2^L x + c` displays `c` and `c²` but no longer the
low bits of `2c³`, so an exception there has `c mod 2^k ∈ jointRes k` for `2^k > c`.  Unlike
`odd_cube_pair`, this joint condition does not collapse.  Evidence
(`experiments/ruler_zero/probe3_square_joint.py`, exact): `card (jointRes k)` for
`k = 16, 24, 32` is `895, 14691, 199636`, per-step rate falling from `1.50` to `1.376`, against
`fib (k + 2)` (rate `φ ≈ 1.618`) for the carry-less square, which reproduces `fib (k + 2)`
exactly (the control).  The random model gives `φ²/2 ≈ 1.309`.

Why a proof is not immediate: write `r = 1 + 2^α y`.  Then `r² = (2r - 1) + 4^α y²`, so below bit
`2α` the square is a shift of `r` and the joint condition is empty; the residues with
`α > k/2` alone number about `φ^(k/2)`.  Each later window of `r²` is a translate of the next
window of `y` by a carry from the history, and bounding the count needs those translates to be
spread, which is a Fourier statement about the `11`-free set under multiplication by odd `y`.
What it would give: on the pencil range `[2^(L/2), 2^(2L/3))`, at most `O(c^0.585)` exceptions
below `c`, against about `c^0.694` in the sibling.  It does not move `ExceptionCount`. -/
def SquareJointRate : Prop := ∃ C : ℕ, ∀ k, 2 ^ k * (jointRes k).card ≤ C * 3 ^ k

/-! ## General `a`: an open node -/

/-- **Open node: four-block rigidity.**  For odd `a, c`, if the first four Catalan blocks
`c, a c², 2 a² c³, 5 a³ c⁴` of `a x² - 2^L x + c` have no two adjacent ones, then `a = c = 1`
(whose block `4`, `14`, has a pair).

Evidence: exhaustive over odd `a < 2^9`, `c < 2^11` (`experiments/ruler_zero/probe3_cube.py`):
blocks `0..2` alone leave `17` pairs, among them `(13, 5)` (the `11`-free geometric progression
`5, 325, 21125`), so three blocks do not suffice for general `a`; adding block `3` leaves only
`(1, 1)`.  The box is weaker evidence than it looks, because the statement is **not 2-adic**:
if `a ≡ c⁻¹ (mod 2^N)` the low `N` bits of the four blocks are those of `c, c, c, 5c`, which are
`11`-free for many `c`, so the pairs must come from the high bits (the 2-adic count for blocks
`0..2` grows, `probe3_fourblock.py`: `1.6·10⁶` residue pairs mod `2^20`; that run was killed
for memory before block `3`).  Contrast `a = 1`, where `odd_cube_pair` is purely 2-adic.

What it would give: with the reduction to odd parts and a power-of-two rescaling as in
`pencil_hit_pow_two`, no exception in `a x² - 2^L x + c` for `42 a⁴ c⁵ ≲ 4^L`, against
`126 a⁵ c⁶ < 4^L` from `LacunarySharp`.  That family has about `2^(L/2)` members, the same order
as the `a = 1` range of `cubePencil_hit`, so the gain in count is a constant factor.  Mechanism
for a proof: none known; the 2-adic valuation cases of `c - 1` and `a c² - 1` (hand-derived, not
checked in Lean) settle all but
equal valuations and `v₂(ac² - 1) = 2`, and the family `a ≡ c⁻¹` shows the rest needs size. -/
def FourBlockRigidity : Prop :=
  ∀ a c : ℕ, a % 2 = 1 → c % 2 = 1 → ¬ HasPair c → ¬ HasPair (a * c ^ 2) →
    ¬ HasPair (2 * a ^ 2 * c ^ 3) → ¬ HasPair (5 * a ^ 3 * c ^ 4) → a = 1 ∧ c = 1

end NormalNumbers.BorelClass.CubeBlock
