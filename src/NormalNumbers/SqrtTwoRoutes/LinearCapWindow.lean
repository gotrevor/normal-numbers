/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DirichletWindow
import NormalNumbers.SqrtTwoRoutes.DirichletLinearWalk

/-!
# A linear odd-multiplier cap from a modular walk

The main theorems are stated conditionally on **`ModularWalk`**, an elementary statement about
walks `m θ` modulo one, stated below as a `Prop`.  It is discharged by **`modularWalk`**, which is
`DirichletLinearWalk.linear_walk`, and the primed theorems (`linear_hit'`, `linear_forcing'`,
`sqrtTwo_linear_window'`, `sqrtTwo_linear_triples'`, `sqrtTwo_linear_quads'`) are the
unconditional versions.

**`linear_hit`**: for every binary word `W` of length `k` (put `L = 2^k`), every irrational `x`
and every start `N`, one odd `o < 3 L` puts `W` in the binary expansion of `o x` at some position
`≥ N`.

**`linear_forcing`**: one fixed odd `o < 3 L` carries `W` at arbitrarily late positions in `o x`.

**`sqrtTwo_linear_window`**: for `x = √2`, the hit can be taken in `[N, 2N + 2k + 2]`, the same
slope-two deadline as `DirichletWindow.sqrtTwo_dirichlet_window`, with cap `3 · 2^k` in place of
`2 · 4^k`.

**`sqrtTwo_linear_triples`**, **`sqrtTwo_linear_quads`**: through `deBruijn3` (length 10) and
`deBruijn4` (length 19), one odd `o < 3 · 2^10`, resp. `o < 3 · 2^19`, and one start `n` with
`N ≤ n ≤ 2N + 22`, resp. `2N + 40`, carry every three-bit, resp. four-bit, word in `o √2` at an
offset `i < 8`, resp. `i < 16`, from `n`.

The walk statement.  `ModularWalk` says: if `h θ = J + σ` with `h > 0`, `J` coprime to `h`, and
`0 < σ < 1/L`, then every window `(u, u + 1/L) ⊆ [0, 1]` contains `fract (m θ)` for some
`0 < m < 1/σ + h`.  A proof sketch: put `p = ⌊h u⌋`, choose `b` with `b J ≡ p (mod h)`, and take
`m ≡ b (mod h)` in `(T, T + h]` with `T = (h u - p)/σ`.  Then
`fract (m θ) = fract (p/h + m σ/h) ∈ (u, u + σ]`.

Proof of one hit (`reduced_hit`).  Dirichlet at `y = 2^N x` gives `0 < d ≤ L` and `j` with
`0 < |d y - j| ≤ 1/(L+1)`; dividing by `gcd (d, j)` (`reduced_approx`) gives a coprime pair
`(D, j')` with `0 < D ≤ L` and `0 < |e| < 1/L`, `e = D y - j'`.  Write `D = 2^v h` with `h` odd,
so `j'` is coprime to `h`.  `scale_step` gives `s` with `1/(2L) ≤ σ = 2^s |e| < 1/L`.  With
`ε = sign e`, `θ = ε 2^(s+v) y` and `J = ε 2^s j'` we get `h θ = J + σ`, and `J` is coprime to `h`
because `h` is odd.  The target window is `u = A/L` if `ε = 1` and `u = 1 - (A+1)/L` if `ε = -1`,
where `[A/L, (A+1)/L)` is the `W` cylinder; for `ε = -1` the identity
`fract (-z) = 1 - fract z` (valid since `fract (-z) > 0`) flips the window back.
`ModularWalk` gives `0 < m < 1/σ + h ≤ 2L + L`, so `m < 3L`.  Writing `m = 2^r o` with `o` odd,
the orbit point of `o x` at position `N + s + v + r` lies in the cylinder, and `o ≤ m < 3L`.
Also `2^(v+r) ≤ D m < 4 L^2`, so `v + r ≤ 2k + 1`.  For `√2`,
`FurstenbergWord.sqrtTwo_error_lower` and `round_le` give `|e| ≥ 1/(4 D 2^N) ≥ 1/(4 L 2^N)`, so
`s ≤ N + 1` exactly as in `DirichletWindow`, and the hit is at `n ≤ 2N + 2k + 2`.

Numeric check (exact integer `√2` digits, not part of the build): for `W = deBruijn3` and
`N = 0, …, 40`, with `d` the Dirichlet minimizer and `m` the least walk step of the sketch above,
every hit is confirmed against the digits of `o √2`; the observed `n - 2N` is at most `1`
(bound `22`), the observed `s - N` at most `1`, and the observed `o` at most `867` (bound `3072`).
For comparison, the least odd `o` with `deBruijn3` in `o √2` at some `n ∈ [N, 2N + 22]` is at
most `191` over the same range.

**Weight.**  Unconditional: the walk lemma is `DirichletLinearWalk.linear_walk`, and the primed theorems use it.  The cap `3 · 2^k` is linear in `2^k`, against `DirichletWindow`'s `2 · 4^k`.  For a
single word the cap is within a factor `6` of the sparse lower control, according to a
claim for words whose first and last digits are `1`; that claim is not checked here.  For the
all-`k`-bit-words corollaries the word is de Bruijn of length `2^k + k - 1`, so `log₂` of the
cap is `2^k + k + O(1)`.  The deadline is unchanged: slope two, `2N + 2k + 2`.  It is not an
improvement on fixed-`k` certificates: `EightWaitTime` has odd `101` for all eight triples (with
a slope-`16` deadline), far below `3 · 2^10`.
-/

namespace NormalNumbers.SqrtTwoRoutes.LinearCapWindow

open NormalNumbers Set Filter
open NormalNumbers.SqrtTwoRoutes.DirichletForcing
open NormalNumbers.SqrtTwoRoutes.DirichletWindow

/-- **The modular walk statement** (proved as `DirichletLinearWalk.linear_walk`; see
`modularWalk`): if `h θ = J + σ` with `J`
coprime to `h > 0` and `0 < σ < 1/L`, then every window `(u, u + 1/L) ⊆ [0, 1]` contains
`fract (m θ)` for some `0 < m < 1/σ + h`. -/
def ModularWalk : Prop := ∀ (h : ℕ) (J : ℤ) (θ σ u L : ℝ), 0 < h → IsCoprime J (h : ℤ) →
    (h : ℝ) * θ = J + σ → 0 < σ → σ < 1 / L → 0 ≤ u → u + 1 / L ≤ 1 →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) < 1 / σ + h ∧ u < Int.fract (m * θ) ∧ Int.fract (m * θ) < u + 1 / L

/-- **A reduced Dirichlet approximation**: for irrational `y` and every `k`, a coprime pair
`(D, j)` with `0 < D ≤ 2^k` and `0 < |D y - j| < 1/2^k`. -/
theorem reduced_approx {y : ℝ} (hy : Irrational y) (k : ℕ) :
    ∃ D : ℕ, ∃ j : ℤ, 0 < D ∧ D ≤ 2 ^ k ∧ IsCoprime j (D : ℤ) ∧
      (D : ℝ) * y - j ≠ 0 ∧ |(D : ℝ) * y - j| < 1 / 2 ^ k := by
  obtain ⟨j, d, hd0, hdL, happ⟩ :=
    Real.exists_int_int_abs_mul_sub_le y (n := 2 ^ k) (by positivity)
  have hg : 0 < Int.gcd j d := Int.gcd_pos_of_ne_zero_right _ hd0.ne'
  obtain ⟨g, j', d', hg0, hgcd, hj, hd⟩ := Int.exists_gcd_one' hg
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
  have hd'0 : 0 < d' := by
    by_contra hc
    have : d' * (g : ℤ) ≤ 0 := by nlinarith
    omega
  have hD : ((d'.toNat : ℕ) : ℤ) = d' := Int.toNat_of_nonneg hd'0.le
  have hDR : ((d'.toNat : ℕ) : ℝ) = (d' : ℝ) := by exact_mod_cast hD
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hdR : (d : ℝ) = d' * g := by rw [hd]; push_cast; ring
  have hjR : (j : ℝ) = j' * g := by rw [hj]; push_cast; ring
  have hee : (d : ℝ) * y - j = g * ((d' : ℝ) * y - j') := by rw [hdR, hjR]; ring
  have hd'R : (0 : ℝ) < d' := by exact_mod_cast hd'0
  refine ⟨d'.toNat, j', by omega, ?_, ?_, ?_, ?_⟩
  · have : d' ≤ d := by nlinarith
    omega
  · rw [hD]; exact Int.isCoprime_iff_gcd_eq_one.2 hgcd
  · rw [hDR]
    intro h0
    apply hy
    refine ⟨(j' : ℚ) / d', ?_⟩
    push_cast
    rw [div_eq_iff hd'R.ne']
    linear_combination -h0
  · rw [hDR]
    have h1 : |(d' : ℝ) * y - j'| ≤ |(d : ℝ) * y - j| := by
      rw [hee, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)]
      have := abs_nonneg ((d' : ℝ) * y - j')
      nlinarith
    have h2 : (1 : ℝ) / (((2 ^ k : ℕ) : ℝ) + 1) < 1 / 2 ^ k := by
      push_cast; apply one_div_lt_one_div_of_lt (by positivity); linarith
    linarith

/-- **One hit from a reduced approximation**: a coprime pair `(D, j)` with `0 < D ≤ L = 2^|W|`
and `0 < |e| < 1/L`, `e = D 2^N x - j`, gives a doubling count `s` with `2^s |e| < 1/L`, and an odd
`o < 3L` and `w ≤ 2|W| + 1` with `W` at position `N + s + w` in `o x`. -/
theorem reduced_hit (hw : ModularWalk) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (x : ℝ) (N D : ℕ)
    (j : ℤ) (hD0 : 0 < D) (hDL : D ≤ 2 ^ W.length) (hcop : IsCoprime j (D : ℤ))
    (he0 : (D : ℝ) * (2 ^ N * x) - j ≠ 0)
    (hel : |(D : ℝ) * (2 ^ N * x) - j| < 1 / 2 ^ W.length) :
    ∃ s : ℕ, 2 ^ s * |(D : ℝ) * (2 ^ N * x) - j| < 1 / 2 ^ W.length ∧
      ∃ o w : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧ w ≤ 2 * W.length + 1 ∧
        OccursAt 2 ((o : ℝ) * x) W (N + s + w) := by
  set k := W.length with hk
  set A : ℕ := blockNatVal 2 W with hA
  have hAlt : A < 2 ^ k := blockNatVal_lt 2 W hW
  set L : ℝ := (2 : ℝ) ^ k with hLdef
  have hL : 0 < L := by positivity
  have hAL : (A : ℝ) + 1 ≤ L := by
    have : A + 1 ≤ 2 ^ k := hAlt
    simp only [L]; exact_mod_cast this
  have hA0 : 0 ≤ (A : ℝ) / L := by positivity
  set y : ℝ := 2 ^ N * x with hy
  set e : ℝ := (D : ℝ) * y - j with he
  -- odd part of `D`
  obtain ⟨v, h, hhodd, hDvh⟩ := Nat.exists_eq_two_pow_mul_odd hD0.ne'
  have hh0 : 0 < h := hhodd.pos
  have hcoph : IsCoprime j (h : ℤ) :=
    hcop.of_isCoprime_of_dvd_right ⟨2 ^ v, by rw [hDvh]; push_cast; ring⟩
  have hDR : (D : ℝ) = 2 ^ v * h := by rw [hDvh]; push_cast; ring
  have hhL : (h : ℝ) ≤ L := by
    have h1 : h ≤ D := by rw [hDvh]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have : h ≤ 2 ^ k := le_trans h1 hDL
    simp only [L]; exact_mod_cast this
  obtain ⟨s, hs1, hs2⟩ := scale_step e L hL (abs_pos.2 he0) hel
  have h2h : IsCoprime (2 : ℤ) (h : ℤ) := by
    obtain ⟨c, hc⟩ := hhodd
    exact ⟨-(c : ℤ), 1, by rw [hc]; push_cast; ring⟩
  -- the sign of `e` picks the target window
  obtain ⟨ε, u, hε, hεe, hu0, hu1, htrans⟩ : ∃ (ε : ℤ) (u : ℝ), (ε = 1 ∨ ε = -1) ∧
      (ε : ℝ) * e = |e| ∧ 0 ≤ u ∧ u + 1 / L ≤ 1 ∧
      ∀ z : ℝ, u < Int.fract ((ε : ℝ) * z) → Int.fract ((ε : ℝ) * z) < u + 1 / L →
        Int.fract z ∈ Ico ((A : ℝ) / L) (((A : ℝ) + 1) / L) := by
    have hsplit : ((A : ℝ) + 1) / L = A / L + 1 / L := add_div _ _ _
    have hu0' : (0 : ℝ) ≤ 1 - ((A : ℝ) + 1) / L := by
      rw [sub_nonneg, div_le_one hL]; exact hAL
    rcases lt_or_gt_of_ne he0 with hneg | hpos
    · refine ⟨-1, 1 - ((A : ℝ) + 1) / L, Or.inr rfl, ?_, hu0', ?_, ?_⟩
      · rw [abs_of_neg hneg]; push_cast; ring
      · rw [hsplit]; linarith
      · intro z hlo hhi
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hlo hhi
        have hne : Int.fract z ≠ 0 := by
          intro h0
          rw [Int.fract_neg_eq_zero.2 h0] at hlo
          linarith
        rw [Int.fract_neg hne] at hlo hhi
        rw [hsplit] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
    · refine ⟨1, (A : ℝ) / L, Or.inl rfl, ?_, hA0, ?_, ?_⟩
      · rw [abs_of_pos hpos]; push_cast; ring
      · rw [← add_div, div_le_one hL]; exact hAL
      · intro z hlo hhi
        simp only [Int.cast_one, one_mul] at hlo hhi
        rw [hsplit]; exact ⟨hlo.le, hhi⟩
  -- the modular walk
  have hεcop : IsCoprime ε (h : ℤ) := by
    rcases hε with rfl | rfl
    · exact isCoprime_one_left
    · exact (IsCoprime.neg_left_iff _ _).2 isCoprime_one_left
  have hJcop : IsCoprime (ε * 2 ^ s * j) (h : ℤ) := (hεcop.mul_left h2h.pow_left).mul_left hcoph
  have hθeq : (h : ℝ) * ((ε : ℝ) * 2 ^ (s + v) * y) = ((ε * 2 ^ s * j : ℤ) : ℝ) + 2 ^ s * |e| := by
    push_cast
    rw [← hεe, pow_add]
    simp only [e]
    rw [hDR]; ring
  have hσpos : 0 < 2 ^ s * |e| := mul_pos (by positivity) (abs_pos.2 he0)
  obtain ⟨m, hm0, hmlt, hlo, hhi⟩ := hw h (ε * 2 ^ s * j) ((ε : ℝ) * 2 ^ (s + v) * y)
    (2 ^ s * |e|) u L hh0 hJcop hθeq hσpos hs2 hu0 hu1
  -- size of the walk step
  have hm3 : (m : ℝ) < 3 * L := by
    have h1 : 1 / (2 ^ s * |e|) ≤ 2 * L := by
      rw [div_le_iff₀ hσpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)).1 hs1
      nlinarith
    linarith
  have hmN : m < 3 * 2 ^ k := by
    have : (m : ℝ) < ((3 * 2 ^ k : ℕ) : ℝ) := by push_cast; exact hm3
    exact_mod_cast this
  obtain ⟨r, o, hoodd, hmro⟩ := Nat.exists_eq_two_pow_mul_odd hm0.ne'
  have hmR : (m : ℝ) = 2 ^ r * o := by rw [hmro]; push_cast; ring
  have hom : o ≤ m := by rw [hmro]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hvr : v + r ≤ 2 * k + 1 := by
    have ho0 := hoodd.pos
    have h1 : 2 ^ (v + r) ≤ D * m := by
      rw [hDvh, hmro, pow_add]
      calc 2 ^ v * 2 ^ r = (2 ^ v * 1) * (2 ^ r * 1) := by ring
        _ ≤ (2 ^ v * h) * (2 ^ r * o) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hh0) (Nat.mul_le_mul_left _ ho0)
    have hk0 : 0 < 2 ^ k := by positivity
    have h2 : D * m < 2 ^ k * (3 * 2 ^ k) := by
      have := Nat.mul_le_mul_right m hDL
      nlinarith
    have h3 : 2 ^ k * (3 * 2 ^ k) < 2 ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = k + k + 2 by ring, pow_add, pow_add]
      nlinarith
    by_contra hc
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 * k + 2 ≤ v + r by omega)
    omega
  refine ⟨s, hs2, o, v + r, hoodd, by omega, hvr, ?_⟩
  apply (occursAt_iff_orbit_mem 2 le_rfl _ W hW (N + s + (v + r))).2
  simp only [orbit, Nat.cast_ofNat]
  rw [← hA, ← hk, ← hLdef]
  have hz : (o : ℝ) * x * 2 ^ (N + s + (v + r)) = (m : ℝ) * 2 ^ (s + v) * y := by
    rw [hmR]; simp only [y, pow_add]; ring
  have hflip : (ε : ℝ) * ((m : ℝ) * 2 ^ (s + v) * y) = (m : ℝ) * ((ε : ℝ) * 2 ^ (s + v) * y) := by
    ring
  rw [hz]
  exact htrans _ (by rw [hflip]; exact hlo) (by rw [hflip]; exact hhi)

/-- **One hit past any start, linear cap** (conditional on `ModularWalk`): an odd multiplier
`o < 3 · 2^|W|` puts `W` in `o x` at some position `≥ N`. -/
theorem linear_hit (hw : ModularWalk) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ}
    (hx : Irrational x) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧ ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n := by
  have hy : Irrational ((2 : ℝ) ^ N * x) := by
    have := hx.natCast_mul (m := 2 ^ N) (by positivity)
    push_cast at this; exact this
  obtain ⟨D, j, hD0, hDL, hcop, he0, hel⟩ := reduced_approx hy W.length
  obtain ⟨s, -, o, w, hodd, hoC, -, hocc⟩ := reduced_hit hw W hW x N D j hD0 hDL hcop he0 hel
  exact ⟨o, hodd, hoC, N + s + w, by omega, hocc⟩

/-- **Linear-cap forcing** (conditional on `ModularWalk`): one fixed odd `o < 3 · 2^|W|` carries
`W` arbitrarily late in `o x`, for every irrational `x`. -/
theorem linear_forcing (hw : ModularWalk) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ}
    (hx : Irrational x) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧ ∀ N, ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n := by
  classical
  set C := 3 * 2 ^ W.length
  -- pigeonhole over the finite menu, along arbitrarily late hits
  have hpig : ∃ o ∈ (Finset.range C).filter Odd,
      ∃ᶠ n in atTop, OccursAt 2 ((o : ℝ) * x) W n := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ o ∈ (Finset.range C).filter Odd,
        ¬ OccursAt 2 ((o : ℝ) * x) W n :=
      (eventually_all_finset _).2 fun o ho => hno o ho
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨o, hodd, hoC, n, hn, hocc⟩ := linear_hit hw W hW hx N
    exact hN n hn o (Finset.mem_filter.2 ⟨Finset.mem_range.2 hoC, hodd⟩) hocc
  obtain ⟨o, ho, hfreq⟩ := hpig
  obtain ⟨hoC, hodd⟩ := Finset.mem_filter.1 ho
  exact ⟨o, hodd, Finset.mem_range.1 hoC, fun N => (frequently_atTop.1 hfreq) N⟩

/-- **One hit in a slope-two window, linear cap** (conditional on `ModularWalk`): for every
binary word `W` and every start `N`, an odd `o < 3 · 2^|W|` puts `W` in `o √2` at some position
in `[N, 2N + 2|W| + 2]`. -/
theorem sqrtTwo_linear_window (hw : ModularWalk) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧
      ∃ n, N ≤ n ∧ n ≤ 2 * N + 2 * W.length + 2 ∧
        OccursAt 2 ((o : ℝ) * Real.sqrt 2) W n := by
  have hy : Irrational ((2 : ℝ) ^ N * Real.sqrt 2) := by
    have := irrational_sqrt_two.natCast_mul (m := 2 ^ N) (by positivity)
    push_cast at this; exact this
  obtain ⟨D, j, hD0, hDL, hcop, he0, hel⟩ := reduced_approx hy W.length
  obtain ⟨s, hs2, o, w, hodd, hoC, hwk, hocc⟩ :=
    reduced_hit hw W hW (Real.sqrt 2) N D j hD0 hDL hcop he0 hel
  set k := W.length with hk
  set L : ℝ := (2 : ℝ) ^ k with hLdef
  set e : ℝ := (D : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2) - j with he
  have hL : 0 < L := by positivity
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDLR : (D : ℝ) ≤ L := by simp only [L]; exact_mod_cast hDL
  -- the `√2`-specific lower bound on the error
  have helow : 1 / (4 * L * 2 ^ N) ≤ |e| := by
    have hlow := FurstenbergWord.sqrtTwo_error_lower (N := N) hD0
    rw [show (D : ℝ) * 2 ^ N * Real.sqrt 2 = (D : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2) by ring]
      at hlow
    have hrl := round_le ((D : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2)) j
    have hmono : 1 / (4 * L * 2 ^ N) ≤ 1 / (4 * (D : ℝ) * 2 ^ N) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    simp only [e]
    linarith
  have hsN : s ≤ N + 1 := by
    by_contra hcon
    have h1 : (2 : ℝ) ^ (N + 2) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (N + 2) * (1 / (4 * L * 2 ^ N)) = 1 / L := by
      rw [pow_add]; field_simp; ring
    have h3 : (2 : ℝ) ^ (N + 2) * (1 / (4 * L * 2 ^ N)) ≤ 2 ^ s * |e| :=
      mul_le_mul h1 helow (by positivity) (by positivity)
    linarith
  exact ⟨o, hodd, hoC, N + s + w, by omega, by omega, hocc⟩

/-- **All eight triples in one slope-two window, linear cap** (conditional on `ModularWalk`):
one odd `o < 3 · 2^10` and one start `n ∈ [N, 2N + 22]` carry every three-bit word in `o √2` at
an offset `i < 8` from `n`. -/
theorem sqrtTwo_linear_triples (hw : ModularWalk) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ 10 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 22 ∧
      ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
        ∃ i < 8, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) := by
  obtain ⟨o, hodd, hoC, n, hn1, hn2, hocc⟩ :=
    sqrtTwo_linear_window hw deBruijn3 (by decide) N
  have hlen : deBruijn3.length = 10 := rfl
  rw [hlen] at hoC hn2
  refine ⟨o, hodd, hoC, n, hn1, by omega, fun T hT hd => ?_⟩
  obtain ⟨i, hi, hf⟩ := deBruijn3_factor T hT hd
  rw [hlen] at hi
  exact ⟨i, by omega, occursAt_of_factor hocc hf⟩

/-- **All sixteen four-bit words in one slope-two window, linear cap** (conditional on
`ModularWalk`): one odd `o < 3 · 2^19` and one start `n ∈ [N, 2N + 40]` carry every four-bit word
in `o √2` at an offset `i < 16` from `n`. -/
theorem sqrtTwo_linear_quads (hw : ModularWalk) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ 19 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 40 ∧
      ∀ T : List ℕ, T.length = 4 → (∀ d ∈ T, d < 2) →
        ∃ i < 16, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) := by
  obtain ⟨o, hodd, hoC, n, hn1, hn2, hocc⟩ :=
    sqrtTwo_linear_window hw deBruijn4 (by decide) N
  have hlen : deBruijn4.length = 19 := rfl
  rw [hlen] at hoC hn2
  refine ⟨o, hodd, hoC, n, hn1, by omega, fun T hT hd => ?_⟩
  obtain ⟨i, hi, hf⟩ := deBruijn4_factor T hT hd
  rw [hlen] at hi
  exact ⟨i, by omega, occursAt_of_factor hocc hf⟩

/-! ### Unconditional versions -/

/-- `ModularWalk` holds: it is `DirichletLinearWalk.linear_walk`. -/
theorem modularWalk : ModularWalk := fun h J θ σ u L =>
  DirichletLinearWalk.linear_walk h J θ σ u L

/-- **One hit past any start, linear cap**: an odd multiplier `o < 3 · 2^|W|` puts `W` in `o x`
at some position `≥ N`. -/
theorem linear_hit' (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧ ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n :=
  linear_hit modularWalk W hW hx N

/-- **Linear-cap forcing**: one fixed odd `o < 3 · 2^|W|` carries `W` arbitrarily late in `o x`,
for every irrational `x`. -/
theorem linear_forcing' (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧ ∀ N, ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n :=
  linear_forcing modularWalk W hW hx

/-- **One hit in a slope-two window, linear cap**: for every binary word `W` and every start `N`,
an odd `o < 3 · 2^|W|` puts `W` in `o √2` at some position in `[N, 2N + 2|W| + 2]`. -/
theorem sqrtTwo_linear_window' (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ W.length ∧
      ∃ n, N ≤ n ∧ n ≤ 2 * N + 2 * W.length + 2 ∧
        OccursAt 2 ((o : ℝ) * Real.sqrt 2) W n :=
  sqrtTwo_linear_window modularWalk W hW N

/-- **All eight triples in one slope-two window, linear cap**: one odd `o < 3 · 2^10` and one
start `n ∈ [N, 2N + 22]` carry every three-bit word in `o √2` at an offset `i < 8` from `n`. -/
theorem sqrtTwo_linear_triples' (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ 10 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 22 ∧
      ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
        ∃ i < 8, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) :=
  sqrtTwo_linear_triples modularWalk N

/-- **All sixteen four-bit words in one slope-two window, linear cap**: one odd `o < 3 · 2^19`
and one start `n ∈ [N, 2N + 40]` carry every four-bit word in `o √2` at an offset `i < 16` from
`n`. -/
theorem sqrtTwo_linear_quads' (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o < 3 * 2 ^ 19 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 40 ∧
      ∀ T : List ℕ, T.length = 4 → (∀ d ∈ T, d < 2) →
        ∃ i < 16, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) :=
  sqrtTwo_linear_quads modularWalk N

end NormalNumbers.SqrtTwoRoutes.LinearCapWindow
