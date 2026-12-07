/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FoldTail
import NormalNumbers.BorelClass.MultiplierBlocks
import NormalNumbers.BorelClass.TopFloor

/-!
# Quantitative nondivergence for the golden-mean set, discrete form (lane E, lap 39)

See `FoldTail.lean`.

This file proves the node `FoldTail.FoldTail` by a two-level stopping-time argument in the
style of Kleinbock–Margulis, specialised to `ℤ³` with the functions `ψD` (dual vectors) and
`ψP` (primal vectors), on the free cells of a fine depth `N`.

**Plan.**
1. *Counting.*  `ext N r j` = free cells of depth `N` below the dyadic cell `(r, j)` (depth
   `N − r`); `fib (r + 1) ≤ #ext ≤ fib (r + 2)`.  A window of length `2ℓ` holds `≤ 2 fib (s+2)`
   free cells when `2ℓ 2^N < 2^s` (`NearZeroCount.card_free_le_of_diam`).
2. *Good functions* (`good_count`).  If the sublevel set `{ψ < ε}` lies in two windows of radius
   `ℓ` and points of `{ψ < ε}` and `{ψ ≥ ρ}` are `R` apart, then inside a cell whose parent
   carries a point with `ψ ≥ ρ` the sublevel holds `≲ (ℓ/R)^λ` of the free cells.  Duals and
   non-tangent primals have `ℓ/R ≲ ε/ρ`; tangent primals have their sublevel near `p/r`.
3. *Protection* (`protect`).  A dual `ν₀` and a primal `g₀`, both primitive and orthogonal, with
   `ε ≤ ψ < ρ` at `x`, leave no nonzero `ν` with `ψD x ν < ε` (`pair_le`, `cross_marked`).
4. *Stopping time* (`stop_count`).  Maximal marked dyadic cells are disjoint.
-/

namespace NormalNumbers.BorelClass.FoldQND

open NormalNumbers NormalNumbers.SqrtTwoRoutes NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.LatticeAssembly NormalNumbers.BorelClass.LatticeCap
open NormalNumbers.BorelClass.LatticeK NormalNumbers.BorelClass.FoldTail
open NormalNumbers.BorelClass.TopFloor NormalNumbers.BorelClass.MultiplierBlocks
open NormalNumbers.BorelClass.NearZeroCount
open Real

/-! ## Counting free cells -/

/-- `φ^k ≤ fib (k + 2)`. -/
theorem golden_pow_le_fib : ∀ k : ℕ, goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ)
  | 0 => by simp
  | 1 => by
      have := goldenRatio_lt_two
      norm_num [Nat.fib_add_two]
      linarith
  | k + 2 => by
      have h1 := golden_pow_le_fib k
      have h2 := golden_pow_le_fib (k + 1)
      have e : (Nat.fib (k + 2 + 2) : ℝ) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := by
        rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two]
        push_cast; ring_nf
      have h3 : goldenRatio ^ (k + 2) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by
        rw [show goldenRatio ^ (k + 2) = goldenRatio ^ k * goldenRatio ^ 2 by ring,
          goldenRatio_sq]; ring
      rw [e, h3]
      linarith

/-- The free cells of depth `N` below the dyadic cell `(r, j)` (of depth `N − r`). -/
def ext (N r j : ℕ) : Finset ℕ := (F N).filter fun k => k / 2 ^ r = j

theorem mem_ext {N r j k : ℕ} : k ∈ ext N r j ↔ k ∈ F N ∧ k / 2 ^ r = j := by
  simp [ext]

theorem ext_card_le (N r j : ℕ) : (ext N r j).card ≤ Nat.fib (r + 2) := card_F_top N r j

/-- A free dyadic cell `(r, j)` holds at least `fib (r + 1)` free cells of depth `N`. -/
theorem ext_card_ge {N r j : ℕ} (hr : r ≤ N) (hj : j ∈ F (N - r)) :
    Nat.fib (r + 1) ≤ (ext N r j).card := by
  rw [mem_F] at hj
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have : j ∈ ext N 0 j := by
      rw [mem_ext, mem_F]
      exact ⟨⟨by simpa using hj.1, hj.2⟩, by simp⟩
    simpa using Finset.card_pos.mpr ⟨j, this⟩
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [show t + 1 + 1 = t + 2 by ring, ← card_F_eq t]
    refine Finset.card_le_card_of_injOn (fun i => 2 ^ (t + 1) * j + i) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, mem_F] at hi
      rw [Finset.mem_coe, mem_ext, mem_F]
      have hi2 : i < 2 ^ (t + 1) := lt_of_lt_of_le hi.1 (Nat.pow_le_pow_right (by norm_num)
        (by omega))
      refine ⟨⟨?_, free_concat_top hj.2 hi.2 (by simpa using hi.1)⟩, ?_⟩
      · have h1 : j + 1 ≤ 2 ^ (N - (t + 1)) := hj.1
        have h2 : 2 ^ (t + 1) * 2 ^ (N - (t + 1)) = 2 ^ N := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ (t + 1) * j + i < 2 ^ (t + 1) * j + 2 ^ (t + 1) := by omega
          _ = 2 ^ (t + 1) * (j + 1) := by ring
          _ ≤ 2 ^ (t + 1) * 2 ^ (N - (t + 1)) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ N := h2
      · show (2 ^ (t + 1) * j + i) / 2 ^ (t + 1) = j
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi2, add_zero]
    · intro a _ b _ hab
      simpa using hab

/-- The cell `(r, j)` lies inside its parent `(r + 1, j / 2)`. -/
theorem ext_sub_parent (N r j : ℕ) : ext N r j ⊆ ext N (r + 1) (j / 2) := by
  intro k hk
  rw [mem_ext] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hk.2]

/-- The ancestor of a free cell is free. -/
theorem anc_mem_F {N r k : ℕ} (hk : k ∈ F N) (hr : r ≤ N) : k / 2 ^ r ∈ F (N - r) := by
  rw [mem_F] at hk ⊢
  refine ⟨?_, hk.2.div r⟩
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rw [show N - r + r = N by omega]; exact hk.1

/-- The centre of the cell `k` of depth `N`. -/
noncomputable def cen (N k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) / 2 ^ N

theorem cen_sub (N k k' : ℕ) : cen N k - cen N k' = ((k : ℝ) - k') / 2 ^ N := by
  unfold cen; ring

theorem cen_mem {N k : ℕ} (hk : k ∈ F N) : 0 ≤ cen N k ∧ cen N k ≤ 1 := by
  rw [mem_F] at hk
  have h1 : (k : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast hk.1
  unfold cen
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

/-- **A window holds few free cells.**  Free cells of depth `N` with centres within `ℓ` of `z`
number at most `2 fib (s + 2)` once `2 ℓ 2^N < 2^s`. -/
theorem window_card_le {N s : ℕ} {ℓ z : ℝ} (S : Finset ℕ) (hS : ∀ k ∈ S, k ∈ F N)
    (hz : ∀ k ∈ S, |cen N k - z| ≤ ℓ) (hs : 2 * ℓ * 2 ^ N < 2 ^ s) :
    S.card ≤ 2 * Nat.fib (s + 2) := by
  refine card_free_le_of_diam S s (fun x hx => (mem_F.mp (hS x hx)).2) ?_
  intro x hx y hy
  have h1 := hz x hx
  have h2 := hz y hy
  have h3 : |cen N x - cen N y| ≤ 2 * ℓ := by
    calc |cen N x - cen N y| = |(cen N x - z) - (cen N y - z)| := by ring_nf
      _ ≤ |cen N x - z| + |cen N y - z| := abs_sub _ _
      _ ≤ 2 * ℓ := by linarith
  rw [cen_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N),
    div_le_iff₀ (by positivity)] at h3
  have h4 : (x : ℝ) - y < 2 ^ s := by
    have := (abs_le.mp h3).2
    linarith [le_abs_self ((x : ℝ) - y)]
  have : (x : ℝ) < y + 2 ^ s := by linarith
  exact_mod_cast this


/-- `φ^r ≤ φ · fib (r + 1)`. -/
theorem golden_pow_le_fib_succ (r : ℕ) : goldenRatio ^ r ≤ goldenRatio * Nat.fib (r + 1) := by
  rcases r with _ | t
  · simp [one_lt_goldenRatio.le]
  · rw [pow_succ', show t + 1 + 1 = t + 2 by ring]
    exact mul_le_mul_of_nonneg_left (golden_pow_le_fib t) goldenRatio_pos.le

/-- **Counting a good sublevel set.**  Let `S` lie in the parent of the free dyadic cell `(r, j)`,
inside two windows of radius `ℓ` (with `ℓ ≥ 2^-N`), and let `R 2^N ≤ 2^(r+1)` (the parent spans
`R`).  Then `#S ≤ 8 φ (8ℓ/R)^λ #ext N r j`. -/
theorem good_count {N r j : ℕ} (hr : r ≤ N) (hj : j ∈ F (N - r)) {S : Finset ℕ}
    (hSF : ∀ k ∈ S, k ∈ F N) {ℓ R z₁ z₂ : ℝ} (hℓ : 1 ≤ ℓ * 2 ^ N) (hR : 0 < R)
    (hR2 : R * 2 ^ N ≤ 2 ^ (r + 1))
    (hz : ∀ k ∈ S, |cen N k - z₁| ≤ ℓ ∨ |cen N k - z₂| ≤ ℓ) :
    (S.card : ℝ) ≤ 8 * goldenRatio * (8 * ℓ / R) ^ lg * (ext N r j).card := by
  classical
  have hex : ∃ s : ℕ, 2 * ℓ * 2 ^ N < (2 : ℝ) ^ s := pow_unbounded_of_one_lt _ (by norm_num)
  set s := Nat.find hex with hsdef
  have hs : 2 * ℓ * 2 ^ N < (2 : ℝ) ^ s := Nat.find_spec hex
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hs
    linarith
  obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hst : (2 : ℝ) ^ t ≤ 2 * ℓ * 2 ^ N := by
    have := Nat.find_min hex (show t < s by omega)
    push Not at this
    exact this
  -- the two windows
  have hS1 : (S.filter fun k => |cen N k - z₁| ≤ ℓ).card ≤ 2 * Nat.fib (s + 2) :=
    window_card_le _ (fun k hk => hSF k (Finset.mem_filter.mp hk).1)
      (fun k hk => (Finset.mem_filter.mp hk).2) hs
  have hS2 : (S.filter fun k => ¬ |cen N k - z₁| ≤ ℓ).card ≤ 2 * Nat.fib (s + 2) := by
    refine window_card_le (z := z₂) _ (fun k hk => hSF k (Finset.mem_filter.mp hk).1) ?_ hs
    intro k hk
    rw [Finset.mem_filter] at hk
    exact (hz k hk.1).resolve_left hk.2
  have hcard : S.card ≤ 4 * Nat.fib (s + 2) := by
    rw [← Finset.card_filter_add_card_filter_not (fun k => |cen N k - z₁| ≤ ℓ)]
    omega
  have hfib := fib_le_two_golden s
  have hJ : (Nat.fib (r + 1) : ℝ) ≤ (ext N r j).card := by exact_mod_cast ext_card_ge hr hj
  have hgr := golden_pow_le_fib_succ r
  -- the ratio of scales
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hratio : (2 : ℝ) ^ s / 2 ^ r ≤ 8 * ℓ / R := by
    rw [div_le_div_iff₀ h2r hR]
    have e1 : (2 : ℝ) ^ s = 2 * 2 ^ t := by rw [ht, pow_succ]; ring
    have e2 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    rw [e2] at hR2
    have hN : (0 : ℝ) < 2 ^ N := by positivity
    have hℓ0 : 0 ≤ ℓ := by
      by_contra hneg; push Not at hneg; nlinarith
    nlinarith
  have hlg := lg_nonneg
  have hpow : goldenRatio ^ s = goldenRatio ^ r * ((2 : ℝ) ^ s / 2 ^ r) ^ lg := by
    rw [golden_pow_eq s, golden_pow_eq r, Real.div_rpow (by positivity) (by positivity)]
    field_simp
  have hmono : ((2 : ℝ) ^ s / 2 ^ r) ^ lg ≤ (8 * ℓ / R) ^ lg :=
    Real.rpow_le_rpow (by positivity) hratio hlg
  have hA : (0 : ℝ) ≤ ((2 : ℝ) ^ s / 2 ^ r) ^ lg := by positivity
  calc (S.card : ℝ) ≤ 4 * Nat.fib (s + 2) := by exact_mod_cast hcard
    _ ≤ 4 * (2 * goldenRatio ^ s) := by linarith
    _ = 8 * (goldenRatio ^ r * ((2 : ℝ) ^ s / 2 ^ r) ^ lg) := by rw [hpow]; ring
    _ ≤ 8 * ((goldenRatio * (ext N r j).card) * (8 * ℓ / R) ^ lg) := by
        gcongr
        · exact le_trans hgr (mul_le_mul_of_nonneg_left hJ goldenRatio_pos.le)
    _ = 8 * goldenRatio * (8 * ℓ / R) ^ lg * (ext N r j).card := by ring


/-! ## Vectors of `ℤ³`: dot products, primitive vectors, homogeneity -/

/-- The integer dot product. -/
def dot (u v : ℤ × ℤ × ℤ) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Integer multiple of a vector. -/
def smulV (m : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (m * v.1, m * v.2.1, m * v.2.2)

/-- A vector is primitive when some integer vector pairs with it to `1`. -/
def Prim (v : ℤ × ℤ × ℤ) : Prop := ∃ u, dot u v = 1

theorem Prim.ne_zero {v : ℤ × ℤ × ℤ} (h : Prim v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨u, hu⟩ := h
  simp [dot] at hu

/-- A vector parallel to a primitive vector is an integer multiple of it. -/
theorem eq_smul_of_cross {a b u : ℤ × ℤ × ℤ} (hu : dot u a = 1) (hc : cross a b = 0) :
    b = smulV (dot u b) a := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨u1, u2, u3⟩ := u
  simp only [cross, Prod.mk_eq_zero] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [dot] at hu ⊢
  simp only [smulV, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-b1) * hu + u3 * h2 - u2 * h3
  · linear_combination (-b2) * hu + u1 * h3 - u3 * h1
  · linear_combination (-b3) * hu + u2 * h1 - u1 * h2

/-- `g × (a × b) = a (g·b) − b (g·a)`: orthogonal to both, `g` is parallel to `a × b`. -/
theorem cross_cross_eq_zero {g a b : ℤ × ℤ × ℤ} (ha : dot g a = 0) (hb : dot g b = 0) :
    cross g (cross a b) = 0 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨g1, g2, g3⟩ := g
  simp only [dot] at ha hb
  simp only [cross, Prod.mk_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a1 * hb - b1 * ha
  · linear_combination a2 * hb - b2 * ha
  · linear_combination a3 * hb - b3 * ha

theorem dot_cross_left (a b : ℤ × ℤ × ℤ) : dot (cross a b) a = 0 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [dot, cross]; ring

theorem dot_comm (u v : ℤ × ℤ × ℤ) : dot u v = dot v u := by
  simp only [dot]; ring

theorem dot_smulV (u v : ℤ × ℤ × ℤ) (m : ℤ) : dot u (smulV m v) = m * dot u v := by
  simp only [dot, smulV]; ring

theorem smulV_eq_zero {m : ℤ} {v : ℤ × ℤ × ℤ} (h : smulV m v = 0) (hm : m ≠ 0) : v = 0 := by
  obtain ⟨v1, v2, v3⟩ := v
  simp only [smulV, Prod.mk_eq_zero, mul_eq_zero] at h
  simp only [Prod.mk_eq_zero]
  exact ⟨h.1.resolve_left hm, h.2.1.resolve_left hm, h.2.2.resolve_left hm⟩

/-- Every nonzero vector is a nonzero multiple of a primitive one (`gcd`, Bézout). -/
theorem exists_prim {v : ℤ × ℤ × ℤ} (hv : v ≠ 0) : ∃ m : ℤ, m ≠ 0 ∧ ∃ w, Prim w ∧ v = smulV m w := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨g, da, db, dc, x, y, z, hxyz⟩ : ∃ g : ℤ, g ∣ a ∧ g ∣ b ∧ g ∣ c ∧
      ∃ x y z : ℤ, g = a * x + b * y + c * z := by
    refine ⟨(Int.gcd (Int.gcd a b : ℤ) c : ℤ), (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _),
      (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _), Int.gcd_dvd_right _ _,
      Int.gcdA a b * Int.gcdA (Int.gcd a b : ℤ) c, Int.gcdB a b * Int.gcdA (Int.gcd a b : ℤ) c,
      Int.gcdB (Int.gcd a b : ℤ) c, ?_⟩
    rw [Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c, Int.gcd_eq_gcd_ab a b]; ring
  obtain ⟨a', ha'⟩ := da
  obtain ⟨b', hb'⟩ := db
  obtain ⟨c', hc'⟩ := dc
  have hg : g ≠ 0 := by
    intro h0
    apply hv
    rw [ha', hb', hc', h0]; simp
  refine ⟨g, hg, (a', b', c'), ⟨(x, y, z), ?_⟩, ?_⟩
  · simp only [dot]
    have : g * (x * a' + y * b' + z * c') = g * 1 := by
      rw [mul_one]
      conv_rhs => rw [hxyz]
      rw [ha', hb', hc']; ring
    exact mul_left_cancel₀ hg this
  · simp only [smulV]; rw [← ha', ← hb', ← hc']

/-! ## Homogeneity and nonnegativity of `ψD`, `ψP` -/

theorem psiD_nonneg (H x : ℝ) (ν : ℤ × ℤ × ℤ) (_hH : 0 < H) : 0 ≤ ψD H x ν := by
  unfold ψD
  exact le_trans (by positivity) (le_max_left _ _)

theorem psiP_nonneg (H x : ℝ) (g : ℤ × ℤ × ℤ) (_hH : 0 < H) : 0 ≤ ψP H x g := by
  unfold ψP
  exact le_trans (by positivity) (le_max_left _ _)

theorem psiD_smul (H x : ℝ) (m : ℤ) (ν : ℤ × ℤ × ℤ) (hH : 0 < H) :
    ψD H x (smulV m ν) = |(m : ℝ)| * ψD H x ν := by
  unfold ψD smulV
  simp only
  push_cast
  have e1 : H * |(m : ℝ) * ν.1 - m * ν.2.2 * x ^ 2| = |(m : ℝ)| * (H * |(ν.1 : ℝ) - ν.2.2 * x ^ 2|) := by
    rw [show (m : ℝ) * ν.1 - m * ν.2.2 * x ^ 2 = m * (ν.1 - ν.2.2 * x ^ 2) by ring, abs_mul]; ring
  have e2 : H * |(m : ℝ) * ν.2.1 - m * ν.2.2 * x| = |(m : ℝ)| * (H * |(ν.2.1 : ℝ) - ν.2.2 * x|) := by
    rw [show (m : ℝ) * ν.2.1 - m * ν.2.2 * x = m * (ν.2.1 - ν.2.2 * x) by ring, abs_mul]; ring
  have e3 : |(m : ℝ) * ν.2.2| / H ^ 2 = |(m : ℝ)| * (|(ν.2.2 : ℝ)| / H ^ 2) := by
    rw [abs_mul]; ring
  rw [e1, e2, e3, mul_max_of_nonneg _ _ (abs_nonneg _), mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem psiP_smul (H x : ℝ) (m : ℤ) (g : ℤ × ℤ × ℤ) (hH : 0 < H) :
    ψP H x (smulV m g) = |(m : ℝ)| * ψP H x g := by
  unfold ψP smulV
  simp only
  push_cast
  have e1 : |(m : ℝ) * g.1| / H = |(m : ℝ)| * (|(g.1 : ℝ)| / H) := by rw [abs_mul]; ring
  have e2 : |(m : ℝ) * g.2.1| / H = |(m : ℝ)| * (|(g.2.1 : ℝ)| / H) := by rw [abs_mul]; ring
  have e3 : H ^ 2 * |(m : ℝ) * g.1 * x ^ 2 + m * g.2.1 * x + m * g.2.2| =
      |(m : ℝ)| * (H ^ 2 * |(g.1 : ℝ) * x ^ 2 + g.2.1 * x + g.2.2|) := by
    rw [show (m : ℝ) * g.1 * x ^ 2 + m * g.2.1 * x + m * g.2.2 =
      m * (g.1 * x ^ 2 + g.2.1 * x + g.2.2) by ring, abs_mul]; ring
  rw [e1, e2, e3, mul_max_of_nonneg _ _ (abs_nonneg _), mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem one_le_abs_int {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hm

/-! ## Protection: a marked orthogonal flag leaves no short dual vector -/

/-- **Protection.**  Let `ν₀` (dual) and `g₀` (primal) be primitive and orthogonal, with
`ε ≤ ψD x ν₀ < ρ` and `ε ≤ ψP x g₀ < ρ`, `ε ≤ ρ ≤ 1/4`.  Then no nonzero `ν` has `ψD x ν < ε`.
(If `ν · g₀ ≠ 0`, `pair_le` gives `1 ≤ 3 ε ρ`; if `ν ∥ ν₀`, homogeneity gives `ψD ν ≥ ψD ν₀`;
otherwise `ν₀ × ν` is a nonzero multiple of `g₀` and `cross_marked` gives `ψP g₀ ≤ 2 ρ ε`.) -/
theorem protect {H x ε ρ : ℝ} (hH : 0 < H) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1 / 4)
    {ν₀ g₀ ν : ℤ × ℤ × ℤ} (hν₀ : Prim ν₀) (hg₀ : Prim g₀) (horth : dot g₀ ν₀ = 0)
    (h1 : ε ≤ ψD H x ν₀) (h2 : ψD H x ν₀ < ρ) (h3 : ε ≤ ψP H x g₀) (h4 : ψP H x g₀ < ρ)
    (hν : ν ≠ 0) (h5 : ψD H x ν < ε) : False := by
  have hD0 := psiD_nonneg H x ν hH
  by_cases hdot : dot g₀ ν = 0
  · obtain ⟨u, hu⟩ := hν₀
    by_cases hc : cross ν₀ ν = 0
    · -- `ν` is a multiple of `ν₀`
      have e := eq_smul_of_cross hu hc
      have hm : dot u ν ≠ 0 := by
        intro h0; rw [h0] at e; apply hν; rw [e]; simp [smulV]
      have := psiD_smul H x (dot u ν) ν₀ hH
      rw [← e] at this
      have h6 := one_le_abs_int hm
      have h7 : ψD H x ν₀ ≤ ψD H x ν := by
        rw [this]; nlinarith [psiD_nonneg H x ν₀ hH]
      linarith
    · -- `ν₀ × ν` is a nonzero multiple of `g₀`
      obtain ⟨v, hv⟩ := hg₀
      have hcc : cross g₀ (cross ν₀ ν) = 0 := cross_cross_eq_zero horth hdot
      have e := eq_smul_of_cross hv hcc
      have hm : dot v (cross ν₀ ν) ≠ 0 := by
        intro h0; rw [h0] at e; apply hc; rw [e]; simp [smulV]
      have h8 := psiP_smul H x (dot v (cross ν₀ ν)) g₀ hH
      rw [← e] at h8
      have h9 := cross_marked hH x ν₀ ν
      have h6 := one_le_abs_int hm
      have h10 : ψP H x g₀ ≤ ψP H x (cross ν₀ ν) := by
        rw [h8]; nlinarith [psiP_nonneg H x g₀ hH]
      have h11 : ψD H x ν₀ * ψD H x ν ≤ ρ * ε := by
        apply mul_le_mul h2.le h5.le hD0 (by linarith)
      have : ρ * ε ≤ ε / 4 := by nlinarith
      linarith
  · -- `ν · g₀` is a nonzero integer
    have h6 := pair_le hH x ν g₀
    have h7 : (1 : ℝ) ≤ |((g₀.1 * ν.1 + g₀.2.1 * ν.2.1 + g₀.2.2 * ν.2.2 : ℤ) : ℝ)| :=
      one_le_abs_int hdot
    have h8 : ψD H x ν * ψP H x g₀ ≤ ε * ρ :=
      mul_le_mul h5.le h4.le (psiP_nonneg H x g₀ hH) (by linarith)
    have : ε * ρ ≤ 1 / 16 := by nlinarith
    linarith

/-! ## Good-ness of the functions `ψD`, `ψP` -/

/-- `x` is within `1/(H r)` of a fraction `p/r` with `r² ≤ H`: where tangent primal vectors
`(r x − p)²` can be marked. -/
def NearTan (H x : ℝ) : Prop :=
  ∃ r : ℕ, ∃ p : ℤ, 0 < r ∧ (r : ℝ) ^ 2 ≤ H ∧ |x - p / r| < 1 / (H * r)

/-- **Good-ness** of `f` at the levels `ε < ρ` (resolution `ε/(4H³)`): either its `ε`-sublevel on
`[0,1]` lies near tangent points, or it lies in two windows of radius `ℓ ≥ ε/(4H³)`, and points of
the `ε`-sublevel and of the `ρ`-superlevel are `R ≥ ρℓ/(8ε)` apart. -/
def GoodFn (H ε ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ 1 → f x < ε → NearTan H x) ∨
  ∃ z₁ z₂ ℓ R : ℝ, ε / (4 * H ^ 3) ≤ ℓ ∧ 0 < R ∧ ℓ ≤ 8 * ε / ρ * R ∧
    (∀ x, 0 ≤ x → x ≤ 1 → f x < ε → |x - z₁| ≤ ℓ ∨ |x - z₂| ≤ ℓ) ∧
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → f x < ε → ρ ≤ f y → R ≤ |x - y|)

theorem max3_le_add {a b c a' b' c' t : ℝ} (ha : a' ≤ a + t) (hb : b' ≤ b + t) (hc : c' ≤ c + t) :
    max a' (max b' c') ≤ max a (max b c) + t := by
  refine max_le (ha.trans ?_) (max_le (hb.trans ?_) (hc.trans ?_))
  · linarith [le_max_left a (max b c)]
  · linarith [le_max_left b c, le_max_right a (max b c)]
  · linarith [le_max_right b c, le_max_right a (max b c)]

theorem third_of_max3 {A B C ρ : ℝ} (h : ρ ≤ max A (max B C)) (hA : A < ρ) (hB : B < ρ) :
    ρ ≤ C := by
  rcases le_max_iff.mp h with h | h
  · linarith
  rcases le_max_iff.mp h with h | h
  · linarith
  · exact h

/-- The dual functions are Lipschitz with constant `2 H |q|` on `[0,1]`. -/
theorem psiD_lip {H x y : ℝ} (hH : 0 < H) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ν : ℤ × ℤ × ℤ) : ψD H y ν ≤ ψD H x ν + 2 * H * |(ν.2.2 : ℝ)| * |x - y| := by
  unfold ψD
  have hq := abs_nonneg (ν.2.2 : ℝ)
  have hxy := abs_nonneg (x - y)
  apply max3_le_add
  · have e : (ν.1 : ℝ) - ν.2.2 * y ^ 2 = (ν.1 - ν.2.2 * x ^ 2) + ν.2.2 * ((x - y) * (x + y)) := by
      ring
    rw [e]
    have h1 := abs_add_le ((ν.1 : ℝ) - ν.2.2 * x ^ 2) (ν.2.2 * ((x - y) * (x + y)))
    have h2 : |(ν.2.2 : ℝ) * ((x - y) * (x + y))| ≤ |(ν.2.2 : ℝ)| * |x - y| * 2 := by
      rw [abs_mul, abs_mul, mul_assoc]
      have : |x + y| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      gcongr
    have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (le_refl _) h2)) hH.le
    linarith
  · have e : (ν.2.1 : ℝ) - ν.2.2 * y = (ν.2.1 - ν.2.2 * x) + ν.2.2 * (x - y) := by ring
    rw [e]
    have h1 := abs_add_le ((ν.2.1 : ℝ) - ν.2.2 * x) (ν.2.2 * (x - y))
    rw [abs_mul] at h1
    have := mul_le_mul_of_nonneg_left h1 hH.le
    have : 0 ≤ H * |(ν.2.2 : ℝ)| * |x - y| := by positivity
    linarith
  · have : 0 ≤ 2 * H * |(ν.2.2 : ℝ)| * |x - y| := by positivity
    linarith

/-- **Dual vectors are good** (exponent `λ`): `{ψD < ε}` is the window `|x − p₂/q| < ε/(H|q|)`. -/
theorem good_dual {H ε ρ : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1)
    {ν : ℤ × ℤ × ℤ} (hν : ν ≠ 0) : GoodFn H ε ρ (fun x => ψD H x ν) := by
  obtain ⟨p₁, p₂, q⟩ := ν
  have hH0 : 0 < H := by linarith
  by_cases hq : q = 0
  · left
    intro x _ _ hx
    exfalso
    subst hq
    have hp : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
      by_contra h; push Not at h; apply hν; rw [h.1, h.2]; rfl
    simp only [ψD, Int.cast_zero, zero_mul, sub_zero] at hx
    rcases hp with hp | hp
    · have := one_le_abs_int hp
      have := lt_of_le_of_lt (le_max_left _ _) hx
      nlinarith
    · have := one_le_abs_int hp
      have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
      nlinarith
  by_cases hq2 : H ^ 2 < |(q : ℝ)|
  · left
    intro x _ _ hx
    exfalso
    simp only [ψD] at hx
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  push Not at hq2
  have hqa : 0 < |(q : ℝ)| := by
    have := one_le_abs_int hq; linarith
  have hρ0 : 0 < ρ := by linarith
  right
  refine ⟨p₂ / q, p₂ / q, ε / (H * |(q : ℝ)|), ρ / (4 * (H * |(q : ℝ)|)), ?_, by positivity, ?_,
    ?_, ?_⟩
  · apply div_le_div_of_nonneg_left hε.le (by positivity)
    nlinarith
  · rw [show 8 * ε / ρ * (ρ / (4 * (H * |(q : ℝ)|))) = 2 * (ε / (H * |(q : ℝ)|)) by
      field_simp; ring]
    have : 0 ≤ ε / (H * |(q : ℝ)|) := by positivity
    linarith
  · intro x _ _ hx
    left
    simp only [ψD] at hx
    have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have e : x - p₂ / q = -((p₂ - q * x) / q) := by field_simp; ring
    rw [e, abs_neg, abs_div, div_le_div_iff₀ hqa (by positivity)]
    have := mul_le_mul_of_nonneg_right h1.le hqa.le
    have e2 : |(p₂ : ℝ) - q * x| * (H * |(q : ℝ)|) = H * |(p₂ : ℝ) - q * x| * |(q : ℝ)| := by ring
    rw [e2]; exact this
  · intro x y hx0 hx1 hy0 hy1 hx hy
    have hl := psiD_lip hH0 hx0 hx1 hy0 hy1 (p₁, p₂, q)
    simp only at hl hx hy
    have h2 : ρ - ε ≤ 2 * H * |(q : ℝ)| * |x - y| := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The quadratic over its real roots. -/
theorem quad_factor {a b c sd : ℝ} (ha : a ≠ 0) (hsd : sd ^ 2 = b ^ 2 - 4 * a * c) (x : ℝ) :
    a * x ^ 2 + b * x + c = a * (x - (-b + sd) / (2 * a)) * (x - (-b - sd) / (2 * a)) := by
  have e : a * (x - (-b + sd) / (2 * a)) * (x - (-b - sd) / (2 * a)) =
      ((2 * a * x + b) ^ 2 - sd ^ 2) / (4 * a) := by
    field_simp; ring
  rw [e, hsd]; field_simp; ring

/-- Near a root, a non-tangent quadratic is linear: its sublevel set is a short window. -/
theorem quad_window {a u v sd H ε x : ℝ} (hH : 0 < H) (ha : 0 < |a|) (hsd0 : 0 < sd)
    (huv : |u - v| = sd / |a|) (hx : H ^ 2 * (|a| * |x - u| * |x - v|) < ε)
    (hle : |x - u| ≤ |x - v|) : |x - u| ≤ 2 * ε / (H ^ 2 * sd) := by
  have h1 : |u - v| ≤ |x - u| + |x - v| := by
    calc |u - v| = |(x - v) - (x - u)| := by ring_nf
      _ ≤ |x - v| + |x - u| := abs_sub _ _
      _ = |x - u| + |x - v| := by ring
  have h2 : sd / |a| ≤ 2 * |x - v| := by rw [← huv]; linarith
  have h3 : sd ≤ 2 * (|a| * |x - v|) := by
    rw [div_le_iff₀ ha] at h2; linarith
  rw [le_div_iff₀ (by positivity)]
  have h4 : |x - u| * sd ≤ |x - u| * (2 * (|a| * |x - v|)) :=
    mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h5 : H ^ 2 * (|x - u| * sd) ≤ H ^ 2 * (|x - u| * (2 * (|a| * |x - v|))) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have e : H ^ 2 * (|x - u| * (2 * (|a| * |x - v|))) = 2 * (H ^ 2 * (|a| * |x - u| * |x - v|)) := by
    ring
  nlinarith

/-- Points of the `ε`-sublevel and the `ρ`-superlevel of a non-tangent quadratic are
`ρ/(4 H² √d)` apart. -/
theorem quad_sep {a u v sd H ε ρ x y : ℝ} (hH : 1 ≤ H) (ha : 0 < |a|) (haH : |a| ≤ H ^ 2)
    (hd : 1 ≤ sd ^ 2) (hsd0 : 0 < sd) (huv : |u - v| = sd / |a|) (hε : 0 < ε)
    (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1) (hx : |x - u| ≤ 2 * ε / (H ^ 2 * sd))
    (hy : ρ ≤ H ^ 2 * (|a| * |y - u| * |y - v|)) : ρ / (4 * (H ^ 2 * sd)) ≤ |x - y| := by
  by_contra hcon
  push Not at hcon
  have hH0 : 0 < H := by linarith
  set m := ρ / 4 + 2 * ε with hm
  set w := m / (H ^ 2 * sd) with hw
  have hHs : 0 < H ^ 2 * sd := by positivity
  have hyu : |y - u| < w := by
    have : |y - u| ≤ |x - y| + |x - u| := by
      calc |y - u| = |(x - u) - (x - y)| := by ring_nf
        _ ≤ |x - u| + |x - y| := abs_sub _ _
        _ = |x - y| + |x - u| := by ring
    have e : w = ρ / (4 * (H ^ 2 * sd)) + 2 * ε / (H ^ 2 * sd) := by
      rw [hw, hm]; ring
    linarith
  have hyv : |y - v| < w + sd / |a| := by
    have : |y - v| ≤ |y - u| + |u - v| := by
      calc |y - v| = |(y - u) + (u - v)| := by ring_nf
        _ ≤ |y - u| + |u - v| := abs_add_le _ _
    linarith
  have hm0' : 0 ≤ m := by rw [hm]; linarith
  have hw0 : 0 ≤ w := by rw [hw]; exact div_nonneg hm0' hHs.le
  have h1 : |y - u| * |y - v| < w * (w + sd / |a|) :=
    mul_lt_mul'' hyu hyv (abs_nonneg _) (abs_nonneg _)
  have h2 : H ^ 2 * (|a| * |y - u| * |y - v|) < H ^ 2 * (|a| * (w * (w + sd / |a|))) := by
    rw [mul_assoc |a|]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 ha) (by positivity)
  have h3 : H ^ 2 * (|a| * (w * (w + sd / |a|))) = m ^ 2 * |a| / (H ^ 2 * sd ^ 2) + m := by
    rw [hw]; field_simp
  have h4 : m ^ 2 * |a| / (H ^ 2 * sd ^ 2) ≤ m ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : |a| ≤ H ^ 2 * sd ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hm1 : m ≤ 1 := by rw [hm]; linarith
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have h5 : m ^ 2 ≤ m := by nlinarith
  have : 2 * m ≤ ρ := by rw [hm]; linarith
  linarith

/-- **Tangent primal vectors** `b² = 4ac`: the `ε`-sublevel lies near `p/r = −b/(2a)`, with
`r² ∣ a`. -/
theorem tangent_near {a b c : ℤ} (ha : a ≠ 0) (hd : b ^ 2 - 4 * a * c = 0) {H ε x : ℝ}
    (hH : 0 < H) (hε1 : ε ≤ 1) (haH : |(a : ℝ)| < ε * H)
    (hx : H ^ 2 * |(a : ℝ) * x ^ 2 + b * x + c| < ε) : NearTan H x := by
  set qq : ℚ := -b / (2 * a) with hqqdef
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hdR : (b : ℝ) ^ 2 = 4 * a * c := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) = 0 := by rw [hd]; simp
    push_cast at this; linarith
  have hdQ : (b : ℚ) ^ 2 = 4 * a * c := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℚ) = 0 := by rw [hd]; simp
    push_cast at this; linarith
  have hqqR : (qq : ℝ) = -b / (2 * a) := by rw [hqqdef]; push_cast; ring
  have hcR : (c : ℝ) = b ^ 2 / (4 * a) := by
    field_simp; linarith [hdR]
  have hfac : (a : ℝ) * x ^ 2 + b * x + c = a * (x - qq) ^ 2 := by
    rw [hqqR, hcR]; field_simp; ring
  have hrat : (a : ℚ) * qq ^ 2 = c := by
    rw [hqqdef]; field_simp; linear_combination hdQ
  set r := qq.den with hr
  set p := qq.num with hp
  have hr0 : 0 < r := qq.den_pos
  have hqq' : (qq : ℝ) = p / r := by rw [Rat.cast_def]
  have hint : a * p ^ 2 = c * (r : ℤ) ^ 2 := by
    have e : qq = (p : ℚ) / r := (Rat.num_div_den qq).symm
    rw [e] at hrat
    have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp at hrat
    have h : ((a * p ^ 2 : ℤ) : ℚ) = ((c * (r : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; linarith [hrat]
    exact_mod_cast h
  have hcop : IsCoprime ((r : ℤ) ^ 2) (p ^ 2) := by
    have h1 : IsCoprime p (r : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := qq.reduced
      simpa [Int.gcd] using this
    exact (h1.pow).symm
  have hdvd : (r : ℤ) ^ 2 ∣ a := hcop.dvd_of_dvd_mul_right ⟨c, by rw [hint]; ring⟩
  have hra : (r : ℝ) ^ 2 ≤ |(a : ℝ)| := by
    have h1 : (r : ℤ) ^ 2 ≤ |a| := Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ _).mpr hdvd)
    have h2 : (((r : ℤ) ^ 2 : ℤ) : ℝ) ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨r, p, hr0, ?_, ?_⟩
  · nlinarith
  · rw [← hqq']
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg (x - qq))] at hx
    have h1 : H ^ 2 * ((r : ℝ) ^ 2 * (x - qq) ^ 2) ≤ H ^ 2 * (|(a : ℝ)| * (x - qq) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hra (sq_nonneg _)) (by positivity)
    have h2 : (H * r * |x - qq|) ^ 2 < 1 := by
      have e : (H * r * |x - qq|) ^ 2 = H ^ 2 * ((r : ℝ) ^ 2 * (x - qq) ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [e]; linarith
    have h3 : H * r * |x - qq| < 1 := by
      have h0 : 0 ≤ H * r * |x - qq| := by positivity
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith [h3, show |x - qq| * (H * r) = H * r * |x - qq| by ring]

/-- Linear primal vectors `b x + c` are good: one window of radius `ε/(H²|b|)`. -/
theorem good_primal_lin {H ε ρ : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1)
    {b c : ℤ} (hb : b ≠ 0) (hb' : |(b : ℝ)| < ε * H) :
    GoodFn H ε ρ (fun x => ψP H x (0, b, c)) := by
  have hH0 : 0 < H := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hbabs : 1 ≤ |(b : ℝ)| := one_le_abs_int hb
  have hb0 : 0 < |(b : ℝ)| := by linarith
  have hbH : |(b : ℝ)| ≤ H := by nlinarith
  right
  refine ⟨-c / b, -c / b, ε / (H ^ 2 * |(b : ℝ)|), ρ / (2 * (H ^ 2 * |(b : ℝ)|)), ?_,
    by positivity, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left hε.le (by positivity)
    have : H ^ 2 * |(b : ℝ)| ≤ H ^ 2 * H := mul_le_mul_of_nonneg_left hbH (by positivity)
    nlinarith
  · rw [show 8 * ε / ρ * (ρ / (2 * (H ^ 2 * |(b : ℝ)|))) = 4 * (ε / (H ^ 2 * |(b : ℝ)|)) by
      field_simp; ring]
    have : 0 ≤ ε / (H ^ 2 * |(b : ℝ)|) := by positivity
    linarith
  · intro x _ _ hx
    left
    simp only [ψP, Int.cast_zero, zero_mul, zero_add] at hx
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have e : x - -c / b = (b * x + c) / b := by field_simp; ring
    rw [e, abs_div, div_le_div_iff₀ hb0 (by positivity)]
    have := mul_le_mul_of_nonneg_right h1.le hb0.le
    have e2 : |(b : ℝ) * x + c| * (H ^ 2 * |(b : ℝ)|) = H ^ 2 * |(b : ℝ) * x + c| * |(b : ℝ)| := by
      ring
    rw [e2]; exact this
  · intro x y _ _ _ _ hx hy
    simp only [ψP, Int.cast_zero, zero_mul, zero_add, abs_zero, zero_div] at hx hy
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hbH' : |(b : ℝ)| / H < ρ := by
      rw [div_lt_iff₀ hH0]; nlinarith
    have h2 := third_of_max3 hy hρ0 hbH'
    have h3 : |(b : ℝ) * y + c| ≤ |(b : ℝ) * x + c| + |(b : ℝ)| * |x - y| := by
      have e : (b : ℝ) * y + c = (b * x + c) + b * (y - x) := by ring
      rw [e]
      calc |(b : ℝ) * x + c + b * (y - x)| ≤ |(b : ℝ) * x + c| + |(b : ℝ) * (y - x)| :=
            abs_add_le _ _
        _ = |(b : ℝ) * x + c| + |(b : ℝ)| * |x - y| := by rw [abs_mul, abs_sub_comm y x]
    have h4 : H ^ 2 * |(b : ℝ) * y + c| ≤ H ^ 2 * |(b : ℝ) * x + c| + H ^ 2 * (|(b : ℝ)| * |x - y|) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ H ^ 2)
      linarith
    have h5 : ρ - ε ≤ H ^ 2 * (|(b : ℝ)| * |x - y|) := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- A primal vector below `ε` somewhere on `[0,1]` has `|c| ≤ 3H`. -/
theorem c_bound {H ε x0 : ℝ} {a b c : ℤ} (hH : 1 ≤ H) (hε1 : ε ≤ 1) (h00 : 0 ≤ x0) (h01 : x0 ≤ 1)
    (ha' : |(a : ℝ)| < ε * H) (hb' : |(b : ℝ)| < ε * H)
    (hC : H ^ 2 * |(a : ℝ) * x0 ^ 2 + b * x0 + c| < ε) : |(c : ℝ)| ≤ 3 * H := by
  have hεH : ε * H ≤ H := by nlinarith
  have e : (c : ℝ) = ((a : ℝ) * x0 ^ 2 + b * x0 + c) - a * x0 ^ 2 - b * x0 := by ring
  have h1 : |(a : ℝ) * x0 ^ 2 + b * x0 + c| ≤ 1 := by
    have : |(a : ℝ) * x0 ^ 2 + b * x0 + c| ≤ H ^ 2 * |(a : ℝ) * x0 ^ 2 + b * x0 + c| := by
      have := abs_nonneg ((a : ℝ) * x0 ^ 2 + b * x0 + c)
      have : 1 ≤ H ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : |(a : ℝ) * x0 ^ 2| ≤ |(a : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x0)]
    have : x0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg (a : ℝ)]
  have h3 : |(b : ℝ) * x0| ≤ |(b : ℝ)| := by
    rw [abs_mul, abs_of_nonneg h00]
    nlinarith [abs_nonneg (b : ℝ)]
  rw [e]
  have i1 := abs_sub (((a : ℝ) * x0 ^ 2 + b * x0 + c) - a * x0 ^ 2) ((b : ℝ) * x0)
  have i2 := abs_sub ((a : ℝ) * x0 ^ 2 + b * x0 + c) ((a : ℝ) * x0 ^ 2)
  linarith

/-- Non-tangent quadratic primal vectors (`b² − 4ac ≥ 1`) are good: two windows of radius
`2ε/(H²√d)`. -/
theorem good_primal_two {H ε ρ : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1)
    {a b c : ℤ} (ha : a ≠ 0) (ha' : |(a : ℝ)| < ε * H) (hb' : |(b : ℝ)| < ε * H)
    (hc : |(c : ℝ)| ≤ 3 * H) (hd : 0 < b ^ 2 - 4 * a * c) :
    GoodFn H ε ρ (fun x => ψP H x (a, b, c)) := by
  have hH0 : 0 < H := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hεH : ε * H ≤ H := by nlinarith
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have haabs : 0 < |(a : ℝ)| := abs_pos.mpr haR
  set d : ℤ := b ^ 2 - 4 * a * c with hddef
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set sd := Real.sqrt d with hsddef
  have hsd2 : sd ^ 2 = (b : ℝ) ^ 2 - 4 * a * c := by
    rw [hsddef, Real.sq_sqrt (by linarith), hddef]; push_cast; ring
  have hsd0 : 0 < sd := Real.sqrt_pos.mpr (by linarith)
  have hsd1 : 1 ≤ sd ^ 2 := by rw [hsddef, Real.sq_sqrt (by linarith)]; exact hdR
  set y₁ := (-(b : ℝ) + sd) / (2 * a)
  set y₂ := (-(b : ℝ) - sd) / (2 * a)
  have hfac := quad_factor haR hsd2
  have hy12 : |y₁ - y₂| = sd / |(a : ℝ)| := by
    have : y₁ - y₂ = sd / a := by simp only [y₁, y₂]; field_simp; ring
    rw [this, abs_div, abs_of_pos hsd0]
  have hy21 : |y₂ - y₁| = sd / |(a : ℝ)| := by rw [abs_sub_comm]; exact hy12
  have hsd8 : sd ≤ 8 * H := by
    have h1 : sd ^ 2 ≤ 64 * H ^ 2 := by
      rw [hsd2]
      have h4 : -(4 * (a : ℝ) * c) ≤ 4 * (|(a : ℝ)| * |(c : ℝ)|) := by
        rw [← abs_mul]
        have := neg_abs_le ((a : ℝ) * c)
        linarith
      have h5 : |(a : ℝ)| * |(c : ℝ)| ≤ H * (3 * H) :=
        mul_le_mul (by linarith) hc (abs_nonneg _) (by linarith)
      have h6 : (b : ℝ) ^ 2 ≤ H ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      linarith
    nlinarith
  have hwin : ∀ x, ψP H x (a, b, c) < ε →
      |x - y₁| ≤ 2 * ε / (H ^ 2 * sd) ∨ |x - y₂| ≤ 2 * ε / (H ^ 2 * sd) := by
    intro x hx
    simp only [ψP] at hx
    have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    rw [hfac x, abs_mul, abs_mul] at h1
    rcases le_total |x - y₁| |x - y₂| with h | h
    · exact Or.inl (quad_window hH0 haabs hsd0 hy12 h1 h)
    · have h1' : H ^ 2 * (|(a : ℝ)| * |x - y₂| * |x - y₁|) < ε := by linarith
      exact Or.inr (quad_window hH0 haabs hsd0 hy21 h1' h)
  right
  refine ⟨y₁, y₂, 2 * ε / (H ^ 2 * sd), ρ / (4 * (H ^ 2 * sd)), ?_, by positivity, ?_,
    fun x _ _ hx => hwin x hx, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ε * (H ^ 2 * sd) ≤ ε * (H ^ 2 * (8 * H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsd8 (by positivity)) hε.le
    nlinarith
  · rw [show 8 * ε / ρ * (ρ / (4 * (H ^ 2 * sd))) = 2 * ε / (H ^ 2 * sd) by
      field_simp; ring]
  · intro x y _ _ _ _ hx hy
    simp only at hx hy
    have hw := hwin x hx
    simp only [ψP] at hy
    have hA : |(a : ℝ)| / H < ρ := by rw [div_lt_iff₀ hH0]; nlinarith
    have hB : |(b : ℝ)| / H < ρ := by rw [div_lt_iff₀ hH0]; nlinarith
    have h2 := third_of_max3 hy hA hB
    rw [hfac y, abs_mul, abs_mul] at h2
    have haH : |(a : ℝ)| ≤ H ^ 2 := by nlinarith
    rcases hw with h | h
    · exact quad_sep hH haabs haH hsd1 hsd0 hy12 hε hερ hρ h h2
    · have h2' : ρ ≤ H ^ 2 * (|(a : ℝ)| * |y - y₂| * |y - y₁|) := by linarith
      exact quad_sep hH haabs haH hsd1 hsd0 hy21 hε hερ hρ h h2'

/-- **Primal vectors are good** off the tangent points (exponent `λ`): linear ones and
non-tangent quadratics (`b² − 4ac > 0`) have a sublevel window around each root;
`b² − 4ac < 0` is never below `ε`; tangent ones (`b² = 4ac`) are below `ε` only near `p/r`. -/
theorem good_primal {H ε ρ : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1)
    {g : ℤ × ℤ × ℤ} (hg : g ≠ 0) : GoodFn H ε ρ (fun x => ψP H x g) := by
  obtain ⟨a, b, c⟩ := g
  have hH0 : 0 < H := by linarith
  by_cases hsub : ∃ x0, 0 ≤ x0 ∧ x0 ≤ 1 ∧ ψP H x0 (a, b, c) < ε
  swap
  · left
    intro x hx0 hx1 hx
    exact absurd ⟨x, hx0, hx1, hx⟩ hsub
  obtain ⟨x0, h00, h01, hx0⟩ := hsub
  simp only [ψP] at hx0
  have hA : |(a : ℝ)| / H < ε := lt_of_le_of_lt (le_max_left _ _) hx0
  have hB : |(b : ℝ)| / H < ε :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx0
  have hC : H ^ 2 * |(a : ℝ) * x0 ^ 2 + b * x0 + c| < ε :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx0
  have ha' : |(a : ℝ)| < ε * H := by rwa [div_lt_iff₀ hH0] at hA
  have hb' : |(b : ℝ)| < ε * H := by rwa [div_lt_iff₀ hH0] at hB
  have hε1 : ε ≤ 1 / 8 := by linarith
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · exfalso
      subst hb
      have hc : c ≠ 0 := by
        intro h0; apply hg; rw [h0]; rfl
      have := one_le_abs_int hc
      simp only [Int.cast_zero, zero_mul, zero_add] at hC
      have : 1 ≤ H ^ 2 := by nlinarith
      nlinarith
    · exact good_primal_lin hH hε hερ hρ hb hb'
  · rcases lt_trichotomy (b ^ 2 - 4 * a * c) 0 with hd | hd | hd
    · -- no real roots: never below `ε`
      exfalso
      have hd1 : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) ≤ -1 := by
        have : b ^ 2 - 4 * a * c ≤ -1 := by omega
        exact_mod_cast this
      push_cast at hd1
      have h1 : 1 ≤ 4 * |(a : ℝ)| * |(a : ℝ) * x0 ^ 2 + b * x0 + c| := by
        have : 1 ≤ 4 * (a : ℝ) * ((a : ℝ) * x0 ^ 2 + b * x0 + c) := by
          nlinarith [sq_nonneg (2 * (a : ℝ) * x0 + b)]
        calc (1 : ℝ) ≤ 4 * (a : ℝ) * ((a : ℝ) * x0 ^ 2 + b * x0 + c) := this
          _ ≤ |4 * (a : ℝ) * ((a : ℝ) * x0 ^ 2 + b * x0 + c)| := le_abs_self _
          _ = 4 * |(a : ℝ)| * |(a : ℝ) * x0 ^ 2 + b * x0 + c| := by
            rw [abs_mul, abs_mul]; norm_num
      have h2 : 4 * |(a : ℝ)| * (H ^ 2 * |(a : ℝ) * x0 ^ 2 + b * x0 + c|) ≤ 4 * (ε * H) * ε :=
        mul_le_mul (by linarith) hC.le (by positivity) (by positivity)
      have h3 : H ^ 2 ≤ 4 * (ε * H) * ε := by nlinarith
      have hε2 : ε * ε ≤ 1 / 64 := by nlinarith
      have h4 : 4 * (ε * H) * ε ≤ H / 16 := by
        have := mul_le_mul_of_nonneg_right hε2 hH0.le
        nlinarith
      nlinarith
    · -- tangent
      left
      intro x _ _ hx
      simp only [ψP] at hx
      exact tangent_near ha hd hH0 (by linarith) ha'
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
    · exact good_primal_two hH hε hερ hρ ha ha' hb'
        (c_bound hH (by linarith) h00 h01 ha' hb' hC) hd


/-! ## The stopping time: maximal marked dyadic cells are disjoint -/

theorem div_pow_div {k r r' : ℕ} (h : r ≤ r') : k / 2 ^ r / 2 ^ (r' - r) = k / 2 ^ r' := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]

/-- **Stopping-time count.**  Let every bad cell (inside the dyadic cell `(R₀, j₀)`) lie in some
marked dyadic cell `(r, k / 2^r)`, `r ≤ R₀`.  If each *maximal* marked cell `(r, j)` (no marked
ancestor up to level `R₀`) carries at most `c · #ext N r j` bad cells, then there are at most
`c · #ext N R₀ j₀` bad cells: the maximal marked cells are disjoint. -/
theorem stop_count {N R₀ j₀ : ℕ} (M : ℕ → ℕ → Prop) (Bad : Finset ℕ)
    (hBad : ∀ k ∈ Bad, k ∈ ext N R₀ j₀ ∧ ∃ r ≤ R₀, M r (k / 2 ^ r)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ r j, r ≤ R₀ → M r j → (∀ r', r < r' → r' ≤ R₀ → ¬ M r' (j / 2 ^ (r' - r))) →
      ((Bad.filter fun k => k / 2 ^ r = j).card : ℝ) ≤ c * (ext N r j).card) :
    (Bad.card : ℝ) ≤ c * (ext N R₀ j₀).card := by
  classical
  let st : ℕ → ℕ := fun k => Nat.findGreatest (fun r => M r (k / 2 ^ r)) R₀
  let key : ℕ → ℕ × ℕ := fun k => (st k, k / 2 ^ st k)
  have hst : ∀ k ∈ Bad, st k ≤ R₀ ∧ M (st k) (k / 2 ^ st k) ∧
      ∀ r', st k < r' → r' ≤ R₀ → ¬ M r' (k / 2 ^ st k / 2 ^ (r' - st k)) := by
    intro k hk
    obtain ⟨r, hr, hM⟩ := (hBad k hk).2
    refine ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun r => M r (k / 2 ^ r)) hr hM, ?_⟩
    intro r' h1 h2
    rw [div_pow_div h1.le]
    exact Nat.findGreatest_is_greatest (P := fun r => M r (k / 2 ^ r)) h1 h2
  -- the image of `key` consists of maximal marked cells
  have hP : ∀ J ∈ Bad.image key, J.1 ≤ R₀ ∧ M J.1 J.2 ∧
      (∀ r', J.1 < r' → r' ≤ R₀ → ¬ M r' (J.2 / 2 ^ (r' - J.1))) ∧ J.2 / 2 ^ (R₀ - J.1) = j₀ := by
    intro J hJ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨h1, h2, h3⟩ := hst k hk
    refine ⟨h1, h2, h3, ?_⟩
    rw [div_pow_div h1]
    exact (mem_ext.mp (hBad k hk).1).2
  -- fibres
  have hfib : ∀ J ∈ Bad.image key, ((Bad.filter fun k => key k = J).card : ℝ) ≤
      c * (ext N J.1 J.2).card := by
    intro J hJ
    obtain ⟨h1, h2, h3, -⟩ := hP J hJ
    refine le_trans ?_ (hc J.1 J.2 h1 h2 h3)
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun k _ hk => by
      rw [← hk]))
  -- disjointness
  have hdisj : ((Bad.image key : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun J => ext N J.1 J.2) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k' hk₁ hk₂
    have a1 := (mem_ext.mp hk₁).2
    have a2 := (mem_ext.mp hk₂).2
    obtain ⟨r1, j1⟩ := J₁
    obtain ⟨r2, j2⟩ := J₂
    obtain ⟨b1, m1, x1, -⟩ := hP _ hJ₁
    obtain ⟨b2, m2, x2, -⟩ := hP _ hJ₂
    simp only at a1 a2 b1 m1 x1 b2 m2 x2
    rcases lt_trichotomy r1 r2 with h | h | h
    · apply x1 r2 h b2
      rw [← a1, div_pow_div h.le, a2]; exact m2
    · subst h
      apply hne
      rw [← a1, ← a2]
    · apply x2 r1 h b1
      rw [← a2, div_pow_div h.le, a1]; exact m1
  have hsub : (Bad.image key).biUnion (fun J => ext N J.1 J.2) ⊆ ext N R₀ j₀ := by
    intro k' hk'
    obtain ⟨J, hJ, hk'J⟩ := Finset.mem_biUnion.mp hk'
    obtain ⟨b, -, -, e⟩ := hP J hJ
    rw [mem_ext] at hk'J ⊢
    refine ⟨hk'J.1, ?_⟩
    rw [← div_pow_div b, hk'J.2, e]
  have hsum : (∑ J ∈ Bad.image key, ((ext N J.1 J.2).card : ℝ)) ≤ (ext N R₀ j₀).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at this
    exact_mod_cast this
  calc (Bad.card : ℝ) = ∑ J ∈ Bad.image key, ((Bad.filter fun k => key k = J).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_image key Bad
    _ ≤ ∑ J ∈ Bad.image key, c * ((ext N J.1 J.2).card : ℝ) := Finset.sum_le_sum hfib
    _ = c * ∑ J ∈ Bad.image key, ((ext N J.1 J.2).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ c * (ext N R₀ j₀).card := mul_le_mul_of_nonneg_left hsum hc0

/-! ## The family of lattice functions, marked cells -/

/-- A dual (`inl`) or a primal (`inr`) vector, as a function on `[0,1]`. -/
noncomputable def psiS (H : ℝ) : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) → ℝ → ℝ
  | .inl ν => fun x => ψD H x ν
  | .inr g => fun x => ψP H x g

/-- Primitive dual or primal vectors. -/
def PrimS : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) → Prop
  | .inl ν => Prim ν
  | .inr g => Prim g

/-- Comparable elements: an orthogonal dual / primal pair (a flag of `ℤ³`). -/
def Comp : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) → Prop
  | .inl ν, .inr g => dot g ν = 0
  | .inr g, .inl ν => dot g ν = 0
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

theorem goodS {H ε ρ : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) (hερ : 8 * ε ≤ ρ) (hρ : ρ ≤ 1)
    {s : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)} (hs : PrimS s) : GoodFn H ε ρ (psiS H s) := by
  cases s with
  | inl ν => exact good_dual hH hε hερ hρ (Prim.ne_zero hs)
  | inr g => exact good_primal hH hε hερ hρ (Prim.ne_zero hs)

theorem protectS {H x ε ρ : ℝ} (hH : 0 < H) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1 / 4)
    {s t : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)} (hs : PrimS s) (ht : PrimS t) (hc : Comp s t)
    (h1 : ε ≤ psiS H s x) (h2 : psiS H s x < ρ) (h3 : ε ≤ psiS H t x) (h4 : psiS H t x < ρ)
    {ν : ℤ × ℤ × ℤ} (hν : ν ≠ 0) (h5 : ψD H x ν < ε) : False := by
  cases s with
  | inl ν₀ =>
    cases t with
    | inl _ => exact hc
    | inr g₀ => exact protect hH hερ hρ hs ht hc h1 h2 h3 h4 hν h5
  | inr g₀ =>
    cases t with
    | inl ν₀ => exact protect hH hερ hρ ht hs hc h3 h4 h1 h2 hν h5
    | inr _ => exact hc

/-- The dyadic cell `(r, j)` is **marked** by `s`: `ψ_s < ρ` on its free cells, `ψ_s ≥ ρ` at a free
cell of its parent. -/
def Marked (H ρ : ℝ) (N : ℕ) (s : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)) (r j : ℕ) : Prop :=
  r + 1 ≤ N ∧ (∀ k ∈ ext N r j, psiS H s (cen N k) < ρ) ∧
    ∃ k ∈ ext N (r + 1) (j / 2), ρ ≤ psiS H s (cen N k)

/-- A point where `ψ_s < ρ` lies in a cell marked by `s` (given a point of `ψ_s ≥ ρ`). -/
theorem exists_marked {H ρ : ℝ} {N k : ℕ} {s : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)}
    (htop : ∃ k ∈ F N, ρ ≤ psiS H s (cen N k)) (hk : k ∈ F N) (hk' : psiS H s (cen N k) < ρ) :
    ∃ r, Marked H ρ N s r (k / 2 ^ r) := by
  classical
  let P : ℕ → Prop := fun t => ∀ k' ∈ ext N t (k / 2 ^ t), psiS H s (cen N k') < ρ
  have h0 : P 0 := by
    intro k' hk''
    rw [mem_ext] at hk''
    simp only [pow_zero, Nat.div_one] at hk''
    rw [hk''.2]; exact hk'
  have hr : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  have hrN : Nat.findGreatest P N < N := by
    rcases (Nat.findGreatest_le (P := P) N).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hr
      obtain ⟨k₁, hk₁, hρ₁⟩ := htop
      have hmem : k₁ ∈ ext N N (k / 2 ^ N) := by
        rw [mem_ext]
        refine ⟨hk₁, ?_⟩
        rw [Nat.div_eq_of_lt (mem_F.mp hk₁).1, Nat.div_eq_of_lt (mem_F.mp hk).1]
      linarith [hr k₁ hmem]
  have hnot : ¬ P (Nat.findGreatest P N + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hrN
  refine ⟨Nat.findGreatest P N, hrN, hr, ?_⟩
  simp only [P, not_forall, not_lt] at hnot
  obtain ⟨k', hk'', hρ'⟩ := hnot
  refine ⟨k', ?_, hρ'⟩
  rw [Nat.div_div_eq_div_mul, ← pow_succ]
  exact hk''

theorem free_two_pow : ∀ m : ℕ, Free (2 ^ m)
  | 0 => by decide
  | m + 1 => by rw [pow_succ, mul_comm]; exact free_two_mul (free_two_pow m)

theorem int_eq_zero_of_abs_lt {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  rw [← Int.cast_abs] at h
  have : |m| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this
  
/-- **Top level**: every primitive dual or primal vector has `ψ ≥ 1/64` at one of the free cells
`0`, `2^(N−2)`, `2^(N−1)` (centres `t`, `t + 1/4`, `t + 1/2`). -/
theorem top_hyp {H : ℝ} (hH : 1 ≤ H) {N : ℕ} (hN : 2 ≤ N) {s : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)}
    (hs : PrimS s) : ∃ k ∈ F N, 1 / 64 ≤ psiS H s (cen N k) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hk0 : 0 ∈ F (M + 2) := mem_F.mpr ⟨by positivity, by decide⟩
  have hk1 : 2 ^ M ∈ F (M + 2) := mem_F.mpr ⟨Nat.pow_lt_pow_right (by norm_num) (by omega),
    free_two_pow M⟩
  have hk2 : 2 ^ (M + 1) ∈ F (M + 2) := mem_F.mpr ⟨Nat.pow_lt_pow_right (by norm_num) (by omega),
    free_two_pow (M + 1)⟩
  set t := cen (M + 2) 0 with ht
  have ht0 : 0 ≤ t := (cen_mem hk0).1
  have ht1 : t ≤ 1 / 4 := by
    rw [ht, cen]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ 2 ^ (M + 2) := by
      rw [pow_add]; norm_num
      exact_mod_cast Nat.one_le_two_pow
    linarith
  have e1 : cen (M + 2) (2 ^ M) = t + 1 / 4 := by
    rw [ht, cen, cen]; push_cast; rw [pow_add]; field_simp; ring
  have e2 : cen (M + 2) (2 ^ (M + 1)) = t + 1 / 2 := by
    rw [ht, cen, cen]; push_cast; rw [pow_add, pow_succ]; field_simp; ring
  have hH0 : 0 < H := by linarith
  have hH2 : 1 ≤ H ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  have c0 := hcon 0 hk0
  have c1 := hcon _ hk1
  have c2 := hcon _ hk2
  rw [e1] at c1
  rw [e2] at c2
  cases s with
  | inl ν =>
    obtain ⟨p₁, p₂, q⟩ := ν
    apply Prim.ne_zero hs
    simp only [psiS, ψD] at c0 c2
    have a0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) c0
    have a2 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) c2
    have b0 := lt_of_le_of_lt (le_max_left _ _) c0
    have hq : q = 0 := by
      apply int_eq_zero_of_abs_lt
      have h1 : |(q : ℝ)| / 2 ≤ |(p₂ : ℝ) - q * t| + |(p₂ : ℝ) - q * (t + 1 / 2)| := by
        have : |(q : ℝ)| / 2 = |((p₂ : ℝ) - q * t) - ((p₂ : ℝ) - q * (t + 1 / 2))| := by
          rw [show ((p₂ : ℝ) - q * t) - ((p₂ : ℝ) - q * (t + 1 / 2)) = q / 2 by ring, abs_div]
          norm_num
        rw [this]; exact abs_sub _ _
      have h2 : |(p₂ : ℝ) - q * t| < 1 / 64 := by nlinarith [abs_nonneg ((p₂ : ℝ) - q * t)]
      have h3 : |(p₂ : ℝ) - q * (t + 1 / 2)| < 1 / 64 := by
        nlinarith [abs_nonneg ((p₂ : ℝ) - q * (t + 1 / 2))]
      linarith
    subst hq
    simp only [Int.cast_zero, zero_mul, sub_zero] at a0 b0
    have hp₂ : p₂ = 0 := int_eq_zero_of_abs_lt (by nlinarith [abs_nonneg (p₂ : ℝ)])
    have hp₁ : p₁ = 0 := int_eq_zero_of_abs_lt (by nlinarith [abs_nonneg (p₁ : ℝ)])
    rw [hp₁, hp₂]; rfl
  | inr g =>
    obtain ⟨a, b, c⟩ := g
    apply Prim.ne_zero hs
    simp only [psiS, ψP] at c0 c1 c2
    have v0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) c0
    have v1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) c1
    have v2 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) c2
    set g0 := (a : ℝ) * t ^ 2 + b * t + c
    set g1 := (a : ℝ) * (t + 1 / 4) ^ 2 + b * (t + 1 / 4) + c
    set g2 := (a : ℝ) * (t + 1 / 2) ^ 2 + b * (t + 1 / 2) + c
    have w0 : |g0| < 1 / 64 := by nlinarith [abs_nonneg g0]
    have w1 : |g1| < 1 / 64 := by nlinarith [abs_nonneg g1]
    have w2 : |g2| < 1 / 64 := by nlinarith [abs_nonneg g2]
    have ha : a = 0 := by
      apply int_eq_zero_of_abs_lt
      have e : (a : ℝ) = 8 * (g2 - 2 * g1 + g0) := by simp only [g0, g1, g2]; ring
      rw [e, abs_mul]
      have := abs_add_le (g2 - 2 * g1) g0
      have := abs_sub g2 (2 * g1)
      have : |2 * g1| = 2 * |g1| := by rw [abs_mul]; norm_num
      norm_num
      linarith
    subst ha
    have hb : b = 0 := by
      apply int_eq_zero_of_abs_lt
      have e : (b : ℝ) = 4 * (g1 - g0) := by simp only [g0, g1]; push_cast; ring
      rw [e, abs_mul]
      have := abs_sub g1 g0
      norm_num
      linarith
    subst hb
    have hc : c = 0 := by
      apply int_eq_zero_of_abs_lt
      have e : (c : ℝ) = g0 := by simp only [g0]; push_cast; ring
      rw [e]; linarith
    rw [hc]; rfl

theorem cen_diff_lt {N r j k k' : ℕ} (hk : k ∈ ext N r j) (hk' : k' ∈ ext N r j) :
    |cen N k - cen N k'| < 2 ^ r / 2 ^ N := by
  have a := (mem_ext.mp hk).2
  have b := (mem_ext.mp hk').2
  have h1 : k < k' + 2 ^ r := lt_add_of_div_eq (by positivity) (a.trans b.symm)
  have h2 : k' < k + 2 ^ r := lt_add_of_div_eq (by positivity) (b.trans a.symm)
  rw [cen_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [abs_lt]
  constructor
  · have : (k' : ℝ) < k + 2 ^ r := by exact_mod_cast h2
    linarith
  · have : (k : ℝ) < k' + 2 ^ r := by exact_mod_cast h1
    linarith

open Classical in
/-- **Good count in one marked cell.**  If `f` is good and the parent of the free dyadic cell
`(r, j)` has a free cell with `f ≥ ρ`, then the free cells of `(r, j)` with `f < ε` away from the
tangent points are at most `8 φ (64 ε/ρ)^λ` of the cell. -/
theorem good_cells {H ε ρ : ℝ} {N r j : ℕ} {f : ℝ → ℝ} (hf : GoodFn H ε ρ f) (hH : 0 < H)
    (hε : 0 < ε) (hρ : 0 < ρ) (hN : 4 * H ^ 3 ≤ ε * 2 ^ N) (hr : r + 1 ≤ N)
    (hj : j ∈ F (N - r)) (htop : ∃ k ∈ ext N (r + 1) (j / 2), ρ ≤ f (cen N k)) :
    (((ext N r j).filter fun k => f (cen N k) < ε ∧ ¬ NearTan H (cen N k)).card : ℝ) ≤
      8 * goldenRatio * (64 * ε / ρ) ^ lg * (ext N r j).card := by
  classical
  have hC : 0 ≤ 8 * goldenRatio * (64 * ε / ρ) ^ lg * (ext N r j).card := by
    have := goldenRatio_pos; positivity
  rcases hf with h | ⟨z₁, z₂, ℓ, R, hℓ, hR, hℓR, hwin, hsep⟩
  · have : ((ext N r j).filter fun k => f (cen N k) < ε ∧ ¬ NearTan H (cen N k)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk ⟨h1, h2⟩
      have hm := cen_mem (mem_ext.mp hk).1
      exact h2 (h (cen N k) hm.1 hm.2 h1)
    rw [this]; simpa using hC
  set S := (ext N r j).filter fun k => f (cen N k) < ε ∧ ¬ NearTan H (cen N k) with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨ke, hke⟩
  · rw [hS]; simpa using hC
  obtain ⟨ks, hks, hρks⟩ := htop
  have hkeJ := (Finset.mem_filter.mp hke).1
  have hkeP : ke ∈ ext N (r + 1) (j / 2) := ext_sub_parent N r j hkeJ
  have hme := cen_mem (mem_ext.mp hkeJ).1
  have hms := cen_mem (mem_ext.mp hks).1
  have hRd : R ≤ |cen N ke - cen N ks| :=
    hsep _ _ hme.1 hme.2 hms.1 hms.2 (Finset.mem_filter.mp hke).2.1 hρks
  have hR2 : R * 2 ^ N ≤ 2 ^ (r + 1) := by
    have := cen_diff_lt hkeP hks
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [hRd, (by positivity : (0 : ℝ) < 2 ^ N)]
  have hℓN : 1 ≤ ℓ * 2 ^ N := by
    have h1 : ε / (4 * H ^ 3) * 2 ^ N ≤ ℓ * 2 ^ N :=
      mul_le_mul_of_nonneg_right hℓ (by positivity)
    have h2 : 1 ≤ ε / (4 * H ^ 3) * 2 ^ N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  have hgc := good_count (by omega) hj (S := S) (fun k hk => (mem_ext.mp
    (Finset.mem_filter.mp hk).1).1) hℓN hR hR2 (fun k hk => by
      have hk1 := (Finset.mem_filter.mp hk).1
      have hm := cen_mem (mem_ext.mp hk1).1
      exact hwin _ hm.1 hm.2 (Finset.mem_filter.mp hk).2.1)
  have hrat : 8 * ℓ / R ≤ 64 * ε / ρ := by
    rw [div_le_div_iff₀ hR hρ]
    have := mul_le_mul_of_nonneg_left hℓR (by positivity : (0 : ℝ) ≤ 8 * ρ)
    have e : 8 * ρ * (8 * ε / ρ * R) = 64 * ε * R := by field_simp; norm_num
    linarith
  have hℓ0 : 0 ≤ ℓ := by
    have : 0 ≤ ε / (4 * H ^ 3) := by positivity
    linarith
  have hmono : (8 * ℓ / R) ^ lg ≤ (64 * ε / ρ) ^ lg :=
    Real.rpow_le_rpow (by positivity) hrat lg_nonneg
  calc (S.card : ℝ) ≤ 8 * goldenRatio * (8 * ℓ / R) ^ lg * (ext N r j).card := hgc
    _ ≤ 8 * goldenRatio * (64 * ε / ρ) ^ lg * (ext N r j).card := by
        have := goldenRatio_pos
        gcongr

/-! ## The two-level count -/

open Classical in
/-- The target cells of depth `N`: away from the tangent points, with a nonzero dual vector
`ψD < ε` at the centre. -/
noncomputable def Target (H ε : ℝ) (N : ℕ) : Finset ℕ :=
  (F N).filter fun k => ¬ NearTan H (cen N k) ∧ ∃ ν : ℤ × ℤ × ℤ, ν ≠ 0 ∧ ψD H (cen N k) ν < ε

/-- Cells of level 1 marked by some primitive vector. -/
def M1 (H : ℝ) (N r j : ℕ) : Prop := ∃ s, PrimS s ∧ Marked H (1 / 64) N s r j

/-- **The next element of the flag.**  If `ε ≤ ψ_{s₀} < ρ` at `x` and a nonzero dual vector has
`ψD < ε` there, some primitive `s` comparable with `s₀` has `ψ_s < ρ` at `x`. -/
theorem witness {H x ε ρ : ℝ} (hH : 0 < H) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1 / 4)
    {s₀ : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)} (hs₀ : PrimS s₀) (h1 : ε ≤ psiS H s₀ x)
    (h2 : psiS H s₀ x < ρ) {ν : ℤ × ℤ × ℤ} (hν : ν ≠ 0) (h5 : ψD H x ν < ε) :
    ∃ s, PrimS s ∧ Comp s₀ s ∧ psiS H s x < ρ := by
  have hD0 := psiD_nonneg H x ν hH
  cases s₀ with
  | inl ν₀ =>
    simp only [psiS] at h1 h2
    obtain ⟨u, hu⟩ := hs₀
    by_cases hc : cross ν₀ ν = 0
    · exfalso
      have e := eq_smul_of_cross hu hc
      have hm : dot u ν ≠ 0 := by
        intro h0; rw [h0] at e; apply hν; rw [e]; simp [smulV]
      have := psiD_smul H x (dot u ν) ν₀ hH
      rw [← e] at this
      have h6 := one_le_abs_int hm
      have h7 : ψD H x ν₀ ≤ ψD H x ν := by
        rw [this]; nlinarith [psiD_nonneg H x ν₀ hH]
      linarith
    · obtain ⟨m, hm, g, hg, hw⟩ := exists_prim hc
      refine ⟨.inr g, hg, ?_, ?_⟩
      · show dot g ν₀ = 0
        have h0 := dot_cross_left ν₀ ν
        rw [hw, dot_comm, dot_smulV] at h0
        rw [dot_comm]
        exact (mul_eq_zero.mp h0).resolve_left hm
      · show ψP H x g < ρ
        have h8 := psiP_smul H x m g hH
        rw [← hw] at h8
        have h9 := cross_marked hH x ν₀ ν
        have h6 := one_le_abs_int hm
        have h10 : ψP H x g ≤ ψP H x (cross ν₀ ν) := by
          rw [h8]; nlinarith [psiP_nonneg H x g hH]
        have h11 : ψD H x ν₀ * ψD H x ν ≤ ρ * ε :=
          mul_le_mul h2.le h5.le hD0 (by linarith)
        have : ρ * ε ≤ ρ / 4 := by nlinarith
        have hρ0 : 0 < ρ := by linarith [psiD_nonneg H x ν₀ hH]
        linarith
  | inr g₀ =>
    simp only [psiS] at h1 h2
    by_cases hdot : dot g₀ ν = 0
    · obtain ⟨m, hm, ν₁, hν₁, hw⟩ := exists_prim hν
      refine ⟨.inl ν₁, hν₁, ?_, ?_⟩
      · show dot g₀ ν₁ = 0
        rw [hw, dot_smulV] at hdot
        exact (mul_eq_zero.mp hdot).resolve_left hm
      · show ψD H x ν₁ < ρ
        have h8 := psiD_smul H x m ν₁ hH
        rw [← hw] at h8
        have h6 := one_le_abs_int hm
        have : ψD H x ν₁ ≤ ψD H x ν := by rw [h8]; nlinarith [psiD_nonneg H x ν₁ hH]
        linarith
    · exfalso
      have h6 := pair_le hH x ν g₀
      have h7 : (1 : ℝ) ≤ |((g₀.1 * ν.1 + g₀.2.1 * ν.2.1 + g₀.2.2 * ν.2.2 : ℤ) : ℝ)| :=
        one_le_abs_int hdot
      have h8 : ψD H x ν * ψP H x g₀ ≤ ε * ρ :=
        mul_le_mul h5.le h2.le (psiP_nonneg H x g₀ hH) (by linarith)
      have : ε * ρ ≤ 1 / 16 := by nlinarith
      linarith

theorem ext_top {N k : ℕ} (hk : k ∈ F N) : k ∈ ext N N 0 :=
  mem_ext.mpr ⟨hk, Nat.div_eq_of_lt (mem_F.mp hk).1⟩

theorem ext_top_eq (N : ℕ) : ext N N 0 = F N := by
  ext k; exact ⟨fun h => (mem_ext.mp h).1, ext_top⟩

/-- The common constant `8 φ (4096 ε)^λ` of one good count (`ρ = 1/64`). -/
noncomputable def cG (ε : ℝ) : ℝ := 8 * goldenRatio * (64 * ε / (1 / 64)) ^ lg

theorem cG_nonneg (ε : ℝ) (hε : 0 ≤ ε) : 0 ≤ cG ε := by
  unfold cG; have := goldenRatio_pos; positivity

open Classical in
/-- **Level two.**  Inside a maximal level-one cell `(r, j)` marked by `s₀`, the target cells with
`ψ_{s₀} ≥ ε` are at most `cG ε` of the cell. -/
theorem level2 {H ε : ℝ} {N r j : ℕ} (hH : 1 ≤ H) (hε : 0 < ε) (hε' : 8 * ε ≤ 1 / 64)
    (hN : 4 * H ^ 3 ≤ ε * 2 ^ N) (hN2 : 2 ≤ N) {s₀ : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)}
    (hs₀ : PrimS s₀) (hJ : Marked H (1 / 64) N s₀ r j)
    (hmax : ∀ r', r < r' → r' ≤ N → ¬ M1 H N r' (j / 2 ^ (r' - r))) :
    (((ext N r j).filter fun k => k ∈ Target H ε N ∧ ε ≤ psiS H s₀ (cen N k)).card : ℝ) ≤
      cG ε * (ext N r j).card := by
  have hH0 : 0 < H := by linarith
  have hερ : ε ≤ 1 / 64 := by linarith
  refine stop_count (fun r' j' => ∃ s, PrimS s ∧ Comp s₀ s ∧ Marked H (1 / 64) N s r' j') _ ?_
    (cG_nonneg ε hε.le) ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkJ, hkT, hkε⟩ := hk
    refine ⟨hkJ, ?_⟩
    have hkF := (mem_ext.mp hkJ).1
    obtain ⟨-, ν, hν, hνε⟩ := (Finset.mem_filter.mp hkT).2
    have h2 : psiS H s₀ (cen N k) < 1 / 64 := hJ.2.1 k hkJ
    obtain ⟨s, hs, hc, hsρ⟩ := witness hH0 hερ (by norm_num) hs₀ hkε h2 hν hνε
    obtain ⟨r', hr'⟩ := exists_marked (top_hyp hH hN2 hs) hkF hsρ
    refine ⟨r', ?_, s, hs, hc, hr'⟩
    by_contra hlt
    push Not at hlt
    apply hmax r' hlt (by have := hr'.1; omega)
    rw [← (mem_ext.mp hkJ).2, div_pow_div hlt.le]
    exact ⟨s, hs, hr'⟩
  · intro r' j' hr' hM _
    obtain ⟨s, hs, hc, hMs⟩ := hM
    set B := ((ext N r j).filter fun k => k ∈ Target H ε N ∧ ε ≤ psiS H s₀ (cen N k)).filter
      fun k => k / 2 ^ r' = j'
    rcases B.eq_empty_or_nonempty with hB | ⟨k₀, hk₀⟩
    · rw [hB]; simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (cG_nonneg ε hε.le) (Nat.cast_nonneg _)
    have hk₀' := Finset.mem_filter.mp hk₀
    have hk₀F := (mem_ext.mp (Finset.mem_filter.mp hk₀'.1).1).1
    have hj' : j' ∈ F (N - r') := by
      rw [← hk₀'.2]; exact anc_mem_F hk₀F (by have := hMs.1; omega)
    have hsub : B ⊆ (ext N r' j').filter fun k =>
        psiS H s (cen N k) < ε ∧ ¬ NearTan H (cen N k) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      obtain ⟨hkJ, hkT, hkε⟩ := Finset.mem_filter.mp hk'.1
      have hkF := (mem_ext.mp hkJ).1
      have hkJ' : k ∈ ext N r' j' := mem_ext.mpr ⟨hkF, hk'.2⟩
      obtain ⟨hnt, ν, hν, hνε⟩ := (Finset.mem_filter.mp hkT).2
      refine Finset.mem_filter.mpr ⟨hkJ', ?_, hnt⟩
      by_contra hge
      push Not at hge
      exact protectS hH0 hερ (by norm_num) hs₀ hs hc hkε (hJ.2.1 k hkJ) hge (hMs.2.1 k hkJ') hν
        hνε
    have := good_cells (goodS hH hε (by linarith) (by norm_num) hs) hH0 hε (by norm_num) hN
      hMs.1 hj' hMs.2.2
    calc (B.card : ℝ) ≤ (((ext N r' j').filter fun k =>
          psiS H s (cen N k) < ε ∧ ¬ NearTan H (cen N k)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ cG ε * (ext N r' j').card := by unfold cG; convert this using 2

open Classical in
/-- **Quantitative nondivergence, discrete form.**  At a depth `N` with `4 H³ ≤ ε 2^N`, the free
cells away from the tangent points that carry a nonzero dual vector with `ψD < ε` number at most
`16 φ (4096 ε)^λ fib (N + 2)`. -/
theorem qnd_count {H ε : ℝ} {N : ℕ} (hH : 1 ≤ H) (hε : 0 < ε) (hε' : 8 * ε ≤ 1 / 64)
    (hN : 4 * H ^ 3 ≤ ε * 2 ^ N) (hN2 : 2 ≤ N) :
    ((Target H ε N).card : ℝ) ≤ 2 * cG ε * Nat.fib (N + 2) := by
  have hH0 : 0 < H := by linarith
  have hερ : ε ≤ 1 / 64 := by linarith
  have key := stop_count (N := N) (R₀ := N) (j₀ := 0) (M1 H N) (Target H ε N) ?_
    (by have := cG_nonneg ε hε.le; positivity : (0 : ℝ) ≤ 2 * cG ε) ?_
  · rw [ext_top_eq, card_F_eq] at key
    linarith
  · intro k hk
    have hkF := (Finset.mem_filter.mp hk).1
    refine ⟨ext_top hkF, ?_⟩
    obtain ⟨-, ν, hν, hνε⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨m, hm, ν₁, hν₁, hw⟩ := exists_prim hν
    have h8 := psiD_smul H (cen N k) m ν₁ hH0
    rw [← hw] at h8
    have h6 := one_le_abs_int hm
    have hlt : psiS H (.inl ν₁) (cen N k) < 1 / 64 := by
      show ψD H (cen N k) ν₁ < 1 / 64
      have : ψD H (cen N k) ν₁ ≤ ψD H (cen N k) ν := by
        rw [h8]; nlinarith [psiD_nonneg H (cen N k) ν₁ hH0]
      linarith
    have hs : PrimS (.inl ν₁) := hν₁
    obtain ⟨r', hr'⟩ := exists_marked (top_hyp hH hN2 hs) hkF hlt
    exact ⟨r', by have := hr'.1; omega, .inl ν₁, hs, hr'⟩
  · intro r j _ hM hmax
    obtain ⟨s₀, hs₀, hJ⟩ := hM
    set B := (Target H ε N).filter fun k => k / 2 ^ r = j
    rcases B.eq_empty_or_nonempty with hB | ⟨k₀, hk₀⟩
    · rw [hB]; simp only [Finset.card_empty, Nat.cast_zero]
      have := cG_nonneg ε hε.le; positivity
    have hk₀' := Finset.mem_filter.mp hk₀
    have hk₀F := (Finset.mem_filter.mp hk₀'.1).1
    have hj : j ∈ F (N - r) := by
      rw [← hk₀'.2]; exact anc_mem_F hk₀F (by have := hJ.1; omega)
    have hsub : B ⊆ ((ext N r j).filter fun k =>
        psiS H s₀ (cen N k) < ε ∧ ¬ NearTan H (cen N k)) ∪
        ((ext N r j).filter fun k => k ∈ Target H ε N ∧ ε ≤ psiS H s₀ (cen N k)) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkF := (Finset.mem_filter.mp hk'.1).1
      have hkJ : k ∈ ext N r j := mem_ext.mpr ⟨hkF, hk'.2⟩
      rcases lt_or_ge (psiS H s₀ (cen N k)) ε with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkJ, h,
          (Finset.mem_filter.mp hk'.1).2.1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkJ, hk'.1, h⟩)
    have h1 := good_cells (goodS hH hε (by linarith) (by norm_num) hs₀) hH0 hε (by norm_num) hN
      hJ.1 hj hJ.2.2
    have h2 := level2 hH hε hε' hN hN2 hs₀ hJ hmax
    calc (B.card : ℝ) ≤ (((ext N r j).filter fun k =>
          psiS H s₀ (cen N k) < ε ∧ ¬ NearTan H (cen N k)).card : ℝ) +
          (((ext N r j).filter fun k => k ∈ Target H ε N ∧ ε ≤ psiS H s₀ (cen N k)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ cG ε * (ext N r j).card + cG ε * (ext N r j).card := by
          gcongr
          unfold cG; convert h1 using 2
      _ = 2 * cG ε * (ext N r j).card := by ring

/-! ## The transfer: `FoldTail` -/

/-- The linear coordinate of a fold normal at a subcell: `H |p₂ − q y| ≤ 9/(16E)`. -/
theorem fold_lin {H E q y c p₂ T : ℝ} (hH0 : 0 < H) (hE0 : 0 < E) (hq : 0 < q) (hT : 0 < T)
    (hnR : 16 * H ^ 3 ≤ T) (hEq : E * q ≤ H ^ 2) (hpos : |q * c - T * p₂| ≤ q / 2 + 8 * H ^ 2 / E)
    (hYk : |y * T - c| ≤ 1 / 2) : H * |p₂ - q * y| ≤ 9 / (16 * E) := by
  have h1 : T * |p₂ - q * y| ≤ q + 8 * H ^ 2 / E := by
    have e : T * |p₂ - q * y| = |(q * c - T * p₂) + q * (y * T - c)| := by
      rw [show (q * c - T * p₂) + q * (y * T - c) = -(T * (p₂ - q * y)) by ring, abs_neg,
        abs_mul, abs_of_pos hT]
    rw [e]
    have h2 := abs_add_le (q * c - T * p₂) (q * (y * T - c))
    rw [abs_mul q, abs_of_pos hq] at h2
    have : q * |y * T - c| ≤ q / 2 := by nlinarith
    linarith
  have hq2 : q ≤ H ^ 2 / E := by rw [le_div_iff₀ hE0]; linarith
  have h3 : T * |p₂ - q * y| ≤ 9 * (H ^ 2 / E) := by
    have : 8 * H ^ 2 / E = 8 * (H ^ 2 / E) := by ring
    linarith
  set A := H * |p₂ - q * y| with hA
  have hA0 : 0 ≤ A := by positivity
  have h4 : A * T ≤ 9 * H ^ 3 / E := by
    have := mul_le_mul_of_nonneg_left h3 hH0.le
    have e : H * (9 * (H ^ 2 / E)) = 9 * H ^ 3 / E := by ring
    rw [hA]; nlinarith
  have h5 : A * (16 * H ^ 3) ≤ 9 * H ^ 3 / E :=
    le_trans (mul_le_mul_of_nonneg_left hnR hA0) h4
  have hH3 : 0 < H ^ 3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have e : 9 * H ^ 3 / E = (9 / E) * H ^ 3 := by ring
  rw [e] at h5
  have h6 : A * 16 ≤ 9 / E := by
    have : (A * 16) * H ^ 3 ≤ (9 / E) * H ^ 3 := by linarith
    exact le_of_mul_le_mul_right this hH3
  have : A * 16 * E ≤ 9 := by
    have := mul_le_mul_of_nonneg_right h6 hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  linarith

/-- The quadratic coordinate of a fold normal at a subcell: `H |p₁ − q y²| ≤ 91/(16E)`. -/
theorem fold_quad {H E q y p₁ p₂ D T : ℝ} (hH0 : 0 < H) (hE0 : 0 < E) (hq : 0 < q)
    (hnR : 16 * H ^ 3 ≤ T) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hp₂ : |p₂| ≤ 2 * q)
    (hED : E * |D| * T ≤ 64 * H ^ 2 * q) (hp1 : p₂ ^ 2 - D = q * p₁)
    (hlin : H * |p₂ - q * y| ≤ 9 / (16 * E)) : H * |p₁ - q * y ^ 2| ≤ 91 / (16 * E) := by
  have e : p₁ - q * y ^ 2 = ((p₂ - q * y) * (p₂ + q * y) - D) / q := by
    field_simp; linarith
  have h2 : |p₂ + q * y| ≤ 3 * q := by
    have := abs_add_le p₂ (q * y)
    rw [abs_mul, abs_of_pos hq, abs_of_nonneg hy0] at this
    nlinarith
  have h1 : |(p₂ - q * y) * (p₂ + q * y) - D| ≤ |p₂ - q * y| * (3 * q) + |D| := by
    have := abs_sub ((p₂ - q * y) * (p₂ + q * y)) D
    rw [abs_mul] at this
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (p₂ - q * y))
    linarith
  have hH3 : 0 < H ^ 3 := by positivity
  have hDq : H * |D| ≤ 4 / E * q := by
    have h3 : E * |D| * (16 * H ^ 3) ≤ 64 * H ^ 2 * q :=
      le_trans (mul_le_mul_of_nonneg_left hnR (by positivity)) hED
    have h4 : (E * (H * |D|)) * (16 * H ^ 2) ≤ (4 * q) * (16 * H ^ 2) := by nlinarith
    have h5 : E * (H * |D|) ≤ 4 * q := le_of_mul_le_mul_right h4 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hE0]; linarith
  rw [e, abs_div, abs_of_pos hq, mul_div_assoc', div_le_iff₀ hq]
  have h6 := mul_le_mul_of_nonneg_left h1 hH0.le
  have h7 : H * (|p₂ - q * y| * (3 * q) + |D|) = 3 * q * (H * |p₂ - q * y|) + H * |D| := by ring
  have h8 : 3 * q * (H * |p₂ - q * y|) ≤ 3 * q * (9 / (16 * E)) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have h9 : 91 / (16 * E) * q = 3 * q * (9 / (16 * E)) + 4 / E * q := by field_simp; ring
  linarith

/-- A subcell near a tangent point puts its cell near the same point. -/
theorem fold_tan {H y c T r p : ℝ} (hH0 : 0 < H) (hT : 0 < T) (hr : 0 < r)
    (hYk : |y * T - c| ≤ 1 / 2) (hyp : |y - p / r| < 1 / (H * r)) :
    H * |r * c - T * p| ≤ 16 * T + H * r := by
  have h1 : |r * y - p| < 1 / H := by
    have e : r * y - p = r * (y - p / r) := by field_simp
    rw [e, abs_mul, abs_of_pos hr]
    rw [lt_div_iff₀ (by positivity)] at hyp
    rw [lt_div_iff₀ hH0]; nlinarith
  have h3 : |r * c - T * p| ≤ r * |y * T - c| + T * |r * y - p| := by
    have e : r * c - T * p = -(r * (y * T - c)) + T * (r * y - p) := by ring
    rw [e]
    calc _ ≤ |-(r * (y * T - c))| + |T * (r * y - p)| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hT]
  have h4 : r * |y * T - c| ≤ r / 2 := by nlinarith
  have h5 : T * |r * y - p| ≤ T / H := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1.le hT.le
  have h6 : H * |r * c - T * p| ≤ H * (r / 2 + T / H) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0.le
  have e7 : H * (r / 2 + T / H) = H * r / 2 + T := by field_simp
  have : 0 ≤ H * r := by positivity
  linarith

/-- Every free subcell of a fold cell away from the tangent cells is a target cell for
`ε = 8/E`. -/
theorem fold_target {H n t k k' : ℕ} {E : ℝ} (hH : 1 ≤ H) (hn : 16 * H ^ 3 ≤ 2 ^ n)
    (hE : 64 ≤ E) (hk : k ∈ foldCells H n E \ tanCells H n) (hk' : k' ∈ ext (n + t) t k) :
    k' ∈ Target H (8 / E) (n + t) := by
  classical
  obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
  unfold foldCells at hk1
  rw [Finset.mem_filter] at hk1
  obtain ⟨hkF, q, p₂, D, hq, hEq, hp₂, hD, hED, hdvd, hpos⟩ := hk1
  have hnt : ¬ NearTangent H n k := by
    intro h; apply hk2; unfold tanCells; rw [Finset.mem_filter]; exact ⟨hkF, h⟩
  have hk'F := (mem_ext.mp hk').1
  set y := cen (n + t) k' with hy
  have hYk : |y * 2 ^ n - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    have e := (mem_ext.mp hk').2
    have h1 : k * 2 ^ t ≤ k' := by rw [← e]; exact Nat.div_mul_le_self k' (2 ^ t)
    have h2 : k' < (k + 1) * 2 ^ t :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    have h1' : (k : ℝ) * 2 ^ t ≤ k' := by exact_mod_cast h1
    have h2' : (k' : ℝ) + 1 ≤ (k + 1) * 2 ^ t := by exact_mod_cast h2
    have e2 : y * 2 ^ n = ((k' : ℝ) + 1 / 2) / 2 ^ t := by
      rw [hy, cen, pow_add]; field_simp
    rw [e2, abs_le]
    have ht : (0 : ℝ) < 2 ^ t := by positivity
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ ht]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ ht]; nlinarith
  have hym := cen_mem hk'F
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hnR : 16 * (H : ℝ) ^ 3 ≤ 2 ^ n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hE0 : 0 < E := by linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  unfold Target
  rw [Finset.mem_filter]
  refine ⟨hk'F, ?_, ?_⟩
  · rintro ⟨r, p, hr, hr2, hyp⟩
    apply hnt
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    refine ⟨r, p, hr, ?_, fold_tan hH0 h2n hrR hYk hyp⟩
    have : ((r ^ 2 : ℕ) : ℝ) ≤ ((16 * H : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · obtain ⟨p₁, hp₁⟩ := hdvd
    refine ⟨(p₁, p₂, q), ?_, ?_⟩
    · intro h0
      have : (q : ℤ) = 0 := congrArg (fun v => v.2.2) h0
      omega
    have hp₁R : (p₂ : ℝ) ^ 2 - D = q * p₁ := by exact_mod_cast hp₁
    have hp₂R : |(p₂ : ℝ)| ≤ 2 * q := by
      have : ((|p₂| : ℤ) : ℝ) ≤ ((2 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hp₂
      push_cast at this; exact this
    have hlin := fold_lin hH0 hE0 hqR h2n hnR hEq hpos hYk
    have hquad := fold_quad hH0 hE0 hqR hnR hym.1 hym.2 hp₂R hED hp₁R hlin
    have hqH : (q : ℝ) / (H : ℝ) ^ 2 ≤ 1 / E := by
      rw [div_le_div_iff₀ (by positivity) hE0]; linarith
    show ψD H y (p₁, p₂, q) < 8 / E
    unfold ψD
    simp only
    have hc1 : 9 / (16 * E) < 8 / E := by rw [div_lt_div_iff₀ (by positivity) hE0]; nlinarith
    have hc2 : 91 / (16 * E) < 8 / E := by rw [div_lt_div_iff₀ (by positivity) hE0]; nlinarith
    have hc3 : 1 / E < 8 / E := by rw [div_lt_div_iff₀ hE0 hE0]; nlinarith
    push_cast
    refine max_lt (by linarith) (max_lt (by linarith) ?_)
    rw [abs_of_pos hqR]; linarith

/-- `fib (n + t + 2) ≤ 2 fib (n + 2) fib (t + 1)`. -/
theorem fib_add_le (n t : ℕ) : Nat.fib (n + t + 2) ≤ 2 * Nat.fib (n + 2) * Nat.fib (t + 1) := by
  have e := Nat.fib_add (n + 1) t
  rw [show n + 1 + t + 1 = n + t + 2 by ring] at e
  rw [e]
  have h1 : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
  have h2 : Nat.fib t ≤ Nat.fib (t + 1) := Nat.fib_mono (by omega)
  have := Nat.mul_le_mul h1 h2
  rw [show n + 1 + 1 = n + 2 by ring]
  nlinarith

/-- **The node `FoldTail` is a theorem** (quantitative nondivergence for the golden-mean set at
the spacing depth): `#(foldCells \ tanCells) ≤ 32 φ 32768 · fib (n + 2) / E^λ`. -/
@[blueprint (title := "FoldTail: cells with a fold-E normal off the tangent cells number O(F E^-lam)")]
theorem foldTail : FoldTail := by
  classical
  refine ⟨32 * goldenRatio * 32768, 0, ?_⟩
  intro H n h hH _ hn _ E hE
  simp only [pow_zero, mul_one]
  have hφ := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hE0 : 0 < E := by linarith
  have hlg := lg_nonneg
  have hlg1 : lg ≤ 1 := logb_golden_le_one
  have hElg : 0 < E ^ lg := Real.rpow_pos_of_pos hE0 _
  have hEle : E ^ lg ≤ E := by
    calc E ^ lg ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hlg1
      _ = E := Real.rpow_one E
  have hfib0 : (0 : ℝ) ≤ Nat.fib (n + 2) := Nat.cast_nonneg _
  have hcardF : ((foldCells H n E \ tanCells H n).card : ℝ) ≤ Nat.fib (n + 2) := by
    rw [← card_F_eq n]
    exact_mod_cast Finset.card_le_card (fun k hk => by
      have := (Finset.mem_sdiff.mp hk).1
      unfold foldCells at this
      exact (Finset.mem_filter.mp this).1)
  rcases lt_or_ge E 4096 with hEs | hEb
  · -- small `E`: trivial
    rw [le_div_iff₀ hElg]
    calc ((foldCells H n E \ tanCells H n).card : ℝ) * E ^ lg ≤ Nat.fib (n + 2) * 4096 :=
          mul_le_mul hcardF (by linarith) hElg.le hfib0
      _ ≤ 32 * goldenRatio * 32768 * Nat.fib (n + 2) := by nlinarith
  -- large `E`: the transfer to depth `n + t`
  obtain ⟨t, ht⟩ : ∃ t : ℕ, E ≤ 2 ^ t :=
    (pow_unbounded_of_one_lt E (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hnR : 16 * (H : ℝ) ^ 3 ≤ 2 ^ n := by exact_mod_cast hn
  have hn4 : 2 ≤ n + t := by
    by_contra hlt
    push Not at hlt
    have hn1 : n ≤ 1 := by omega
    have : 2 ^ n ≤ 2 := by interval_cases n <;> norm_num
    have : 16 * H ^ 3 ≥ 16 := by
      have : 1 ≤ H ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  set ε := 8 / E with hεdef
  have hε : 0 < ε := by positivity
  have hε' : 8 * ε ≤ 1 / 64 := by
    rw [hεdef, mul_div_assoc', div_le_iff₀ hE0]; linarith
  have hN : 4 * (H : ℝ) ^ 3 ≤ ε * 2 ^ (n + t) := by
    rw [pow_add, hεdef]
    have h1 : 16 * (H : ℝ) ^ 3 * E ≤ 2 ^ n * 2 ^ t := mul_le_mul hnR ht hE0.le (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hE0]
    have : (0 : ℝ) ≤ H ^ 3 * E := by positivity
    nlinarith
  have hq := qnd_count hHR hε hε' hN hn4
  -- injection of the subcells
  set A := foldCells H n E \ tanCells H n
  have hsub : A.biUnion (fun k => ext (n + t) t k) ⊆ Target H ε (n + t) := by
    intro k' hk'
    obtain ⟨k, hk, hk'k⟩ := Finset.mem_biUnion.mp hk'
    exact fold_target hH hn (by linarith) hk hk'k
  have hdisj : (A : Set ℕ).PairwiseDisjoint (fun k => ext (n + t) t k) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k' h1 h2
    exact hne ((mem_ext.mp h1).2.symm.trans (mem_ext.mp h2).2)
  have hlow : ∀ k ∈ A, Nat.fib (t + 1) ≤ (ext (n + t) t k).card := by
    intro k hk
    have hkF : k ∈ F n := by
      have := (Finset.mem_sdiff.mp hk).1
      unfold foldCells at this
      exact (Finset.mem_filter.mp this).1
    exact ext_card_ge (by omega) (by rw [show n + t - t = n by omega]; exact hkF)
  have hcount : A.card * Nat.fib (t + 1) ≤ (Target H ε (n + t)).card := by
    calc A.card * Nat.fib (t + 1) = ∑ k ∈ A, Nat.fib (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ A, (ext (n + t) t k).card := Finset.sum_le_sum hlow
      _ = (A.biUnion fun k => ext (n + t) t k).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hfa := fib_add_le n t
  have hft : (0 : ℝ) < Nat.fib (t + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  -- the constant
  have hcG : cG ε = 8 * goldenRatio * 32768 ^ lg / E ^ lg := by
    unfold cG
    rw [show 64 * ε / (1 / 64) = 32768 / E by rw [hεdef]; field_simp; norm_num,
      Real.div_rpow (by norm_num) hE0.le]
    ring
  have h32 : (32768 : ℝ) ^ lg ≤ 32768 := by
    calc (32768 : ℝ) ^ lg ≤ 32768 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlg1
      _ = 32768 := Real.rpow_one _
  have h1 : (A.card : ℝ) * Nat.fib (t + 1) ≤ 2 * cG ε * (2 * Nat.fib (n + 2) * Nat.fib (t + 1)) := by
    have hfaR : (Nat.fib (n + t + 2) : ℝ) ≤ 2 * Nat.fib (n + 2) * Nat.fib (t + 1) := by
      exact_mod_cast hfa
    have hc := cG_nonneg ε hε.le
    calc (A.card : ℝ) * Nat.fib (t + 1) ≤ (Target H ε (n + t)).card := by exact_mod_cast hcount
      _ ≤ 2 * cG ε * Nat.fib (n + t + 2) := hq
      _ ≤ _ := mul_le_mul_of_nonneg_left hfaR (by positivity)
  have h2 : (A.card : ℝ) ≤ 4 * cG ε * Nat.fib (n + 2) := by
    have e : 2 * cG ε * (2 * Nat.fib (n + 2) * Nat.fib (t + 1)) =
        (4 * cG ε * Nat.fib (n + 2)) * Nat.fib (t + 1) := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 hft
  rw [hcG] at h2
  rw [le_div_iff₀ hElg]
  have e3 : 4 * (8 * goldenRatio * 32768 ^ lg / E ^ lg) * Nat.fib (n + 2) * E ^ lg =
      32 * goldenRatio * 32768 ^ lg * Nat.fib (n + 2) := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_right h2 hElg.le
  rw [e3] at h3
  calc (A.card : ℝ) * E ^ lg ≤ 32 * goldenRatio * 32768 ^ lg * Nat.fib (n + 2) := h3
    _ ≤ 32 * goldenRatio * 32768 * Nat.fib (n + 2) := by gcongr

end NormalNumbers.BorelClass.FoldQND
