/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LatticeCap

/-!
# The lattice ruler below its cap: the Cantor set at the separation scale (lane E, lap 34)

Lane E, lap 34.

`LatticeAssembly` counts, in each free cell of depth `n`, **all** primitive polynomials with a
root in the cell (`cellPolys`).  Its cap `3/(2 − log₂ φ) ≈ 2.2975` (`LatticeCap.capMark`) is
reached by cells holding about `H^0.70` members of one plane.  But the members of a plane cell
are not arbitrary: their roots are **separated** at a scale fixed by the plane (the separation
behind `plane_cell_near`, `plane_cell_far`).  An exception is in the golden-mean set `K` at
*every* depth, so the exceptions among `N` roots that are `δ`-separated in an interval of length
`w = N δ` lie in distinct free sub-cells at depth `≈ log₂ (1/δ)`, of which there are only
`≈ (w/δ)^(log₂ φ)` (`kcover_card_le`, `kcover_rpow`).  So a plane cell with linear count `N`
holds `≲ N^(log₂ φ)` exceptions, not `N`.

* `card_F_top`, `kcover_card_le`, `kcover_rpow`: the covering bound for separated points of `K`.
* `excPolys`, `exceptions_ncard_le_exc`: the exceptions count through the members of their cells
  that have an exception root in the cell.
* `far_sep`, `inner_sep`: root separation inside one plane, from the slope separations
  (`slope_sep`, `slope_sep_inv`) and the identities `slope_diff_le`, `inner_slope_identity`.
* per-cell bounds for exceptions (`plane_exc_B`, `plane_exc_far`, `plane_exc_q`): the three
  plane bounds of `LatticeAssembly` raised to the power `log₂ φ`.
* `big_exc_normal`, `excCells_card_le`: a cell with many exceptions has a normal; the union count.
* `exceptions_le_K`, `kCapMark`, `exceptionExponent_11_5`: the new cap
  `3λ(4 − 3λ)/(3 − λ − λ²) ≈ 2.1895`, `λ = log₂ φ`, and the mark `11/5`.

Paper proof (lap 34): with `F = fib (n + 2) ≈ 2^(nλ)`, `X = H⁶ 2^-n`, the exceptions number
`≲ F (h + H³ 2^-n + E₀^λ) + X T E₀^(λ − 3)`, best at `E₀ = (X T / F)^(1/3)`:
`≲ F H³ 2^-n + F^(1 − λ/3) (X T)^(λ/3)`; at `2^n = H^κ`, `κ = 3(3 − 2λ)/(3 − λ − λ²) ≈ 2.651`,
both terms are `H^2.1895`.  The rank-three term `F H³ 2^-n` is unchanged (no separation is known
there); it is what stops the method at `2.1895`.
-/

namespace NormalNumbers.BorelClass.LatticeK

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark
open NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.LatticeAssembly
open NormalNumbers.BorelClass.LatticeCap
open Real

/-- `λ = log₂ φ`, the dimension of the golden-mean set. -/
noncomputable abbrev lg : ℝ := Real.logb 2 goldenRatio

theorem lg_nonneg : 0 ≤ lg := le_trans (by norm_num) half_le_logb_golden

/-! ## Separated points of the golden-mean set -/

/-- Free indices of depth `m` with a fixed top `c` (above the low `r` bits) number at most
`fib (r + 2)`. -/
theorem card_F_top (m r c : ℕ) :
    ((F m).filter fun i => i / 2 ^ r = c).card ≤ Nat.fib (r + 2) := by
  classical
  refine le_trans ?_ (card_F_le r)
  refine Finset.card_le_card_of_injOn (fun i => i % 2 ^ r) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, mem_F] at hi
    rw [Finset.mem_coe, mem_F]
    exact ⟨Nat.mod_lt _ (by positivity), hi.1.2.mod r⟩
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have a1 := Nat.mod_add_div i (2 ^ r)
    have a2 := Nat.mod_add_div j (2 ^ r)
    simp only at hij
    rw [hi.2] at a1
    rw [hj.2, ← hij] at a2
    linarith

/-- **The covering bound (`ℕ` form).**  Exceptions pairwise more than `2^-m` apart, within
`2^r / 2^m` of each other, number at most `2 fib (r + 2)`: they sit in distinct free cells of
depth `m`, and these lie below at most two cells of depth `m − r`. -/
@[blueprint (title := "Separated points of the golden-mean set: 2 fib(r+2) per window of 2^r cells")]
theorem kcover_card_le {ι : Type*} {H : ℕ} (S : Finset ι) (x : ι → ℝ)
    (hS : ∀ i ∈ S, IsException H (x i)) {δ : ℝ} {m r : ℕ}
    (hδ : 1 / (2 : ℝ) ^ m < δ) (hdiam : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ 2 ^ r / 2 ^ m)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    S.card ≤ 2 * Nat.fib (r + 2) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hpr : (0 : ℝ) < 2 ^ r := by positivity
  let g : ι → ℕ := fun i => ⌊(2 : ℝ) ^ m * x i⌋₊
  have hginj : Set.InjOn g S := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hne
    obtain ⟨-, hi0, -, -, -⟩ := hS i (Finset.mem_coe.mp hi)
    obtain ⟨-, hj0, -, -, -⟩ := hS j (Finset.mem_coe.mp hj)
    have h2 := CubicCell.abs_sub_le_of_same_cell hj0.le hi0.le (n := m) hij.symm
    linarith
  obtain ⟨i₁, hi₁, hmin⟩ := S.exists_min_image x ⟨i₀, hi₀⟩
  obtain ⟨-, hx₁, -, -, -⟩ := hS i₁ hi₁
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = ⌊(2 : ℝ) ^ m * x i₁ / 2 ^ r⌋₊ := ⟨_, rfl⟩
  have hdiv : ∀ i, g i / 2 ^ r = ⌊(2 : ℝ) ^ m * x i / 2 ^ r⌋₊ := by
    intro i
    have := Nat.floor_div_natCast ((2 : ℝ) ^ m * x i) (2 ^ r)
    push_cast at this
    exact this.symm
  have himg : S.image g ⊆ ((F m).filter fun i => i / 2 ^ r = c₀) ∪
      ((F m).filter fun i => i / 2 ^ r = c₀ + 1) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hF : g i ∈ F m := cell_mem_F (hS i hi) m
    have hx := hmin i hi
    have hd := (abs_le.mp (hdiam i hi i₁ hi₁)).2
    have hy0 : 0 ≤ (2 : ℝ) ^ m * x i₁ / 2 ^ r := by positivity
    have hlo : c₀ ≤ g i / 2 ^ r := by
      rw [hdiv i, hc₀]
      apply Nat.floor_le_floor
      have := mul_le_mul_of_nonneg_left hx hp.le
      exact div_le_div_of_nonneg_right this hpr.le
    have hhi : g i / 2 ^ r ≤ c₀ + 1 := by
      rw [hdiv i, hc₀, ← Nat.floor_add_one hy0]
      apply Nat.floor_le_floor
      have h1 := mul_le_mul_of_nonneg_left hd hp.le
      have e : (2 : ℝ) ^ m * (2 ^ r / 2 ^ m) = 2 ^ r := by field_simp
      rw [e] at h1
      rw [div_add_one hpr.ne', div_le_div_iff_of_pos_right hpr]
      nlinarith
    rcases Nat.lt_or_ge (g i / 2 ^ r) (c₀ + 1) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hF, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hF, by omega⟩)
  calc S.card = (S.image g).card := (Finset.card_image_of_injOn hginj).symm
    _ ≤ _ := Finset.card_le_card himg
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ Nat.fib (r + 2) + Nat.fib (r + 2) :=
        add_le_add (card_F_top m r c₀) (card_F_top m r (c₀ + 1))
    _ = 2 * Nat.fib (r + 2) := by ring

/-- **The covering bound (`rpow` form).**  Exceptions pairwise at least `δ > 0` apart and within
`w` of each other number at most `2 + 12 (w/δ)^(log₂ φ)`. -/
@[blueprint (title := "Exceptions delta-separated within w: at most 2 + 12 (w/delta)^(log2 phi)")]
theorem kcover_rpow {ι : Type*} {H : ℕ} (S : Finset ι) (x : ι → ℝ)
    (hS : ∀ i ∈ S, IsException H (x i)) {w δ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ w)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.card : ℝ) ≤ 2 + 12 * (w / δ) ^ lg := by
  classical
  have hlg0 : 0 ≤ lg := lg_nonneg
  have hpow0 : 0 ≤ 12 * (w / δ) ^ lg := by positivity
  have hgap := card_le_of_diam S x hδ hw hdiam hsep
  rcases lt_or_ge (w / δ) 1 with hlt | hge
  · linarith
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hd1 : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ 1 := by
      intro i hi j hj
      obtain ⟨-, a0, a1, -⟩ := hS i hi
      obtain ⟨-, b0, b1, -⟩ := hS j hj
      rw [abs_le]; constructor <;> linarith
    have h1 := card_le_of_diam S x hδ zero_le_one hd1 hsep
    have h2 : 1 / δ ≤ 1 := by rw [div_le_one hδ]; exact hδ1
    linarith
  have hδinv : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  obtain ⟨n₁, hn₁a, hn₁b⟩ := exists_nat_pow_near hδinv (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨s₁, hs₁a, hs₁b⟩ := exists_nat_pow_near hge (show (1 : ℝ) < 2 by norm_num)
  have hm : 1 / (2 : ℝ) ^ (n₁ + 1) < δ := by
    rw [div_lt_iff₀ hδ] at hn₁b
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hδle : δ ≤ 2 / 2 ^ (n₁ + 1) := by
    rw [le_div_iff₀ hδ] at hn₁a
    rw [le_div_iff₀ (by positivity), pow_succ]
    nlinarith
  have hwle : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ 2 ^ (s₁ + 2) / 2 ^ (n₁ + 1) := by
    intro i hi j hj
    refine (hdiam i hi j hj).trans ?_
    rw [div_lt_iff₀ hδ] at hs₁b
    have h1 : (2 : ℝ) ^ (s₁ + 1) * δ ≤ 2 ^ (s₁ + 1) * (2 / 2 ^ (n₁ + 1)) :=
      mul_le_mul_of_nonneg_left hδle (by positivity)
    have e : (2 : ℝ) ^ (s₁ + 1) * (2 / 2 ^ (n₁ + 1)) = 2 ^ (s₁ + 2) / 2 ^ (n₁ + 1) := by
      rw [pow_succ 2 (s₁ + 1)]; ring
    linarith
  have hk := kcover_card_le S x hS hm hwle hsep
  have hkR : (S.card : ℝ) ≤ 2 * Nat.fib (s₁ + 2 + 2) := by exact_mod_cast hk
  have hfib := fib_le_two_golden (s₁ + 2)
  have hφ : goldenRatio ^ (s₁ + 2) = goldenRatio ^ 2 * ((2 : ℝ) ^ s₁) ^ lg := by
    rw [pow_add, golden_pow_eq, mul_comm]
  have hmono : ((2 : ℝ) ^ s₁) ^ lg ≤ (w / δ) ^ lg :=
    Real.rpow_le_rpow (by positivity) hs₁a hlg0
  have hφ2 : goldenRatio ^ 2 ≤ 3 := by
    rw [Real.goldenRatio_sq]; have := Real.goldenRatio_lt_two; linarith
  have hpos : 0 ≤ ((2 : ℝ) ^ s₁) ^ lg := by positivity
  have h3 : goldenRatio ^ 2 * ((2 : ℝ) ^ s₁) ^ lg ≤ 3 * (w / δ) ^ lg :=
    mul_le_mul hφ2 hmono hpos (by norm_num)
  rw [hφ] at hfib
  linarith

/-! ## Exceptions through the polynomials of their cells -/

open Classical in
/-- The members of the cell `k` with an exception root in the cell. -/
noncomputable def excPolys (H n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (cellPolys H n k).filter fun f => ∃ x : ℝ, IsException H x ∧ ⌊(2 : ℝ) ^ n * x⌋₊ = k ∧
    (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2 = 0

theorem excPolys_subset (H n k : ℕ) : excPolys H n k ⊆ cellPolys H n k := by
  classical
  intro f hf
  unfold excPolys at hf
  exact (Finset.mem_filter.mp hf).1

/-- An exception root of each member of `excPolys`. -/
theorem exc_root (H n k : ℕ) : ∃ root : ℤ × ℤ × ℤ → ℝ, ∀ f ∈ excPolys H n k,
    IsException H (root f) ∧ ⌊(2 : ℝ) ^ n * root f⌋₊ = k ∧
      (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0 := by
  classical
  have h : ∀ f ∈ excPolys H n k, ∃ x : ℝ, IsException H x ∧ ⌊(2 : ℝ) ^ n * x⌋₊ = k ∧
      (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2 = 0 := fun f hf => (Finset.mem_filter.mp hf).2
  choose! root hroot using h
  exact ⟨root, hroot⟩

/-- **Leaf A for exceptions.**  The exceptions number at most `2 Σ_{k free} #excPolys k`. -/
theorem exceptions_ncard_le_exc (H n : ℕ) :
    (exceptions H).ncard ≤ 2 * ∑ k ∈ F n, (excPolys H n k).card := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset ℝ, E = (exceptions_finite H).toFinset := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ E ↔ IsException H x := fun x => by
    rw [hE, Set.Finite.mem_toFinset]; rfl
  let T : Finset (Σ _ : ℕ, ℤ × ℤ × ℤ) := (F n).sigma fun k => excPolys H n k
  let R : (Σ _ : ℕ, ℤ × ℤ × ℤ) → Finset ℝ := fun p =>
    {QuadTail.rootP p.2.1 p.2.2.1 p.2.2.2, QuadTail.rootM p.2.1 p.2.2.1 p.2.2.2}
  have hsub : E ⊆ T.biUnion R := by
    intro x hx
    have hx' := (hmem x).1 hx
    obtain ⟨f, hf, hfx⟩ := exists_cellPoly (n := n) hx'
    have hf1 : f.1 ≠ 0 := (mem_cellPolys.mp hf).1.ne'
    have hfe : f ∈ excPolys H n ⌊(2 : ℝ) ^ n * x⌋₊ :=
      Finset.mem_filter.mpr ⟨hf, x, hx', rfl, hfx⟩
    refine Finset.mem_biUnion.2 ⟨⟨⌊(2 : ℝ) ^ n * x⌋₊, f⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]; exact ⟨cell_mem_F hx' n, hfe⟩
    · show x ∈ ({QuadTail.rootP f.1 f.2.1 f.2.2, QuadTail.rootM f.1 f.2.1 f.2.2} : Finset ℝ)
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact QuadTail.root_cases f.1 f.2.1 f.2.2 hf1 x hfx
  calc (exceptions H).ncard = E.card := by rw [hE]; exact Set.ncard_eq_toFinset_card _ _
    _ ≤ (T.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T, (R p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, 2 := Finset.sum_le_sum fun p _ => Finset.card_le_two
    _ = 2 * T.card := by simp [mul_comm]
    _ = 2 * ∑ k ∈ F n, (excPolys H n k).card := by rw [Finset.card_sigma]

/-! ## Root separation inside one plane -/

/-- **Far separation.**  Two distinct members of a primitive plane `(p₁, p₂, q)` whose roots
have `|q x − p₂| ≥ Λ > 0` have roots at least `(q/H²)/(1 + |D'|/Λ²)` apart. -/
theorem far_sep {H : ℕ} {a b c a' b' c' p₁ p₂ q : ℤ} {x x' Λ : ℝ} (hq : 0 < q) (ha : 0 < a)
    (ha' : 0 < a') (haH : a ≤ H) (haH' : a' ≤ H) (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1)
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0)
    (hne : (a, b, c) ≠ (a', b', c'))
    (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hx' : (a' : ℝ) * x' ^ 2 + b' * x' + c' = 0)
    (hΛ : 0 < Λ) (hA : Λ ≤ |(q : ℝ) * x - p₂|) (hA' : Λ ≤ |(q : ℝ) * x' - p₂|) :
    (q : ℝ) / (H : ℝ) ^ 2 / (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2) ≤ |x - x'| := by
  have hs := slope_sep (H := H) hq ha ha' haH haH' hprim hp hp' h h' hne
  have o := plane_root_orth h hx
  have o' := plane_root_orth h' hx'
  have hA0 : (q : ℝ) * x - p₂ ≠ 0 := by intro h0; rw [h0, abs_zero] at hA; linarith
  have hA0' : (q : ℝ) * x' - p₂ ≠ 0 := by intro h0; rw [h0, abs_zero] at hA'; linarith
  have hd := slope_diff_le (a := (a : ℝ)) (a' := (a' : ℝ)) (by exact_mod_cast ha.ne')
    (by exact_mod_cast ha'.ne') hA0 hA0' o o'
  have hprod : Λ ^ 2 ≤ |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂)| := by
    rw [abs_mul, sq]; exact mul_le_mul hA hA' hΛ.le (abs_nonneg _)
  have hfrac : |(p₂ : ℝ) ^ 2 - p₁ * q| / |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂)| ≤
      |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
  have hK : 0 < 1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2 := by positivity
  rw [div_le_iff₀ hK]
  calc (q : ℝ) / (H : ℝ) ^ 2 ≤ |(b : ℝ) / a - b' / a'| := hs
    _ ≤ |x - x'| * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| /
          |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂)|) := hd
    _ ≤ |x - x'| * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2) := by gcongr

/-- **Inner separation.**  Two distinct members of a primitive plane with `|q x − p₂| ≤ α` and
`|q x² − p₁| ≥ β > 0` have roots at least `(q/H²) β²/(α² + |D'|)` apart. -/
theorem inner_sep {H : ℕ} {a b c a' b' c' p₁ p₂ q : ℤ} {x x' α β : ℝ} (hq : 0 < q)
    (ha : 0 < a) (ha' : 0 < a') (hbH : |b| ≤ H) (hbH' : |b'| ≤ H)
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1)
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0)
    (hne : (a, b, c) ≠ (a', b', c'))
    (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hx' : (a' : ℝ) * x' ^ 2 + b' * x' + c' = 0)
    (hα : 0 ≤ α) (hβ : 0 < β) (hA : |(q : ℝ) * x - p₂| ≤ α) (hA' : |(q : ℝ) * x' - p₂| ≤ α)
    (hB : β ≤ |(q : ℝ) * x ^ 2 - p₁|) (hB' : β ≤ |(q : ℝ) * x' ^ 2 - p₁|) :
    (q : ℝ) / (H : ℝ) ^ 2 * (β ^ 2 / (α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q|)) ≤ |x - x'| := by
  have o := plane_root_orth h hx
  have o' := plane_root_orth h' hx'
  have hB0 : (q : ℝ) * x ^ 2 - p₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hB; linarith
  have hB0' : (q : ℝ) * x' ^ 2 - p₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hB'; linarith
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have haR' : (a' : ℝ) ≠ 0 := by exact_mod_cast ha'.ne'
  have hb : b ≠ 0 := by
    intro hb0
    have hb0R : (b : ℝ) = 0 := by exact_mod_cast hb0
    have : (a : ℝ) * ((q : ℝ) * x ^ 2 - p₁) = 0 := by
      linear_combination o - ((q : ℝ) * x - p₂) * hb0R
    rcases mul_eq_zero.mp this with h1 | h1
    · exact haR h1
    · exact hB0 h1
  have hb' : b' ≠ 0 := by
    intro hb0
    have hb0R : (b' : ℝ) = 0 := by exact_mod_cast hb0
    have : (a' : ℝ) * ((q : ℝ) * x' ^ 2 - p₁) = 0 := by
      linear_combination o' - ((q : ℝ) * x' - p₂) * hb0R
    rcases mul_eq_zero.mp this with h1 | h1
    · exact haR' h1
    · exact hB0' h1
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hbR' : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'
  have e1 : (a : ℝ) / b = -((q : ℝ) * x - p₂) / ((q : ℝ) * x ^ 2 - p₁) := by
    rw [div_eq_div_iff hbR hB0]; linear_combination o
  have e1' : (a' : ℝ) / b' = -((q : ℝ) * x' - p₂) / ((q : ℝ) * x' ^ 2 - p₁) := by
    rw [div_eq_div_iff hbR' hB0']; linear_combination o'
  have hs := slope_sep_inv hq ha ha' hb hb' hbH hbH' hprim hp hp' h h' hne
  rw [e1, e1'] at hs
  have key : -((q : ℝ) * x - p₂) / ((q : ℝ) * x ^ 2 - p₁) -
      -((q : ℝ) * x' - p₂) / ((q : ℝ) * x' ^ 2 - p₁) =
      (x - x') * (((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂) - ((p₂ : ℝ) ^ 2 - p₁ * q)) /
        (((q : ℝ) * x ^ 2 - p₁) * ((q : ℝ) * x' ^ 2 - p₁)) := by
    rw [div_sub_div _ _ hB0 hB0', ← inner_slope_identity]
    ring
  rw [key, abs_div, abs_mul] at hs
  have h2 : |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂) - ((p₂ : ℝ) ^ 2 - p₁ * q)| ≤
      α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q| := by
    calc _ ≤ |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂)| + |(p₂ : ℝ) ^ 2 - p₁ * q| :=
          abs_sub _ _
      _ ≤ α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q| := by
          rw [abs_mul, sq]
          have := mul_le_mul hA hA' (abs_nonneg _) hα
          linarith
  have h3 : β ^ 2 ≤ |((q : ℝ) * x ^ 2 - p₁) * ((q : ℝ) * x' ^ 2 - p₁)| := by
    rw [abs_mul, sq]; exact mul_le_mul hB hB' hβ.le (abs_nonneg _)
  have h4 : |x - x'| * |((q : ℝ) * x - p₂) * ((q : ℝ) * x' - p₂) - ((p₂ : ℝ) ^ 2 - p₁ * q)| /
      |((q : ℝ) * x ^ 2 - p₁) * ((q : ℝ) * x' ^ 2 - p₁)| ≤
      |x - x'| * (α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q|) / β ^ 2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) h3
  rcases eq_or_lt_of_le (show 0 ≤ α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q| by positivity) with h0 | hpos
  · rw [← h0, div_zero, mul_zero]; exact abs_nonneg _
  · have h5 := hs.trans h4
    rw [le_div_iff₀ (by positivity)] at h5
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    linarith

/-! ## Helpers: `λ`-th powers and groups of separated members -/

theorem lg_le_one : lg ≤ 1 := logb_golden_le_one

theorem half_le_lg : 1 / 2 ≤ lg := half_le_logb_golden

theorem lg_pos : 0 < lg := lt_of_lt_of_le (by norm_num) half_le_lg

/-- `c^λ ≤ c` for `c ≥ 1`. -/
theorem rpow_lg_le_self {c : ℝ} (hc : 1 ≤ c) : c ^ lg ≤ c := by
  simpa using Real.rpow_le_rpow_of_exponent_le hc lg_le_one

/-- `(c y)^λ ≤ c y^λ` for `c ≥ 1`, `y ≥ 0`. -/
theorem mul_rpow_lg_le {c y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) : (c * y) ^ lg ≤ c * y ^ lg := by
  rw [Real.mul_rpow (by linarith) hy]
  exact mul_le_mul_of_nonneg_right (rpow_lg_le_self hc) (by positivity)

/-- `(1 + y)^λ ≤ 1 + y^λ`. -/
theorem one_add_rpow_lg_le {y : ℝ} (hy : 0 ≤ y) : (1 + y) ^ lg ≤ 1 + y ^ lg := by
  have h := Real.rpow_add_le_add_rpow (p := lg) zero_le_one hy lg_nonneg lg_le_one
  rwa [Real.one_rpow] at h

/-- The cell diameter for the exception roots. -/
theorem exc_diam {H n k : ℕ} (root : ℤ × ℤ × ℤ → ℝ) (hroot : ∀ f ∈ excPolys H n k,
    IsException H (root f) ∧ ⌊(2 : ℝ) ^ n * root f⌋₊ = k ∧
      (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0) :
    ∀ f ∈ excPolys H n k, ∀ g ∈ excPolys H n k, |root f - root g| ≤ 1 / 2 ^ n := by
  intro f hf g hg
  obtain ⟨⟨-, hf0, -⟩, hfk, -⟩ := hroot f hf
  obtain ⟨⟨-, hg0, -⟩, hgk, -⟩ := hroot g hg
  exact CubicCell.abs_sub_le_of_same_cell hg0.le hf0.le (hgk.trans hfk.symm)

/-- **A far group.**  Members of a plane cell with an exception root, `|q x − p₂| ≥ Λ`, roots
within `w`: at most `2 + 12 (w (H²/q) (1 + |D'|/Λ²))^λ` (`far_sep`, `kcover_rpow`). -/
theorem far_group {H n k : ℕ} {p₁ p₂ : ℤ} {q : ℕ} (hP : PlaneCell H n k p₁ p₂ q)
    (root : ℤ × ℤ × ℤ → ℝ) (hroot : ∀ f ∈ excPolys H n k,
      IsException H (root f) ∧ ⌊(2 : ℝ) ^ n * root f⌋₊ = k ∧
        (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0)
    (G : Finset (ℤ × ℤ × ℤ)) (hG : G ⊆ excPolys H n k) {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 ≤ w)
    (hfar : ∀ f ∈ G, Λ ≤ |(q : ℝ) * root f - p₂|)
    (hdiam : ∀ f ∈ G, ∀ g ∈ G, |root f - root g| ≤ w) :
    (G.card : ℝ) ≤
      2 + 12 * (w * ((H : ℝ) ^ 2 / q) * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2)) ^ lg := by
  classical
  obtain ⟨hq, hprim, -, hperp⟩ := hP
  rcases G.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hH : (0 : ℝ) < H := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp (excPolys_subset H n k (hG hf₀))
    have : (0 : ℤ) < H := ha.trans_le haH
    exact_mod_cast this
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (q : ℝ) / (H : ℝ) ^ 2 / (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2) :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hk := kcover_rpow G root (fun f hf => (hroot f (hG hf)).1) hδ0 hw hdiam ?_
  · have e : w / δ = w * ((H : ℝ) ^ 2 / q) * (1 + |(p₂ : ℝ) ^ 2 - p₁ * q| / Λ ^ 2) := by
      rw [hδ]; field_simp
    rw [e] at hk; exact hk
  · intro f hf g hg hfg
    have hf' := hG hf
    have hg' := hG hg
    obtain ⟨ha, haH, -, -, hpf, -⟩ := mem_cellPolys.mp (excPolys_subset H n k hf')
    obtain ⟨ha', haH', -, -, hpg, -⟩ := mem_cellPolys.mp (excPolys_subset H n k hg')
    have hs := far_sep (H := H) (q := (q : ℤ)) (x := root f) (x' := root g) hqZ ha ha' haH haH'
      hprim hpf hpg (hperp f (excPolys_subset H n k hf')) (hperp g (excPolys_subset H n k hg'))
      (fun h => hfg h) (hroot f hf').2.2 (hroot g hg').2.2 hΛ
      (by simp only [Int.cast_natCast]; exact hfar f hf)
      (by simp only [Int.cast_natCast]; exact hfar g hg)
    simp only [Int.cast_natCast] at hs
    rw [hδ]; exact hs

/-- **A near group.**  Members of a plane cell with an exception root, `|q x − p₂| ≤ α`
(`α² ≤ |D'|/4`, `2 q α ≤ |D'|/4`), roots within `w`: at most
`2 + 12 (w · 5 H² q/|D'|)^λ` (`inner_sep`, `kcover_rpow`). -/
theorem near_group {H n k : ℕ} {p₁ p₂ : ℤ} {q : ℕ} (hP : PlaneCell H n k p₁ p₂ q)
    (root : ℤ × ℤ × ℤ → ℝ) (hroot : ∀ f ∈ excPolys H n k,
      IsException H (root f) ∧ ⌊(2 : ℝ) ^ n * root f⌋₊ = k ∧
        (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0)
    (G : Finset (ℤ × ℤ × ℤ)) (hG : G ⊆ excPolys H n k) {α w : ℝ} (hα : 0 ≤ α) (hw : 0 ≤ w)
    (hα1 : α ^ 2 ≤ |(p₂ : ℝ) ^ 2 - p₁ * q| / 4) (hα2 : 2 * q * α ≤ |(p₂ : ℝ) ^ 2 - p₁ * q| / 4)
    (hnear : ∀ f ∈ G, |(q : ℝ) * root f - p₂| ≤ α)
    (hdiam : ∀ f ∈ G, ∀ g ∈ G, |root f - root g| ≤ w) :
    (G.card : ℝ) ≤ 2 + 12 * (w * (5 * (H : ℝ) ^ 2 * q / |(p₂ : ℝ) ^ 2 - p₁ * q|)) ^ lg := by
  classical
  obtain ⟨hq, hprim, hD, hperp⟩ := hP
  rcases G.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hH : (0 : ℝ) < H := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp (excPolys_subset H n k (hG hf₀))
    have : (0 : ℤ) < H := ha.trans_le haH
    exact_mod_cast this
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD0 : 0 < AD := by
    rw [hAD]; apply abs_pos.mpr
    have : ((p₂ ^ 2 - p₁ * q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast at this; exact this
  rw [← hAD] at hα1 hα2 ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = AD / (5 * q * (H : ℝ) ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hk := kcover_rpow G root (fun f hf => (hroot f (hG hf)).1) hδ0 hw hdiam ?_
  · have e : w / δ = w * (5 * (H : ℝ) ^ 2 * q / AD) := by
      rw [hδ]; field_simp
    rw [e] at hk; exact hk
  · -- the lower bound `|q x² − p₁| ≥ |D'|/(2q)` on the near group
    have hβ : ∀ f ∈ G, AD / (2 * q) ≤ |(q : ℝ) * root f ^ 2 - p₁| := by
      intro f hf
      obtain ⟨⟨-, hx0, hx1, -⟩, -, -⟩ := hroot f (hG hf)
      have hA := hnear f hf
      have e : ((p₂ : ℝ) ^ 2 - p₁ * q) = (q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁) +
          (((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)) := by ring
      have t1 : AD ≤ |(q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁)| +
          |((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)| := by
        rw [hAD, e]; exact abs_add_le _ _
      have t2 : |((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)| ≤
          α ^ 2 + 2 * q * α := by
        have hx1' : root f ≤ 1 := hx1.le
        calc _ ≤ |((q : ℝ) * root f - p₂) ^ 2| + |2 * q * root f * ((q : ℝ) * root f - p₂)| :=
              abs_sub _ _
          _ = |(q : ℝ) * root f - p₂| ^ 2 + 2 * q * root f * |(q : ℝ) * root f - p₂| := by
              rw [abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * q * root f)]
          _ ≤ α ^ 2 + 2 * q * 1 * α := by gcongr
          _ = α ^ 2 + 2 * q * α := by ring
      have t3 : AD / 2 ≤ |(q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁)| := by linarith
      rw [abs_mul, abs_of_pos hqR] at t3
      rw [div_le_iff₀ (by positivity)]
      linarith
    intro f hf g hg hfg
    have hf' := hG hf
    have hg' := hG hg
    obtain ⟨ha, -, hb, -, hpf, -⟩ := mem_cellPolys.mp (excPolys_subset H n k hf')
    obtain ⟨ha', -, hb', -, hpg, -⟩ := mem_cellPolys.mp (excPolys_subset H n k hg')
    have hs := inner_sep (H := H) (q := (q : ℤ)) (x := root f) (x' := root g)
      (α := α) (β := AD / (2 * q)) hqZ ha ha' hb hb'
      hprim hpf hpg (hperp f (excPolys_subset H n k hf')) (hperp g (excPolys_subset H n k hg'))
      (fun h => hfg h) (hroot f hf').2.2 (hroot g hg').2.2 hα (by positivity)
      (by simp only [Int.cast_natCast]; exact hnear f hf)
      (by simp only [Int.cast_natCast]; exact hnear g hg)
      (by simp only [Int.cast_natCast]; exact hβ f hf)
      (by simp only [Int.cast_natCast]; exact hβ g hg)
    simp only [Int.cast_natCast] at hs
    rw [← hAD] at hs
    refine le_trans ?_ hs
    have hnum : α ^ 2 + AD ≤ 5 * AD / 4 := by linarith
    rw [hδ]
    calc AD / (5 * q * (H : ℝ) ^ 2) = (q : ℝ) / (H : ℝ) ^ 2 * ((AD / (2 * q)) ^ 2 / (5 * AD / 4)) := by
          field_simp; ring
      _ ≤ (q : ℝ) / (H : ℝ) ^ 2 * ((AD / (2 * q)) ^ 2 / (α ^ 2 + AD)) := by
          gcongr

/-- `(64 y s²)^λ ≤ 64 y^λ s` for `0 < s ≤ 1`. -/
theorem annulus_rpow_le {y s : ℝ} (hy : 0 ≤ y) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (64 * y * s ^ 2) ^ lg ≤ 64 * y ^ lg * s := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hy]
  have h1 : (64 : ℝ) ^ lg ≤ 64 := rpow_lg_le_self (by norm_num)
  have h2 : (s ^ 2) ^ lg ≤ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    have := Real.rpow_le_rpow_of_exponent_ge hs0 hs1
      (show (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * lg by push_cast; linarith [half_le_lg])
    simpa using this
  have hy0 : 0 ≤ y ^ lg := by positivity
  calc (64 : ℝ) ^ lg * y ^ lg * (s ^ 2) ^ lg ≤ 64 * y ^ lg * s := by gcongr
    _ = 64 * y ^ lg * s := rfl

/-! ## One plane cell: the exceptions -/

/-- **Plane bound (P2) for exceptions.**  A plane cell holds at most
`4 + 24 (1 + 64 H² q/(2^n |D'|))^(log₂ φ)` members with an exception root: the near group
(`|q x − p₂| < α`) has roots `|D'|/(5 q H²)` apart (`inner_sep`), the far group
`(q/H²)/(5 + 64 q²/|D'|)` apart (`far_sep`), both inside the cell (`kcover_rpow`).
Proved lap 35 (`far_group`, `near_group`). -/
theorem plane_exc_B {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) {p₁ p₂ : ℤ} {q : ℕ}
    (hP : PlaneCell H n k p₁ p₂ q) :
    ((excPolys H n k).card : ℝ) ≤
      4 + 24 * (1 + 64 * (H : ℝ) ^ 2 * q / (2 ^ n * |(p₂ : ℝ) ^ 2 - p₁ * q|)) ^ lg := by
  classical
  obtain ⟨root, hroot⟩ := exc_root H n k
  have hP' := hP
  obtain ⟨hq, hprim, hD, hperp⟩ := hP'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD0 : 0 < AD := by
    rw [hAD]; apply abs_pos.mpr
    have : ((p₂ ^ 2 - p₁ * q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast at this; exact this
  rw [← hAD]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min (Real.sqrt AD / 2) (AD / (8 * q)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]; apply lt_min
    · have := Real.sqrt_pos.mpr hAD0; positivity
    · positivity
  have hα1 : α ≤ Real.sqrt AD / 2 := by rw [hα]; exact min_le_left _ _
  have hα2 : α ≤ AD / (8 * q) := by rw [hα]; exact min_le_right _ _
  have hαsq : α ^ 2 ≤ AD / 4 := by
    have h := pow_le_pow_left₀ hα0.le hα1 2
    rw [div_pow, Real.sq_sqrt hAD0.le] at h; linarith
  have hqα : 2 * q * α ≤ AD / 4 := by
    have := mul_le_mul_of_nonneg_left hα2 (show (0 : ℝ) ≤ 2 * q by positivity)
    have e : (2 * q : ℝ) * (AD / (8 * q)) = AD / 4 := by field_simp; ring
    linarith
  have hratio : AD / α ^ 2 ≤ 4 + 64 * (q : ℝ) ^ 2 / AD := by
    rcases min_cases (Real.sqrt AD / 2) (AD / (8 * q)) with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [← hα] at hm
      rw [hm, div_pow, Real.sq_sqrt hAD0.le]
      have e : AD / (AD / 2 ^ 2) = 4 := by
        rw [eq_comm, eq_div_iff (by positivity)]; ring
      rw [e]
      have : 0 ≤ 64 * (q : ℝ) ^ 2 / AD := by positivity
      linarith
    · rw [← hα] at hm
      rw [hm]
      have e : AD / (AD / (8 * q)) ^ 2 = 64 * (q : ℝ) ^ 2 / AD := by field_simp; ring
      rw [e]; linarith
  have hdiam := exc_diam root hroot
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hsplit := Finset.card_filter_add_card_filter_not (s := excPolys H n k)
    (fun f => α ≤ |(q : ℝ) * root f - p₂|)
  have hG1 := far_group hP root hroot ((excPolys H n k).filter fun f => α ≤ |(q : ℝ) * root f - p₂|)
    (Finset.filter_subset _ _) hα0 (w := 1 / 2 ^ n) (by positivity)
    (fun f hf => (Finset.mem_filter.mp hf).2)
    (fun f hf g hg => hdiam f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1)
  have hG2 := near_group hP root hroot
    ((excPolys H n k).filter fun f => ¬ α ≤ |(q : ℝ) * root f - p₂|)
    (Finset.filter_subset _ _) hα0.le (w := 1 / 2 ^ n) (by positivity) (by rw [← hAD]; exact hαsq)
    (by rw [← hAD]; exact hqα) (fun f hf => (not_le.mp (Finset.mem_filter.mp hf).2).le)
    (fun f hf g hg => hdiam f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1)
  rw [← hAD] at hG1 hG2
  have hu1 : 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + AD / α ^ 2) ≤ 1 + B := by
    calc 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + AD / α ^ 2) ≤
          1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + (4 + 64 * (q : ℝ) ^ 2 / AD)) := by gcongr
      _ = 5 * (H : ℝ) ^ 2 / (q * 2 ^ n) + B := by rw [hB]; field_simp; ring
      _ ≤ 1 + B := by
          have : 5 * (H : ℝ) ^ 2 / (q * 2 ^ n) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith
  have hu2 : 1 / 2 ^ n * (5 * (H : ℝ) ^ 2 * q / AD) ≤ 1 + B := by
    have e : 1 / 2 ^ n * (5 * (H : ℝ) ^ 2 * q / AD) = 5 / 64 * B := by rw [hB]; field_simp
    rw [e]; linarith
  have hr1 := Real.rpow_le_rpow (by positivity) hu1 lg_nonneg
  have hr2 := Real.rpow_le_rpow (by positivity) hu2 lg_nonneg
  have hsum : ((excPolys H n k).card : ℝ) =
      (((excPolys H n k).filter fun f => α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) +
      (((excPolys H n k).filter fun f => ¬ α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [← hB]
  linarith

/-- **Plane bound (P3) for exceptions, far form.**  If every point of the cell has
`|q 2^n x − 2^n p₂| ≥ v > 0`, the cell holds at most
`2 + 12 (1 + H² |D'| 2^n/(q v²))^(log₂ φ)` members with an exception root (one group, roots
`(q/H²)/(1 + |D'| 4^n/v²)` apart, `far_sep`).  Proved lap 35. -/
theorem plane_exc_far {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) {p₁ p₂ : ℤ} {q : ℕ}
    (hP : PlaneCell H n k p₁ p₂ q) {v : ℝ} (hv : 0 < v)
    (hfar : ∀ x : ℝ, 0 < x → ⌊(2 : ℝ) ^ n * x⌋₊ = k →
      v ≤ |(q : ℝ) * (2 ^ n * x) - 2 ^ n * p₂|) :
    ((excPolys H n k).card : ℝ) ≤
      2 + 12 * (1 + (H : ℝ) ^ 2 * |(p₂ : ℝ) ^ 2 - p₁ * q| * 2 ^ n / (q * v ^ 2)) ^ lg := by
  classical
  obtain ⟨root, hroot⟩ := exc_root H n k
  have hq := hP.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hG := far_group hP root hroot (excPolys H n k) (subset_refl _) (Λ := v / 2 ^ n)
    (by positivity) (w := 1 / 2 ^ n) (by positivity) ?_ (exc_diam root hroot)
  · obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
    rw [← hAD] at hG ⊢
    have hAD0 : 0 ≤ AD := by rw [hAD]; positivity
    have hu : 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + AD / (v / 2 ^ n) ^ 2) ≤
        1 + (H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2) := by
      have e : 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + AD / (v / 2 ^ n) ^ 2) =
          (H : ℝ) ^ 2 / (q * 2 ^ n) + (H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2) := by
        field_simp
      rw [e]
      have : (H : ℝ) ^ 2 / (q * 2 ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hu lg_nonneg
    linarith
  · intro f hf
    obtain ⟨⟨-, hx0, -⟩, hxk, -⟩ := hroot f hf
    have hv' := hfar _ hx0 hxk
    have e2 : (q : ℝ) * (2 ^ n * root f) - 2 ^ n * p₂ = 2 ^ n * ((q : ℝ) * root f - p₂) := by
      ring
    rw [e2, abs_mul, abs_of_pos hp] at hv'
    rw [div_le_iff₀ hp]
    linarith

set_option maxHeartbeats 1000000 in
/-- **Plane bound (P1) for exceptions.**  For `H ≤ 2^h` a plane cell holds at most
`14 h + 80 + 1600 (H²/q)^(log₂ φ)` members with an exception root.  Paper proof: if
`|D'| ≥ 16 q²` then `plane_exc_B` gives `≤ 34`.  Else `α = |D'|/(8q)`; the near group lies within
`α/q` of `p₂/q`, roots `|D'|/(5 q H²)` apart: ratio `≤ 5H²/(4q)`.  The far group in 4-adic annuli
`4^i α ≤ |q x − p₂| < 4^(i+1) α`, `i < h + 4`: diameter `≤ min (8·4^i α/q, 2^-n)`, separation
`(q/H²)/(1 + |D'|/(16^i α²))`, ratio `≤ 1/16 + 64 H²/(q 4^i)`; the rest (`|q x − p₂| ≥ 4^(h+4) α`)
has ratio `≤ 1/8` (`q ≤ 12 H²` when the cell has three members, `plane_cell_q`).  Sum with
`(a + b)^λ ≤ a^λ + b^λ` and `4^(iλ) ≥ 2^i`.  Proved lap 35 (each annulus `≤ 14 + 768 X 2^-i`,
`X = (H²/q)^λ`; near group `≤ 2 + 15 X`; rest `≤ 14`). -/
theorem plane_exc_q {H n k h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h) {p₁ p₂ : ℤ}
    {q : ℕ} (hP : PlaneCell H n k p₁ p₂ q) :
    ((excPolys H n k).card : ℝ) ≤ 14 * h + 80 + 1600 * ((H : ℝ) ^ 2 / q) ^ lg := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((H : ℝ) ^ 2 / q) ^ lg := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  by_cases hs3 : (cellPolys H n k).card ≤ 2
  · have h1 : (excPolys H n k).card ≤ 2 :=
      (Finset.card_le_card (excPolys_subset H n k)).trans hs3
    have : ((excPolys H n k).card : ℝ) ≤ 2 := by exact_mod_cast h1
    linarith
  push Not at hs3
  have hq12N : q ≤ 12 * H ^ 2 := by
    have h1 := plane_cell_q hP
    have h2 : 3 * q ≤ 2 * q + 12 * H ^ 2 := le_trans (Nat.mul_le_mul_right q hs3) h1
    omega
  have hq12 : (q : ℝ) ≤ 12 * (H : ℝ) ^ 2 := by exact_mod_cast hq12N
  obtain ⟨root, hroot⟩ := exc_root H n k
  have hP' := hP
  obtain ⟨hq, hprim, hD, hperp⟩ := hP'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD1 : 1 ≤ AD := by
    rw [hAD]
    have h1 : (1 : ℤ) ≤ |p₂ ^ 2 - p₁ * q| := Int.one_le_abs hD
    have h2 : (1 : ℝ) ≤ ((|p₂ ^ 2 - p₁ * q| : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  have hAD0 : 0 < AD := by linarith
  by_cases hbig : 16 * (q : ℝ) ^ 2 ≤ AD
  · have hB := plane_exc_B hn hP
    rw [← hAD] at hB
    have hu0 : 0 ≤ 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by positivity
    have hu : 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 16 * (H : ℝ) ^ 2 * (16 * (q : ℝ) ^ 2) ≤ 2 ^ n * AD :=
        mul_le_mul hHn hbig (by positivity) hp.le
      have h2 : (H : ℝ) ^ 2 * q ≤ (H : ℝ) ^ 2 * q ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have hr : (1 + 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD)) ^ lg ≤ 5 / 4 :=
      (rpow_lg_le_self (by linarith)).trans (by linarith)
    linarith
  push Not at hbig
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = AD / (8 * q) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαsq : α ^ 2 ≤ AD / 4 := by
    rw [hα, div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hqα : 2 * q * α ≤ AD / 4 := by
    rw [hα]; field_simp; ring_nf; exact le_refl _
  have hdiam := exc_diam root hroot
  -- the groups
  obtain ⟨t, ht⟩ : ∃ t : ℤ × ℤ × ℤ → ℝ, t = fun f => |(q : ℝ) * root f - p₂| := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (ℤ × ℤ × ℤ), N = (excPolys H n k).filter fun f => t f < α :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset (ℤ × ℤ × ℤ),
      R = (excPolys H n k).filter fun f => (4 : ℝ) ^ (h + 4) * α ≤ t f := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Finset (ℤ × ℤ × ℤ), A = fun i =>
      (excPolys H n k).filter fun f => (4 : ℝ) ^ i * α ≤ t f ∧ t f < (4 : ℝ) ^ (i + 1) * α :=
    ⟨_, rfl⟩
  have hcover : excPolys H n k ⊆ (N ∪ R) ∪ (Finset.range (h + 4)).biUnion A := by
    intro f hf
    by_cases h1 : t f < α
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
        rw [hN]; exact Finset.mem_filter.mpr ⟨hf, h1⟩))
    by_cases h2 : (4 : ℝ) ^ (h + 4) * α ≤ t f
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
        rw [hR]; exact Finset.mem_filter.mpr ⟨hf, h2⟩))
    push Not at h1 h2
    have hex : ∃ i : ℕ, t f < (4 : ℝ) ^ (i + 1) * α := ⟨h + 3, h2⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = Nat.find hex := ⟨_, rfl⟩
    have hspec : t f < (4 : ℝ) ^ (i₀ + 1) * α := by rw [hi₀]; exact Nat.find_spec hex
    have hle : i₀ ≤ h + 3 := by rw [hi₀]; exact Nat.find_min' hex h2
    have hlo : (4 : ℝ) ^ i₀ * α ≤ t f := by
      rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
      · rw [h0, pow_zero, one_mul]; exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, i₀ = j + 1 := ⟨i₀ - 1, by omega⟩
        have := Nat.find_min hex (show j < Nat.find hex by omega)
        exact not_lt.mp this
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₀, ?_, ?_⟩)
    · rw [Finset.mem_range]; omega
    · rw [hA]; exact Finset.mem_filter.mpr ⟨hf, hlo, hspec⟩
  have hcard : (excPolys H n k).card ≤ N.card + R.card + ∑ i ∈ Finset.range (h + 4), (A i).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
  have hcardR : ((excPolys H n k).card : ℝ) ≤
      N.card + R.card + ∑ i ∈ Finset.range (h + 4), ((A i).card : ℝ) := by
    exact_mod_cast hcard
  -- the near group
  have hNb : (N.card : ℝ) ≤ 2 + 15 * X := by
    have hsub : N ⊆ excPolys H n k := by rw [hN]; exact Finset.filter_subset _ _
    have hnear : ∀ f ∈ N, |(q : ℝ) * root f - p₂| ≤ α := by
      intro f hf
      rw [hN, Finset.mem_filter] at hf
      have := hf.2; rw [ht] at this; exact this.le
    have hdN : ∀ f ∈ N, ∀ g ∈ N, |root f - root g| ≤ 2 * α / q := by
      intro f hf g hg
      have a1 := hnear f hf
      have a2 := hnear g hg
      rw [le_div_iff₀ hqR]
      have e : (root f - root g) * q = ((q : ℝ) * root f - p₂) - ((q : ℝ) * root g - p₂) := by ring
      calc |root f - root g| * q = |(root f - root g) * q| := by
            rw [abs_mul, abs_of_pos hqR]
        _ = |((q : ℝ) * root f - p₂) - ((q : ℝ) * root g - p₂)| := by rw [e]
        _ ≤ |(q : ℝ) * root f - p₂| + |(q : ℝ) * root g - p₂| := abs_sub _ _
        _ ≤ 2 * α := by linarith
    have hg := near_group hP root hroot N hsub hα0.le (w := 2 * α / q) (by positivity)
      (by rw [← hAD]; exact hαsq) (by rw [← hAD]; exact hqα) hnear hdN
    rw [← hAD] at hg
    have e : 2 * α / q * (5 * (H : ℝ) ^ 2 * q / AD) = 5 / 4 * ((H : ℝ) ^ 2 / q) := by
      rw [hα]; field_simp; ring
    rw [e] at hg
    have := mul_rpow_lg_le (show (1 : ℝ) ≤ 5 / 4 by norm_num)
      (show 0 ≤ (H : ℝ) ^ 2 / q by positivity)
    rw [← hX] at this
    linarith
  -- the rest
  have hRb : (R.card : ℝ) ≤ 14 := by
    have hsub : R ⊆ excPolys H n k := by rw [hR]; exact Finset.filter_subset _ _
    have hP2 : (0 : ℝ) < 2 ^ h := by positivity
    have hHP : (H : ℝ) ≤ 2 ^ h := by exact_mod_cast hH
    have e4 : (4 : ℝ) ^ (h + 4) = 256 * ((2 : ℝ) ^ h) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    have hc0 : (0 : ℝ) < (4 : ℝ) ^ (h + 4) := by positivity
    have hg := far_group hP root hroot R hsub (Λ := (4 : ℝ) ^ (h + 4) * α) (by positivity)
      (w := 1 / 2 ^ n) (by positivity)
      (fun f hf => by rw [hR, Finset.mem_filter] at hf; have := hf.2; rw [ht] at this; exact this)
      (fun f hf g hg => hdiam f (hsub hf) g (hsub hg))
    rw [← hAD] at hg
    have hq2 : 64 * (q : ℝ) ^ 2 ≤ ((4 : ℝ) ^ (h + 4)) ^ 2 := by
      rw [e4]
      have h1 : (q : ℝ) ≤ 12 * ((2 : ℝ) ^ h) ^ 2 := by
        have : (H : ℝ) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := pow_le_pow_left₀ (by positivity) hHP 2
        linarith
      have h2 : (q : ℝ) ^ 2 ≤ (12 * ((2 : ℝ) ^ h) ^ 2) ^ 2 := pow_le_pow_left₀ hqR.le h1 2
      nlinarith [pow_pos hP2 4]
    have hfrac : AD / ((4 : ℝ) ^ (h + 4) * α) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hα]
      have e : ((4 : ℝ) ^ (h + 4) * (AD / (8 * q))) ^ 2 =
          ((4 : ℝ) ^ (h + 4)) ^ 2 * AD ^ 2 / (64 * (q : ℝ) ^ 2) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have h1 : AD * (64 * (q : ℝ) ^ 2) ≤ AD * ((4 : ℝ) ^ (h + 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left hq2 hAD0.le
      have h2 : AD * ((4 : ℝ) ^ (h + 4)) ^ 2 ≤ AD ^ 2 * ((4 : ℝ) ^ (h + 4)) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      linarith
    have hu : 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) * (1 + AD / ((4 : ℝ) ^ (h + 4) * α) ^ 2) ≤ 1 := by
      have h1 : 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) ≤ 1 / 16 := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2 : 0 ≤ 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) := by positivity
      nlinarith
    have hr := Real.rpow_le_one (by positivity) hu lg_nonneg
    linarith
  -- the annuli
  have hAb : ∀ i ∈ Finset.range (h + 4), ((A i).card : ℝ) ≤ 14 + 768 * X * (1 / 2) ^ i := by
    intro i _
    have hsub : A i ⊆ excPolys H n k := by rw [hA]; exact Finset.filter_subset _ _
    have hc0 : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
    have hmem : ∀ f ∈ A i, (4 : ℝ) ^ i * α ≤ |(q : ℝ) * root f - p₂| ∧
        |(q : ℝ) * root f - p₂| < (4 : ℝ) ^ (i + 1) * α := by
      intro f hf
      rw [hA, Finset.mem_filter] at hf
      have := hf.2; rw [ht] at this; exact this
    have hdA : ∀ f ∈ A i, ∀ g ∈ A i, |root f - root g| ≤
        min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) := by
      intro f hf g hg
      refine le_min (hdiam f (hsub hf) g (hsub hg)) ?_
      have a1 := (hmem f hf).2
      have a2 := (hmem g hg).2
      rw [le_div_iff₀ hqR]
      have e : (root f - root g) * q = ((q : ℝ) * root f - p₂) - ((q : ℝ) * root g - p₂) := by ring
      have e4 : (4 : ℝ) ^ (i + 1) = 4 * 4 ^ i := by ring
      calc |root f - root g| * q = |(root f - root g) * q| := by
            rw [abs_mul, abs_of_pos hqR]
        _ = |((q : ℝ) * root f - p₂) - ((q : ℝ) * root g - p₂)| := by rw [e]
        _ ≤ |(q : ℝ) * root f - p₂| + |(q : ℝ) * root g - p₂| := abs_sub _ _
        _ ≤ 8 * (4 : ℝ) ^ i * α := by rw [e4] at a1 a2; linarith
    have hg := far_group hP root hroot (A i) hsub (Λ := (4 : ℝ) ^ i * α) (by positivity)
      (w := min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q)) (le_min (by positivity) (by positivity))
      (fun f hf => (hmem f hf).1) hdA
    rw [← hAD] at hg
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 / 2 : ℝ) ^ i := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hs4 : s ^ 2 * (4 : ℝ) ^ i = 1 := by
      rw [hs, ← pow_mul, mul_comm i 2, pow_mul, ← mul_pow]; norm_num
    have hu : min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) *
        (1 + AD / ((4 : ℝ) ^ i * α) ^ 2) ≤ 1 + 64 * ((H : ℝ) ^ 2 / q) * s ^ 2 := by
      have hm1 := min_le_left (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q)
      have hm2 := min_le_right (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q)
      have hm0 : 0 ≤ min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) :=
        le_min (by positivity) (by positivity)
      have t1 : min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) ≤ 1 := by
        calc _ ≤ 1 / 2 ^ n * ((H : ℝ) ^ 2 / q) := by gcongr
          _ ≤ 1 := by
            rw [div_mul_div_comm, one_mul, div_le_one (by positivity)]
            nlinarith
      have t2 : min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) *
          (AD / ((4 : ℝ) ^ i * α) ^ 2) ≤ 64 * ((H : ℝ) ^ 2 / q) * s ^ 2 := by
        calc _ ≤ 8 * (4 : ℝ) ^ i * α / q * ((H : ℝ) ^ 2 / q) * (AD / ((4 : ℝ) ^ i * α) ^ 2) := by
              gcongr
          _ = 64 * ((H : ℝ) ^ 2 / q) / (4 : ℝ) ^ i := by
              rw [hα]; field_simp; ring
          _ = 64 * ((H : ℝ) ^ 2 / q) * s ^ 2 := by
              rw [show s ^ 2 = 1 / (4 : ℝ) ^ i by rw [eq_div_iff hc0.ne']; exact hs4]; ring
      have e : min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) *
          (1 + AD / ((4 : ℝ) ^ i * α) ^ 2) =
          min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) +
          min (1 / 2 ^ n) (8 * (4 : ℝ) ^ i * α / q) * ((H : ℝ) ^ 2 / q) *
            (AD / ((4 : ℝ) ^ i * α) ^ 2) := by ring
      rw [e]; linarith
    have hr1 := Real.rpow_le_rpow (by positivity) hu lg_nonneg
    have hr2 := one_add_rpow_lg_le (show 0 ≤ 64 * ((H : ℝ) ^ 2 / q) * s ^ 2 by positivity)
    have hr3 := annulus_rpow_le (show 0 ≤ (H : ℝ) ^ 2 / q by positivity) hs0 hs1
    rw [← hX] at hr3
    rw [← hs]
    linarith
  have hsumA : ∑ i ∈ Finset.range (h + 4), ((A i).card : ℝ) ≤ 14 * h + 56 + 1536 * X := by
    calc ∑ i ∈ Finset.range (h + 4), ((A i).card : ℝ) ≤
          ∑ i ∈ Finset.range (h + 4), (14 + 768 * X * (1 / 2 : ℝ) ^ i) := Finset.sum_le_sum hAb
      _ = 14 * ((h : ℝ) + 4) + 768 * X * ∑ i ∈ Finset.range (h + 4), (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum]
          simp only [nsmul_eq_mul]; push_cast; ring
      _ ≤ 14 * ((h : ℝ) + 4) + 768 * X * 2 := by
          gcongr; exact sum_geometric_two_le _
      _ = 14 * h + 56 + 1536 * X := by ring
  linarith

/-! ## A cell with many exceptions has a normal; the union count -/

/-- The threshold for a cell of level `E`. -/
noncomputable def Vexc (h : ℕ) (E : ℝ) : ℝ := 14 * h + 81 + 1600 * E ^ lg

/-- **A cell with many exceptions has a normal.**  If the cell holds at least `Vexc h E`
members with an exception root (`E ≥ 64`, above the rank-three bound), it is a plane cell whose
normal has `E q ≤ H²`, `E |D| 2^n ≤ 64 H² q`, and `2^n p₂/q` within `1/2 + 8 H²/(q E)` of the
cell's centre: the contrapositives of `plane_exc_q`, `plane_exc_B`, `plane_exc_far`, with
`(1 + E)^λ ≤ 1 + E^λ`.  Proved lap 35. -/
theorem big_exc_normal {H n k h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hk : k < 2 ^ n)
    (hH : H ≤ 2 ^ h) {E : ℝ} (hE : 64 ≤ E) (h3 : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc h E)
    (hs : Vexc h E ≤ (excPolys H n k).card) :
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
  rcases cell_trichotomy (k := k) hn with h1 | h3' | ⟨p₁, p₂, q, hP⟩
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

open Classical in
/-- The cells of depth `n` holding at least `Vexc h E` members with an exception root. -/
noncomputable def excCells (H n h : ℕ) (E : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun k => Vexc h E ≤ (excPolys H n k).card

/-- **The union count for exceptions.**  The cells of level `E` number at most
`2^14 (9T + 1) H⁶/(2^n E³)` (the proof of `bigCells_card_le` with `Q = H²/E`,
`c = 64 H²/(2^n E)`, `R = 8 H²/E`).  Proved lap 35. -/
theorem excCells_card_le {H n h T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h) {E : ℝ}
    (hE : 64 ≤ E) (h3 : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc h E)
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
    obtain ⟨q, p₂, D, h1, h2, h3, h4, h5, h6, h7⟩ := big_exc_normal hn hk.1 hH hE h3 hk.2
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

/-! ## The count and the cap -/

/-- Telescoping: `min s (V J) ≤ V 0 + Σ_{j < J} (V (j+1) − V j) 1[V j ≤ s]`. -/
theorem telescope_le (V : ℕ → ℝ) (hV : Monotone V) (s : ℝ) (J : ℕ) :
    min s (V J) ≤ V 0 + ∑ j ∈ Finset.range J, (V (j + 1) - V j) * (if V j ≤ s then 1 else 0) := by
  induction J with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact min_le_right _ _
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases hJ : V J ≤ s
    · rw [if_pos hJ, mul_one]
      have h1 : min s (V J) = V J := min_eq_right hJ
      have h2 : min s (V (J + 1)) ≤ V (J + 1) := min_le_right _ _
      linarith
    · rw [if_neg hJ, mul_zero, add_zero]
      push Not at hJ
      have h1 : min s (V (J + 1)) = s := min_eq_left (hJ.le.trans (hV (Nat.le_succ J)))
      have h2 : min s (V J) = s := min_eq_left hJ.le
      linarith

set_option maxHeartbeats 1000000 in
/-- **The count below the cap.**  Dyadic layer cake over the levels `E₀ 2^j`:
`#exceptions ≤ 2 (Vexc h E₀ fib (n + 2) + 2^26 (9T + 1) H⁶ E₀^λ/(2^n E₀³))`.
Proved lap 35 (`telescope_le`; increments `≤ 1600 E₀^λ 2^j`, levels `≤ excCells`). -/
theorem exceptions_le_K {H n h T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) {E₀ : ℝ} (hE₀ : 64 ≤ E₀)
    (h3 : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc h E₀) :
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
    have h3j : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc h (E₀ * 2 ^ j) := by
      have := hVmono (Nat.zero_le j); rw [hV0] at this; rw [hVdef] at this; linarith
    have hc2 := excCells_card_le hn hH (le_trans hE₀ (hEj j)) h3j hT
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

/-- The exponent arithmetic of `kCapMark`: with `κ (1 − λ) = 3 − e`, `a λ = 3 − κ` and
`1/k ≤ e(3 − λ − λ²) − 3λ(4 − 3λ)`, the plane term has exponent at most `e`. -/
theorem kcap_exponent {l e κ a : ℝ} {k : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hk0 : 0 < k)
    (hκ : κ * (1 - l) = 3 - e) (ha : a * l = 3 - κ)
    (hkS : 1 / k ≤ e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l)) :
    6 - κ + a * (l - 3) + 4 / k ≤ e := by
  have key : (e - 6 + κ - a * (l - 3)) * (l * (1 - l)) =
      e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l) := by
    linear_combination (2 * l - 3) * hκ - (l - 3) * (1 - l) * ha
  have hll : 0 < l * (1 - l) := mul_pos hl0 (by linarith)
  have h4 : 4 / k * (l * (1 - l)) ≤ 1 / k := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk0]
    nlinarith [sq_nonneg (2 * l - 1)]
  have e1 : (e - 6 + κ - a * (l - 3) - 4 / k) * (l * (1 - l)) =
      e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l) - 4 / k * (l * (1 - l)) := by
    rw [← key]; ring
  have hpos : 0 ≤ (e - 6 + κ - a * (l - 3) - 4 / k) * (l * (1 - l)) := by
    rw [e1]; linarith
  have := (mul_nonneg_iff_of_pos_right hll).mp hpos
  linarith

set_option maxHeartbeats 4000000 in
/-- **The lattice ruler below its cap.**  Every exponent `p/q` above
`3λ(4 − 3λ)/(3 − λ − λ²) ≈ 2.1895` (`λ = log₂ φ`) is a mark.  Paper proof: `exceptions_le_K`
at `2^n ≈ H^κ`, `κ = (3 − e)/(1 − λ)`, `E₀ ≈ H^(3 − κ)`, a divisor bound `τ(m)^k ≤ C m` with
`k` large.  Proved lap 35: above `3/(2 − λ)` it is `capMark`; below, `2^n ≈ 16 H^κ`,
`E₀ = 64 H^((3 − κ)/λ)`, the depth term `n x^λ` through `log x ≤ x^δ/δ`, the plane term through
`kcap_exponent`. -/
@[blueprint (title := "Every exponent above 3 lam (4 - 3 lam)/(3 - lam - lam^2) ~ 2.1895 is a mark")]
theorem kCapMark {p q : ℕ} (hq : 0 < q)
    (hpq : 3 * (q : ℝ) * lg * (4 - 3 * lg) < p * (3 - lg - lg ^ 2)) :
    ExceptionExponent p q := by
  classical
  by_cases hcap : 3 * (q : ℝ) < p * (2 - lg)
  · exact capMark hq hcap
  push Not at hcap
  have hl1 : lg ≤ 1 := lg_le_one
  have hlh : 1 / 2 ≤ lg := half_le_lg
  have hl23 : lg < 16 / 23 := logb_golden_lt
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = lg := ⟨_, rfl⟩
  rw [← hl] at hl1 hlh hl23 hpq hcap
  have hl0 : 0 < l := by linarith
  have hl1' : l < 1 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p : ℝ) / q := ⟨_, rfl⟩
  have hep : e * q = p := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hS : 3 * l * (4 - 3 * l) < e * (3 - l - l ^ 2) := by
    have h1 : e * (3 - l - l ^ 2) * q = p * (3 - l - l ^ 2) := by rw [← hep]; ring
    have h : 3 * l * (4 - 3 * l) * q < e * (3 - l - l ^ 2) * q := by rw [h1]; linarith
    exact lt_of_mul_lt_mul_right h hq'.le
  have hcap' : e * (2 - l) ≤ 3 := by
    have h1 : e * (2 - l) * q = p * (2 - l) := by rw [← hep]; ring
    have h : e * (2 - l) * q ≤ 3 * q := by rw [h1]; exact hcap
    exact le_of_mul_le_mul_right h hq'
  have hP : 0 < 3 - l - l ^ 2 := by nlinarith
  have he3l : 3 * l < e := by
    have h1 : 0 < (e - 3 * l) * (3 - l - l ^ 2) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 * l by linarith) (sq_nonneg (1 - l))]
    nlinarith
  have he21 : e ≤ 1 + 2 * l := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * l - 1 by linarith) (show (0 : ℝ) ≤ 1 - l by linarith),
      show (0 : ℝ) < 2 - l by linarith]
  -- the depth exponent `κ`, the level exponent `a`, the log slack `δ`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (3 - e) / (1 - l) := ⟨_, rfl⟩
  have hκ : κ * (1 - l) = 3 - e := by rw [hκdef]; field_simp
  have hκ2 : 2 ≤ κ := by rw [hκdef, le_div_iff₀ (by linarith)]; linarith
  have hκ3 : κ < 3 := by rw [hκdef, div_lt_iff₀ (by linarith)]; linarith
  have hκ0 : 0 < κ := by linarith
  have hκl : κ * l = κ + e - 3 := by linear_combination -hκ
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (3 - κ) / l := ⟨_, rfl⟩
  have ha : a * l = 3 - κ := by rw [hadef]; field_simp
  have ha0 : 0 ≤ a := by rw [hadef]; apply div_nonneg <;> linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (3 - κ) / κ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; apply div_pos <;> linarith
  have hδκ : κ * (l + δ) = e := by
    rw [hδdef, mul_add, mul_div_cancel₀ _ hκ0.ne']; linarith
  -- the divisor exponent `k`
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l)))
  have hS0 : 0 < e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l) := by linarith
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hkS : 1 / (k : ℝ) ≤ e * (3 - l - l ^ 2) - 3 * l * (4 - 3 * l) := by
    rw [div_lt_iff₀ hS0] at hk
    rw [div_le_iff₀ hk0]; linarith
  have hexp := kcap_exponent hl0 hl1' hk0 hκ ha hkS
  obtain ⟨Ck, hCk⟩ := card_divisors_pow_le k
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (32 : ℝ) ^ (l + δ) / (δ * Real.log 2) := ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 2 * (28 * C₁ + 6558784 + 2 ^ 26 * D) := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨⌈C₀ ^ q⌉₊, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero, Set.ncard_empty, zero_pow hq.ne']; exact Nat.zero_le _
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (H : ℝ) ^ e := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_rpow hH1 he0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (H : ℝ) ^ κ := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact Real.one_le_rpow hH1 hκ0.le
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
  -- the level
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = 64 * (H : ℝ) ^ a := ⟨_, rfl⟩
  have hHa : 1 ≤ (H : ℝ) ^ a := Real.one_le_rpow hH1 ha0
  have hE₀64 : 64 ≤ E₀ := by rw [hE₀]; linarith
  have hE₀0 : 0 < E₀ := by linarith
  have h64l1 : (1 : ℝ) ≤ 64 ^ l := Real.one_le_rpow (by norm_num) hl0.le
  have h64l : (64 : ℝ) ^ l ≤ 64 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hl1
  have hE₀l : E₀ ^ l = 64 ^ l * (H : ℝ) ^ (3 - κ) := by
    rw [hE₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hH0.le, ha]
  have hH3 : (H : ℝ) ^ 3 = (H : ℝ) ^ (3 - κ) * B := by
    rw [hB, ← Real.rpow_add hH0, sub_add_cancel]; norm_cast
  have hH3κ0 : 0 ≤ (H : ℝ) ^ (3 - κ) := by positivity
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2
  have hx0 : 0 < x := by linarith
  -- `Vexc` at the level
  have hV : Vexc n E₀ = 14 * n + 81 + 1600 * E₀ ^ l := by rw [hl]; rfl
  have h3 : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc n E₀ := by
    rw [hV, ← hxd, hH3, hE₀l]
    have h1 : 768 * ((H : ℝ) ^ (3 - κ) * B) / x ≤ 48 * (H : ℝ) ^ (3 - κ) := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_left hx1 hH3κ0]
    have h2 : (H : ℝ) ^ (3 - κ) ≤ 64 ^ l * (H : ℝ) ^ (3 - κ) := le_mul_of_one_le_left hH3κ0 h64l1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hcount := exceptions_le_K hnH hHn hTb hE₀64 h3
  rw [← hl, hV, ← hxd] at hcount
  -- the Fibonacci count
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF] at hcount
  have hFR : (F : ℝ) ≤ 2 * x ^ l := by
    rw [hF, hxd, hl, ← golden_pow_eq n]; exact fib_le_two_golden n
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  -- `x^λ ≤ 32 H^(κλ)`, `H^(κλ) ≤ A`
  have hxl : x ^ l ≤ 32 * (H : ℝ) ^ (κ * l) := by
    calc x ^ l ≤ (32 * B) ^ l := Real.rpow_le_rpow hx0.le hx2 hl0.le
      _ = (32 : ℝ) ^ l * B ^ l := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 32 * (H : ℝ) ^ (κ * l) := by
        rw [hB, ← Real.rpow_mul hH0.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hl1
  have hκlA : (H : ℝ) ^ (κ * l) ≤ A := by
    rw [hA]; exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hP3 : (H : ℝ) ^ (3 - κ) * (H : ℝ) ^ (κ * l) = A := by
    rw [← Real.rpow_add hH0, hA]; congr 1; linarith
  have hxl0 : 0 ≤ x ^ l := by positivity
  -- the depth term `n x^λ`
  have hnx : (n : ℝ) * x ^ l ≤ C₁ * A := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    rw [hxd, Real.log_pow, ← hxd] at hlog
    have hn1 : (n : ℝ) ≤ x ^ δ / (δ * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hδ0] at hlog
      linarith
    have hxlδ : x ^ δ * x ^ l = x ^ (l + δ) := by rw [← Real.rpow_add hx0]; ring_nf
    have hxB : x ^ (l + δ) ≤ (32 : ℝ) ^ (l + δ) * A := by
      calc x ^ (l + δ) ≤ (32 * B) ^ (l + δ) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
        _ = (32 : ℝ) ^ (l + δ) * B ^ (l + δ) := Real.mul_rpow (by norm_num) hB0.le
        _ = (32 : ℝ) ^ (l + δ) * A := by rw [hB, ← Real.rpow_mul hH0.le, hδκ, hA]
    calc (n : ℝ) * x ^ l ≤ x ^ δ / (δ * Real.log 2) * x ^ l :=
          mul_le_mul_of_nonneg_right hn1 hxl0
      _ = x ^ (l + δ) / (δ * Real.log 2) := by rw [← hxlδ]; ring
      _ ≤ (32 : ℝ) ^ (l + δ) * A / (δ * Real.log 2) :=
          div_le_div_of_nonneg_right hxB (by positivity)
      _ = C₁ * A := by rw [hC₁]; ring
  -- the free-cell term
  have term1 : (14 * n + 81 + 1600 * E₀ ^ l) * F ≤ (28 * C₁ + 6558784) * A := by
    have hE : E₀ ^ l ≤ 64 * (H : ℝ) ^ (3 - κ) := by
      rw [hE₀l]; exact mul_le_mul_of_nonneg_right h64l hH3κ0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (14 * n + 81 + 1600 * E₀ ^ l) * F ≤
          (14 * n + 81 + 1600 * (64 * (H : ℝ) ^ (3 - κ))) * (2 * x ^ l) := by
          apply mul_le_mul _ hFR hF0 (by positivity)
          linarith
      _ = 28 * ((n : ℝ) * x ^ l) + 162 * x ^ l + 204800 * ((H : ℝ) ^ (3 - κ) * x ^ l) := by ring
      _ ≤ 28 * (C₁ * A) + 162 * (32 * (H : ℝ) ^ (κ * l)) +
          204800 * ((H : ℝ) ^ (3 - κ) * (32 * (H : ℝ) ^ (κ * l))) := by gcongr
      _ = 28 * (C₁ * A) + 5184 * (H : ℝ) ^ (κ * l) +
          6553600 * ((H : ℝ) ^ (3 - κ) * (H : ℝ) ^ (κ * l)) := by ring
      _ ≤ 28 * (C₁ * A) + 5184 * A + 6553600 * A := by rw [hP3]; gcongr
      _ = (28 * C₁ + 6558784) * A := by ring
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
  have hE3 : E₀ ^ l / (x * E₀ ^ 3) ≤ (H : ℝ) ^ (a * (l - 3)) / (16 * B) := by
    have e1 : E₀ ^ l / (x * E₀ ^ 3) = E₀ ^ (l - 3) / x := by
      rw [Real.rpow_sub hE₀0, show (E₀ ^ (3 : ℝ)) = E₀ ^ 3 by norm_cast]
      field_simp
    have e2 : E₀ ^ (l - 3) ≤ (H : ℝ) ^ (a * (l - 3)) := by
      rw [hE₀, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hH0.le]
      have : (64 : ℝ) ^ (l - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have h0 : 0 ≤ (H : ℝ) ^ (a * (l - 3)) := by positivity
      nlinarith
    rw [e1]
    calc E₀ ^ (l - 3) / x ≤ (H : ℝ) ^ (a * (l - 3)) / x :=
          div_le_div_of_nonneg_right e2 hx0.le
      _ ≤ (H : ℝ) ^ (a * (l - 3)) / (16 * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx1
  have hexpH : (H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (l - 3)) ≤ A * B := by
    rw [hA, hB, ← Real.rpow_natCast (H : ℝ) 6, ← Real.rpow_add hH0, ← Real.rpow_add hH0,
      ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    push_cast
    linarith
  have term2 : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ l / (x * E₀ ^ 3) ≤
      2 ^ 26 * D * A := by
    have hT10 : 9 * (T : ℝ) + 1 ≤ 10 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have e : 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * E₀ ^ l / (x * E₀ ^ 3) =
        2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ l / (x * E₀ ^ 3)) := by ring
    rw [e]
    have hH6 : 0 ≤ (H : ℝ) ^ 6 := by positivity
    calc 2 ^ 26 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * (E₀ ^ l / (x * E₀ ^ 3)) ≤
          2 ^ 26 * (10 * (D * (H : ℝ) ^ ((4 : ℝ) / k))) * (H : ℝ) ^ 6 *
            ((H : ℝ) ^ (a * (l - 3)) / (16 * B)) := by
          gcongr
          linarith
      _ = 2 ^ 26 * (10 / 16) * D *
          ((H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * (H : ℝ) ^ (a * (l - 3))) / B := by
          field_simp
      _ ≤ 2 ^ 26 * (10 / 16) * D * (A * B) / B := by gcongr
      _ = 2 ^ 26 * (10 / 16) * D * A := by field_simp
      _ ≤ 2 ^ 26 * D * A := by
          have : 0 ≤ D * A := by positivity
          nlinarith
  -- assembly
  have htot : ((exceptions H).ncard : ℝ) ≤ C₀ * A := by
    rw [hC₀]
    nlinarith [hcount, term1, term2]
  have hAq : A ^ q = (H : ℝ) ^ p := by
    rw [hA, ← Real.rpow_natCast ((H : ℝ) ^ e) q, ← Real.rpow_mul hH0.le, hep, Real.rpow_natCast]
  have hfin : ((exceptions H).ncard : ℝ) ^ q ≤ C₀ ^ q * (H : ℝ) ^ p := by
    rw [← hAq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htot q
  have hceil : C₀ ^ q * (H : ℝ) ^ p ≤ (⌈C₀ ^ q⌉₊ : ℝ) * (H : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hfin.trans hceil

/-- **The mark `11/5`** (from `log₂ φ < 16/23`: `33 − 71λ + 34λ² > 0` for `λ < 0.698`). -/
theorem exceptionExponent_11_5 : ExceptionExponent 11 5 := by
  apply kCapMark (by norm_num)
  have h1 := logb_golden_lt
  have h2 := half_le_logb_golden
  show 3 * ((5 : ℕ) : ℝ) * Real.logb 2 goldenRatio * (4 - 3 * Real.logb 2 goldenRatio) <
    ((11 : ℕ) : ℝ) * (3 - Real.logb 2 goldenRatio - Real.logb 2 goldenRatio ^ 2)
  push_cast
  have h4 := logb_golden_le_one
  nlinarith [mul_pos (sub_pos.mpr h1) (show (0 : ℝ) < 1089 / 782 - Real.logb 2 goldenRatio by
    linarith)]

end NormalNumbers.BorelClass.LatticeK
