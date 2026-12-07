/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TangentCount

/-!
# `K` centres per sub-box: the weakest form of the ruler's residual

Lane E, lap 29.

`PlaneCentre.uncrowded_ncard_le` bounds the shared roots whose sub-box holds at most two centres.
Its proof uses the number two once.  With `K` in its place the main term costs `K/2` times as
much and stays `O(fib (3h + 8))`, so the mark `3 log₂ φ` needs only the roots whose sub-box holds
**more than `K` centres, for one `K` of our choice**:

* `crowdedK h K`: shared roots with a centre whose sub-box holds more than `K` centres of shared
  roots.  `crowdedK_mono`, `crowdedK_subset` (`2 ≤ K`: inside `PlaneCentre.crowdedRoots`).
* `uncrowdedK_ncard_le`: the others number at most `800 K fib (3h + 8)`.
* Node **`CrowdedKCount`**: for some `K`, the crowded roots of `crowdedK h K` off the tangent
  lines number `O(fib (3h + 8))`.  `crowdedKCount_of_transversal`: it is implied by
  `TangentCrowd.TransversalCrowding` (take `K = 2`).  `collinearCrowding_of_crowdedK`,
  `sharedCellCount_of_crowdedK`, **`equidistributionMark_of_crowdedK`**: it suffices for the mark.
* The line of a crowded sub-box: `line_cross_dvd` (for a primitive line `(A, B, C)`,
  `A ∣ p₂ q' − p₂' q`), `line_cross_ne`, `line_sep` (two centres are `|A|/(q q')` apart),
  `line_sep_scaled`, `no_vertical` (`A = 0` is impossible), `perp_of_det`, and
  **`crowdedK_line`**: more than `K` centres of one sub-box lie on one primitive line with
  `A ≠ 0`, entries `≤ 5 · 2^h`, and `4 K |A| ≤ 2^h`.

The node's docstring records where it is hard (review lap 29, paper): lines with leading
coefficient between `H^0.7` and `H/(4K)`.

**Weight.**  Calibration only (no carry; cannot pass the sibling exponent `3/2`).
-/

namespace NormalNumbers.BorelClass.CrowdedK

open NormalNumbers
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.CubicCell
open NormalNumbers.BorelClass.PlaneCentre
open NormalNumbers.BorelClass.TangentCrowd
open NormalNumbers.BorelClass.TangentCount

/-- The **`K`-crowded** shared roots at height `2^h`, depth `3h + 6`: those with a centre whose
sub-box (`boxKey`) holds more than `K` distinct centres of shared roots. -/
def crowdedK (h K : ℕ) : Set ℝ :=
  {x | x ∈ sharedRoots (2 ^ h) (3 * h + 6) ∧ ∃ p₁ p₂ q, IsCentre (2 ^ h) x p₁ p₂ q ∧
    ∃ S : Finset (ℤ × ℤ × ℕ), K < S.card ∧ ∀ P ∈ S, boxKey h P.2.1 P.2.2 = boxKey h p₂ q ∧
      ∃ x' ∈ sharedRoots (2 ^ h) (3 * h + 6), IsCentre (2 ^ h) x' P.1 P.2.1 P.2.2}

theorem crowdedK_mono {h K K' : ℕ} (hK : K ≤ K') : crowdedK h K' ⊆ crowdedK h K := by
  rintro x ⟨hx, p₁, p₂, q, hc, S, hS, hP⟩
  exact ⟨hx, p₁, p₂, q, hc, S, lt_of_le_of_lt hK hS, hP⟩

/-- For `2 ≤ K` a `K`-crowded root is crowded in the sense of `PlaneCentre.crowdedRoots`. -/
theorem crowdedK_subset {h K : ℕ} (hK : 2 ≤ K) : crowdedK h K ⊆ crowdedRoots h := by
  classical
  rintro x ⟨hx, p₁, p₂, q, hc, S, hS, hP⟩
  have hcard : 1 < (S.erase (p₁, p₂, q)).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := (p₁, p₂, q))
    omega
  obtain ⟨P', hP', P'', hP'', hne⟩ := Finset.one_lt_card.mp hcard
  have hP'S := Finset.mem_of_mem_erase hP'
  have hP''S := Finset.mem_of_mem_erase hP''
  have hP'0 := Finset.ne_of_mem_erase hP'
  have hP''0 := Finset.ne_of_mem_erase hP''
  obtain ⟨hk', x', hx', hc'⟩ := hP P' hP'S
  obtain ⟨hk'', x'', hx'', hc''⟩ := hP P'' hP''S
  exact ⟨hx, p₁, p₂, q, hc, x', hx', P'.1, P'.2.1, P'.2.2, hc', x'', hx'', P''.1, P''.2.1, P''.2.2,
    hc'', fun h => hP'0 h.symm, fun h => hP''0 h.symm, hne, hk', hk''⟩

/-- **The main term with `K` centres per sub-box.**  The shared roots that are not `K`-crowded
number at most `800 K fib (3h + 8)`: a sub-box holds at most `K` centres, a centre at most
`4 + 24 · 4^h / q` roots, and block `j` has at most `5 fib (2j + 6 − h)` sub-boxes near the free
set (the proof of `PlaneCentre.uncrowded_ncard_le` with `K` for `2`). -/
@[blueprint (title := "Shared roots in sub-boxes with at most K centres number at most 800 K fib(3h+8)")]
theorem uncrowdedK_ncard_le (h K : ℕ) :
    (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K).ncard ≤ 800 * K * Nat.fib (3 * h + 8) := by
  classical
  have hn64 : 64 * (2 ^ h) ^ 3 ≤ 2 ^ (3 * h + 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hXfin : (sharedRoots (2 ^ h) (3 * h + 6)).Finite :=
    (cellRoots_finite _ _).subset (sharedRoots_subset _ _)
  have hUfin : (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K).Finite :=
    hXfin.subset Set.sdiff_subset
  have hcen : ∀ x ∈ sharedRoots (2 ^ h) (3 * h + 6),
      ∃ P : ℤ × ℤ × ℕ, IsCentre (2 ^ h) x P.1 P.2.1 P.2.2 := by
    intro x hx
    obtain ⟨p₁, p₂, q, hc⟩ := shared_has_centre hn64 hx
    exact ⟨(p₁, p₂, q), hc⟩
  choose! cen hcen using hcen
  obtain ⟨U, hU⟩ : ∃ U : Finset ℝ, U = hUfin.toFinset := ⟨_, rfl⟩
  have hUmem : ∀ x, x ∈ U → x ∈ sharedRoots (2 ^ h) (3 * h + 6) ∧ x ∉ crowdedK h K := by
    intro x hx
    rw [hU, Set.Finite.mem_toFinset] at hx
    exact hx
  rw [Set.ncard_eq_toFinset_card _ hUfin, ← hU]
  obtain ⟨blk, hblk⟩ : ∃ blk : ℝ → ℕ, ∀ x, blk x = Nat.log 2 (cen x).2.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨box, hbox⟩ : ∃ box : ℝ → ℤ, ∀ x, box x = (boxKey h (cen x).2.1 (cen x).2.2).2 :=
    ⟨_, fun _ => rfl⟩
  -- step A: split by block
  have hmaps : (U : Set ℝ).MapsTo blk (Finset.Icc (h + 2) (2 * h + 1)) := by
    intro x hx
    have hc := hcen x (hUmem x hx).1
    have := centre_block hc
    rw [Finset.mem_coe, Finset.mem_Icc, hblk]
    exact this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  -- step B: one block
  have hB : ∀ j ∈ Finset.Icc (h + 2) (2 * h + 1),
      (U.filter fun x => blk x = j).card ≤
        80 * K * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨Uj, hUj⟩ : ∃ Uj : Finset ℝ, Uj = U.filter fun x => blk x = j := ⟨_, rfl⟩
    rw [← hUj]
    have hUjmem : ∀ x ∈ Uj, x ∈ U ∧ blk x = j := by
      intro x hx; rw [hUj, Finset.mem_filter] at hx; exact hx
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 4 - h := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = 4 + 24 * (2 ^ h) ^ 2 / 2 ^ j := ⟨_, rfl⟩
    -- the sub-boxes of the block
    have himg : (Uj.image box).card ≤ 5 * Nat.fib (k + 2) := by
      have hsub : Uj.image box ⊆ (F k ×ˢ Finset.Icc (-2 : ℤ) 2).image
          (fun p : ℕ × ℤ => (p.1 : ℤ) + p.2) := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨x, hx, rfl⟩ := hi
        obtain ⟨hxU, hxj⟩ := hUjmem x hx
        have hxX := (hUmem x hxU).1
        have hc := hcen x hxX
        obtain ⟨i₀, hi₀, s, hs, hkey⟩ := centre_box hxX.1 hc
        rw [hblk] at hxj
        rw [hxj, ← hk] at hi₀
        rw [Finset.mem_image]
        exact ⟨(i₀, s), Finset.mem_product.mpr ⟨hi₀, hs⟩, by rw [hbox, hkey]⟩
      calc (Uj.image box).card
          ≤ ((F k ×ˢ Finset.Icc (-2 : ℤ) 2).image (fun p : ℕ × ℤ => (p.1 : ℤ) + p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (F k ×ˢ Finset.Icc (-2 : ℤ) 2).card := Finset.card_image_le
        _ = (F k).card * 5 := by rw [Finset.card_product]; rfl
        _ = 5 * Nat.fib (k + 2) := by rw [TopFloor.card_F_eq, mul_comm]
    -- one sub-box
    have hfib : ∀ i ∈ Uj.image box, (Uj.filter fun x => box x = i).card ≤ K * R := by
      intro i _
      obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, V = Uj.filter fun x => box x = i := ⟨_, rfl⟩
      rw [← hV]
      have hVmem : ∀ x ∈ V, x ∈ Uj ∧ box x = i := by
        intro x hx; rw [hV, Finset.mem_filter] at hx; exact hx
      -- at most `K` centres
      have hcent : (V.image cen).card ≤ K := by
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨P₀, hP₀⟩ : (V.image cen).Nonempty := Finset.card_pos.mp (by omega)
        rw [Finset.mem_image] at hP₀
        obtain ⟨x₀, hx₀, -⟩ := hP₀
        obtain ⟨hx₀j, hx₀i⟩ := hVmem x₀ hx₀
        obtain ⟨hx₀U, hj₀⟩ := hUjmem x₀ hx₀j
        obtain ⟨hX₀, hn₀⟩ := hUmem x₀ hx₀U
        apply hn₀
        refine ⟨hX₀, (cen x₀).1, (cen x₀).2.1, (cen x₀).2.2, hcen x₀ hX₀, V.image cen, hcon, ?_⟩
        intro P hP
        rw [Finset.mem_image] at hP
        obtain ⟨y, hy, rfl⟩ := hP
        obtain ⟨hyj, hyi⟩ := hVmem y hy
        obtain ⟨hyU, hjy⟩ := hUjmem y hyj
        have hY := (hUmem y hyU).1
        refine ⟨?_, y, hY, hcen y hY⟩
        refine Prod.ext ?_ ?_
        · show Nat.log 2 (cen y).2.2 = Nat.log 2 (cen x₀).2.2
          rw [← hblk, ← hblk, hjy, hj₀]
        · rw [← hbox, ← hbox, hyi, hx₀i]
      -- each centre carries at most `R` roots
      have hroots : ∀ P ∈ V.image cen, (V.filter fun x => cen x = P).card ≤ R := by
        intro P hP
        rw [Finset.mem_image] at hP
        obtain ⟨x₀, hx₀, rfl⟩ := hP
        obtain ⟨hx₀j, -⟩ := hVmem x₀ hx₀
        obtain ⟨hx₀U, hj₀⟩ := hUjmem x₀ hx₀j
        have hc₀ := hcen x₀ (hUmem x₀ hx₀U).1
        obtain ⟨p₁, p₂, q, hP⟩ : ∃ p₁ p₂ q, cen x₀ = (p₁, p₂, q) := ⟨_, _, _, rfl⟩
        rw [hblk, hP] at hj₀
        rw [hP] at hc₀ ⊢
        replace hc₀ : IsCentre (2 ^ h) x₀ p₁ p₂ q := hc₀
        replace hj₀ : Nat.log 2 q = j := hj₀
        have hq0 : 0 < q := by have := hc₀.q_large; omega
        have hqj : 2 ^ j ≤ q := by rw [← hj₀]; exact Nat.pow_log_le_self 2 hq0.ne'
        have hfinZ := centreRoots_finite (2 ^ h) p₁ p₂ hq0
        have hZ := centreRoots_ncard_le (2 ^ h) p₁ p₂ hq0 hc₀.prim
        have hsub : ((V.filter fun x => cen x = (p₁, p₂, q) : Finset ℝ) : Set ℝ) ⊆
            {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q} := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          obtain ⟨hxV, hxP⟩ := hx
          have hc := hcen x (hUmem x (hUjmem x (hVmem x hxV).1).1).1
          rw [hxP] at hc
          exact hc
        have h1 : (V.filter fun x => cen x = (p₁, p₂, q)).card ≤
            {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub hfinZ
        refine h1.trans ?_
        obtain ⟨Z, hZdef⟩ : ∃ Z, Z = {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := ⟨_, rfl⟩
        rw [← hZdef] at hZ ⊢
        obtain ⟨Y, hY⟩ : ∃ Y, Y = 24 * (2 ^ h) ^ 2 := ⟨_, rfl⟩
        rw [← hY] at hZ
        have hZ4 : Z ≤ 4 + Y / q := by
          by_contra hcon
          have h5 : 5 + Y / q ≤ Z := by omega
          have hm := Nat.div_add_mod Y q
          have hlt := Nat.mod_lt Y hq0
          have h6 : (5 + Y / q) * q ≤ Z * q := Nat.mul_le_mul_right q h5
          nlinarith
        have hdiv : Y / q ≤ Y / 2 ^ j := Nat.div_le_div_left hqj (by positivity)
        rw [hR, ← hY]
        omega
      calc V.card ≤ R * (V.image cen).card := Finset.card_le_mul_card_image V R hroots
        _ ≤ R * K := Nat.mul_le_mul_left R hcent
        _ = K * R := by ring
    have hUjcard : Uj.card ≤ K * R * (5 * Nat.fib (k + 2)) :=
      (Finset.card_le_mul_card_image Uj (K * R) hfib).trans (Nat.mul_le_mul_left _ himg)
    -- arithmetic of the block
    obtain ⟨i, hi⟩ : ∃ i, i = 2 * h + 1 - j := ⟨_, rfl⟩
    rw [← hi]
    have hRle : R ≤ 16 * 2 ^ i := by
      have e : 24 * (2 ^ h) ^ 2 = 12 * 2 ^ i * 2 ^ j := by
        have : (2 ^ h) ^ 2 * 2 = 2 ^ i * 2 ^ j := by
          rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
        nlinarith
      rw [hR, e, Nat.mul_div_cancel _ (by positivity)]
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    have hkk : k + 2 = 3 * h + 8 - 2 * i := by omega
    rw [hkk] at hUjcard
    calc Uj.card ≤ K * R * (5 * Nat.fib (3 * h + 8 - 2 * i)) := hUjcard
      _ ≤ K * (16 * 2 ^ i) * (5 * Nat.fib (3 * h + 8 - 2 * i)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRle)
      _ = 80 * K * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := by ring
  -- step C: the sum over the blocks
  have hC1 : ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1),
      80 * K * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) ≤
      ∑ i ∈ Finset.range h, 80 * K * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := by
    have hinj : Set.InjOn (fun j => 2 * h + 1 - j) (Finset.Icc (h + 2) (2 * h + 1) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only at hab
      omega
    rw [← Finset.sum_image (f := fun i => 80 * K * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i))) hinj]
    refine Finset.sum_le_sum_of_subset ?_
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  calc ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1), (U.filter fun x => blk x = j).card
      ≤ ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1),
          80 * K * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) :=
        Finset.sum_le_sum hB
    _ ≤ ∑ i ∈ Finset.range h, 80 * K * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := hC1
    _ = 80 * K * ∑ i ∈ Finset.range h, 2 ^ i * Nat.fib (3 * h + 8 - 2 * i) := by
        rw [Finset.mul_sum]
    _ ≤ 80 * K * (10 * Nat.fib (3 * h + 8)) :=
        Nat.mul_le_mul_left _ (fib_geom_sum h (3 * h + 8) (by omega))
    _ = 800 * K * Nat.fib (3 * h + 8) := by ring

/-! ## The node -/

/-- **Open node: `K`-crowding off the tangent lines.**  Not proved, not cited.  For some `K`, the
`K`-crowded roots that are not tangent-crowded number at most `C fib (3h + 8)`.

It is the weakest residual of the mark `3 log₂ φ` that this lane has: it is implied by
`TangentCrowd.TransversalCrowding` (`crowdedKCount_of_transversal`) and implies the mark
(`equidistributionMark_of_crowdedK`).

*Where it is hard (paper, review lap 29; heuristic bookkeeping, lap 29).*
More than `K` centres of one sub-box lie on one primitive line `w₀ = (A, B, C)`, at least
`|A|/(q q')` apart, so `4K|A| < 2^h`.  A line carries at most `(9/8) Δ/√d + 1` centres per block
(`Δ = 2^(j − h)`, `d = B² − 4AC`), so about `27 H/√d` roots; lines with `|A| ≈ a`, `√d ≈ S`
number about `a S²`.  A family count covers `a S ≲ H^1.083`; an induction on the height of `w₀`
(`≤ 2a + S + 1`) covers `S ≳ a^2.083 / H^1.083`.  Left is region R: `a ∈ [H^0.7, H/(4K)]`,
`S ∈ [H^1.083/a, a^2.083/H^1.083]`, top blocks, where a bound is a count of roots of
`B² ≡ d (mod 4a)` near the golden-mean set below their mean spacing (the crux of
`CubicCell.SharedCellCount`'s docstring, in a sub-family).  Heuristic size of region R:
`≈ 30 H^2.083 / K^3.08`.  Conjectural, as is the claim that region R is genuine (no
rearrangement of the two bounds covers it).

Evidence (`probe26_crowd.js`): no transversal crowding at the Lean scale (`K = 2`) for
`h ≤ 10`; probes at `h ≤ 10` cannot separate the exponents that define region R. -/
def CrowdedKCount : Prop :=
  ∃ K C : ℕ, ∀ h : ℕ, (crowdedK h K \ tangentCrowded h).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **`CrowdedKCount` is weaker than `TransversalCrowding`.** -/
theorem crowdedKCount_of_transversal (hR : TransversalCrowding) : CrowdedKCount := by
  obtain ⟨C, hC⟩ := hR
  refine ⟨2, C, fun h => ?_⟩
  have hfin : (crowdedRoots h).Finite :=
    ((cellRoots_finite _ _).subset (sharedRoots_subset _ _)).subset fun x hx => hx.1
  have hsub : crowdedK h 2 \ tangentCrowded h ⊆ transversalCrowded h :=
    Set.sdiff_subset_sdiff (crowdedK_subset le_rfl) le_rfl
  exact (Set.ncard_le_ncard hsub (hfin.subset Set.sdiff_subset)).trans (hC h)

/-- **Collinear crowding from `K`-crowding.** -/
theorem collinearCrowding_of_crowdedK (hK : CrowdedKCount) : CollinearCrowding := by
  obtain ⟨K, C, hC⟩ := hK
  obtain ⟨CT, hCT⟩ := tangentCrowding
  refine ⟨800 * K + C + CT, fun h => ?_⟩
  have hXfin : (sharedRoots (2 ^ h) (3 * h + 6)).Finite :=
    (cellRoots_finite _ _).subset (sharedRoots_subset _ _)
  have hsplit : crowdedRoots h ⊆ (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K) ∪
      ((crowdedK h K \ tangentCrowded h) ∪ tangentCrowded h) := by
    intro x hx
    by_cases h1 : x ∈ crowdedK h K
    · by_cases h2 : x ∈ tangentCrowded h
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨hx.1, h1⟩
  have f1 : (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K).Finite := hXfin.subset Set.sdiff_subset
  have f2 : (crowdedK h K \ tangentCrowded h).Finite :=
    hXfin.subset fun x hx => hx.1.1
  have f3 : (tangentCrowded h).Finite := hXfin.subset fun x hx => hx.1
  calc (crowdedRoots h).ncard
      ≤ ((sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K) ∪
          ((crowdedK h K \ tangentCrowded h) ∪ tangentCrowded h)).ncard :=
        Set.ncard_le_ncard hsplit (f1.union (f2.union f3))
    _ ≤ (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K).ncard +
          ((crowdedK h K \ tangentCrowded h) ∪ tangentCrowded h).ncard := Set.ncard_union_le _ _
    _ ≤ (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedK h K).ncard +
          ((crowdedK h K \ tangentCrowded h).ncard + (tangentCrowded h).ncard) :=
        Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 800 * K * Nat.fib (3 * h + 8) + (C * Nat.fib (3 * h + 8) + CT * Nat.fib (3 * h + 8)) :=
        Nat.add_le_add (uncrowdedK_ncard_le h K) (Nat.add_le_add (hC h) (hCT h))
    _ = (800 * K + C + CT) * Nat.fib (3 * h + 8) := by ring

/-- **The shared-cell count from `K`-crowding.** -/
theorem sharedCellCount_of_crowdedK (hK : CrowdedKCount) : SharedCellCount :=
  sharedCellCount_of_collinearCrowding (collinearCrowding_of_crowdedK hK)

/-- **The ruler's mark `2.1` rests on `K`-crowding off the tangent lines, for one `K`.** -/
@[blueprint (title := "The ruler's mark 2.1 follows from K-crowding off the tangent lines, for one K")]
theorem equidistributionMark_of_crowdedK (hK : CrowdedKCount) :
    ExceptionCount.EquidistributionMark :=
  equidistributionMark_of_cubicCellCount
    (cubicCellCount_of_sharedCellCount (sharedCellCount_of_crowdedK hK))

/-! ## The line of a `K`-crowded sub-box -/

/-- Bezout for three integers. -/
theorem bezout3' {x y z : ℤ} (h : Int.gcd x (Int.gcd y z) = 1) :
    ∃ α β γ : ℤ, α * x + β * y + γ * z = 1 := by
  have h1 := Int.gcd_eq_gcd_ab x (Int.gcd y z : ℤ)
  have h2 := Int.gcd_eq_gcd_ab y z
  rw [h] at h1
  refine ⟨Int.gcdA x (Int.gcd y z : ℤ), Int.gcdB x (Int.gcd y z : ℤ) * Int.gcdA y z,
    Int.gcdB x (Int.gcd y z : ℤ) * Int.gcdB y z, ?_⟩
  push_cast at h1
  linear_combination -h1 - (Int.gcdB x (Int.gcd y z : ℤ)) * h2

/-- Two primitive integer points with positive last entries and proportional entries are
equal. -/
theorem prim_eq_of_prop {p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ} (hq : 0 < q)
    (hprim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) (hprim' : Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) = 1)
    (hA : p₁ * (q' : ℤ) = p₁' * q) (hB : p₂ * (q' : ℤ) = p₂' * q) :
    (p₁, p₂, q) = (p₁', p₂', q') := by
  obtain ⟨α, β, γ, hbz⟩ := bezout3' hprim
  obtain ⟨α', β', γ', hbz'⟩ := bezout3' hprim'
  have d1 : (q : ℤ) ∣ (q' : ℤ) := ⟨α * p₁' + β * p₂' + γ * q', by
    linear_combination (-(q' : ℤ)) * hbz + α * hA + β * hB⟩
  have d2 : (q' : ℤ) ∣ (q : ℤ) := ⟨α' * p₁ + β' * p₂ + γ' * q, by
    linear_combination (-(q : ℤ)) * hbz' - α' * hA - β' * hB⟩
  have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d1)
    (Int.natCast_dvd_natCast.mp d2)
  subst hqq
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : p₁ = p₁' := by
    have : (q : ℤ) * (p₁ - p₁') = 0 := by linear_combination hA
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  have e2 : p₂ = p₂' := by
    have : (q : ℤ) * (p₂ - p₂') = 0 := by linear_combination hB
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  rw [e1, e2]

/-- **Two centres of one primitive line.**  If `(p₁, p₂, q)` and `(p₁', p₂', q')` are
orthogonal to a primitive `(A, B, C)`, their cross product is an integer multiple of `(A, B, C)`;
in particular `A ∣ p₂ q' − p₂' q`. -/
theorem line_cross_dvd {A B C p₁ p₂ q p₁' p₂' q' : ℤ} (hprim : Int.gcd A (Int.gcd B C) = 1)
    (h : A * p₁ + B * p₂ + C * q = 0) (h' : A * p₁' + B * p₂' + C * q' = 0) :
    A ∣ p₂ * q' - p₂' * q := by
  obtain ⟨α, β, γ, hbz⟩ := bezout3' hprim
  refine ⟨α * (p₂ * q' - p₂' * q) + β * (q * p₁' - p₁ * q') + γ * (p₁ * p₂' - p₂ * p₁'), ?_⟩
  linear_combination (-(p₂ * q' - p₂' * q)) * hbz + β * (q' * h - q * h') +
    γ * (p₂ * h' - p₂' * h)

/-- **Distinct centres of one line with `A ≠ 0` have distinct abscissae.** -/
theorem line_cross_ne {A B C p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ} (hA : A ≠ 0) (hq : 0 < q)
    (hprim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) (hprim' : Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) = 1)
    (h : A * p₁ + B * p₂ + C * (q : ℤ) = 0) (h' : A * p₁' + B * p₂' + C * (q' : ℤ) = 0)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) : p₂ * (q' : ℤ) - p₂' * (q : ℤ) ≠ 0 := by
  intro h0
  apply hne
  have hB : p₂ * (q' : ℤ) = p₂' * (q : ℤ) := by linarith
  have h1 : A * (p₁ * (q' : ℤ) - p₁' * (q : ℤ)) = 0 := by
    linear_combination (q' : ℤ) * h - (q : ℤ) * h' - B * h0
  have h2 := (mul_eq_zero.mp h1).resolve_left hA
  exact prim_eq_of_prop hq hprim hprim' (by linarith) hB

/-- **Centres of one line are separated.**  Two distinct centres on a primitive line
`(A, B, C)` with `A ≠ 0` have abscissae at least `|A| / (q q')` apart. -/
@[blueprint (title := "Two centres on a primitive line (A, B, C) are at least |A|/(q q') apart")]
theorem line_sep {A B C p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ} (hA : A ≠ 0)
    (hw : Int.gcd A (Int.gcd B C) = 1) (hq : 0 < q) (hq' : 0 < q')
    (hprim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) (hprim' : Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) = 1)
    (h : A * p₁ + B * p₂ + C * (q : ℤ) = 0) (h' : A * p₁' + B * p₂' + C * (q' : ℤ) = 0)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) :
    |(A : ℝ)| / ((q : ℝ) * q') ≤ |(p₂ : ℝ) / q - (p₂' : ℝ) / q'| := by
  have hdvd := line_cross_dvd hw h h'
  have hnz := line_cross_ne hA hq hprim hprim' h h' hne
  have habs : |A| ≤ |p₂ * (q' : ℤ) - p₂' * (q : ℤ)| :=
    Int.le_of_dvd (abs_pos.mpr hnz) ((abs_dvd_abs _ _).mpr hdvd)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have e : (p₂ : ℝ) / q - (p₂' : ℝ) / q' =
      ((p₂ * (q' : ℤ) - p₂' * (q : ℤ) : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hqR hq'R)]
  have habsR : |(A : ℝ)| ≤ |((p₂ * (q' : ℤ) - p₂' * (q : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast habs
  gcongr

/-- **Centres of one line, in sub-box units.**  Two distinct centres of a primitive line with
`A ≠ 0` in block `j` are more than `4 |A| / 2^h` sub-boxes apart. -/
theorem line_sep_scaled {h j : ℕ} {x x' : ℝ} {A B C p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hc' : IsCentre (2 ^ h) x' p₁' p₂' q')
    (hA : A ≠ 0) (hw : Int.gcd A (Int.gcd B C) = 1)
    (ht : A * p₁ + B * p₂ + C * (q : ℤ) = 0) (ht' : A * p₁' + B * p₂' + C * (q' : ℤ) = 0)
    (hj : Nat.log 2 q = j) (hj' : Nat.log 2 q' = j) (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) :
    4 * |(A : ℝ)| < 2 ^ h * |(2 : ℝ) ^ (2 * j + 4 - h) * ((p₂ : ℝ) / q) -
      (2 : ℝ) ^ (2 * j + 4 - h) * ((p₂' : ℝ) / q')| := by
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hq0' : 0 < q' := by have := hc'.q_large; omega
  have hsep := line_sep hA hw hq0 hq0' hc.prim hc'.prim ht ht' hne
  obtain ⟨hj1, -⟩ := centre_block hc
  rw [hj] at hj1
  have hlt : q < 2 ^ (j + 1) := by rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) q
  have hlt' : q' < 2 ^ (j + 1) := by rw [← hj']; exact Nat.lt_pow_succ_log_self (by norm_num) q'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * j + 4 - h) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ h := ⟨_, rfl⟩
  rw [← hK, ← hb, ← mul_sub, abs_mul]
  have hKb : b * K = 16 * a ^ 2 := by
    rw [hK, ha, hb, ← pow_add, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have ha0 : 0 < a := by rw [ha]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq0'
  have hq2 : (q : ℝ) < 2 * a := by
    have : (q : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [ha]; push_cast at this; rw [pow_succ] at this; linarith
  have hq2' : (q' : ℝ) < 2 * a := by
    have : (q' : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt'
    rw [ha]; push_cast at this; rw [pow_succ] at this; linarith
  have hA0 : (0 : ℝ) < |(A : ℝ)| := by
    have : (A : ℝ) ≠ 0 := by exact_mod_cast hA
    positivity
  have hprod : (q : ℝ) * q' < 4 * a ^ 2 := by nlinarith
  have h1 : 4 * |(A : ℝ)| < 16 * a ^ 2 * (|(A : ℝ)| / ((q : ℝ) * q')) := by
    rw [mul_div_assoc', lt_div_iff₀ (mul_pos hqR hqR')]
    nlinarith
  calc 4 * |(A : ℝ)| < 16 * a ^ 2 * (|(A : ℝ)| / ((q : ℝ) * q')) := h1
    _ ≤ 16 * a ^ 2 * |(p₂ : ℝ) / q - (p₂' : ℝ) / q'| := by gcongr
    _ = b * (|K| * |(p₂ : ℝ) / q - (p₂' : ℝ) / q'|) := by
        rw [abs_of_pos hK0, ← mul_assoc, hKb]

/-- **No vertical lines.**  A centre at height `H` on a line `B v + C = 0` (`A = 0`,
`gcd (B, C) = 1`) forces `64 H ≤ 9 |B|`: then `B ∣ q`, `D' = m (C² m − p₁ B)` with `q = B m`, so
`|D'| ≥ |m|`, against `64 H |D'| ≤ 9 q`. -/
theorem no_vertical {H : ℕ} {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre H x p₁ p₂ q) {B C : ℤ}
    (hBC : Int.gcd B C = 1) (h : B * p₂ + C * (q : ℤ) = 0) : 64 * (H : ℤ) ≤ 9 * |B| := by
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq0
  have hdvd : B ∣ C * (q : ℤ) := ⟨-p₂, by linear_combination h⟩
  obtain ⟨m, hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hBC
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hm
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    omega
  have hp₂ : p₂ = -C * m := by
    have h1 : B * (p₂ + C * m) = 0 := by rw [hm] at h; linear_combination h
    have := (mul_eq_zero.mp h1).resolve_left hB0
    linarith
  have hD : p₂ ^ 2 - p₁ * (q : ℤ) = m * (C ^ 2 * m - p₁ * B) := by
    rw [hp₂, hm]; ring
  have hDne := hc.disc_ne
  rw [hD] at hDne
  have hf : C ^ 2 * m - p₁ * B ≠ 0 := fun h0 => hDne (by rw [h0, mul_zero])
  have hf1 : 1 ≤ |C ^ 2 * m - p₁ * B| := Int.one_le_abs hf
  have hdl := hc.disc_le
  rw [hD, abs_mul] at hdl
  have hqabs : (q : ℤ) = |B| * |m| := by
    rw [← abs_mul, ← hm, abs_of_pos hqZ]
  rw [hqabs] at hdl
  have hmpos : 0 < |m| := abs_pos.mpr hm0
  have hH0 : (0 : ℤ) ≤ H := by positivity
  have h2 : 64 * (H : ℤ) * |m| ≤ 9 * |B| * |m| := by nlinarith
  exact le_of_mul_le_mul_right h2 hmpos

/-- A vector orthogonal to two vectors with nonzero cross product is orthogonal to every vector
of zero determinant with them. -/
theorem perp_of_det {A B C a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℤ}
    (h0 : A * a₁ + B * a₂ + C * a₃ = 0) (h1 : A * b₁ + B * b₂ + C * b₃ = 0)
    (hdet : c₁ * (a₂ * b₃ - a₃ * b₂) + c₂ * (a₃ * b₁ - a₁ * b₃) + c₃ * (a₁ * b₂ - a₂ * b₁) = 0)
    (hn : ¬ (a₂ * b₃ - a₃ * b₂ = 0 ∧ a₃ * b₁ - a₁ * b₃ = 0 ∧ a₁ * b₂ - a₂ * b₁ = 0)) :
    A * c₁ + B * c₂ + C * c₃ = 0 := by
  by_cases n1 : a₂ * b₃ - a₃ * b₂ = 0
  · by_cases n2 : a₃ * b₁ - a₁ * b₃ = 0
    · have n3 : a₁ * b₂ - a₂ * b₁ ≠ 0 := fun h3 => hn ⟨n1, n2, h3⟩
      have e : (a₁ * b₂ - a₂ * b₁) * (A * c₁ + B * c₂ + C * c₃) = 0 := by
        linear_combination C * hdet + (c₂ * a₁ - c₁ * a₂) * h1 + (c₁ * b₂ - c₂ * b₁) * h0
      exact (mul_eq_zero.mp e).resolve_left n3
    · have e : (a₃ * b₁ - a₁ * b₃) * (A * c₁ + B * c₂ + C * c₃) = 0 := by
        linear_combination B * hdet + (c₁ * a₃ - c₃ * a₁) * h1 + (c₃ * b₁ - c₁ * b₃) * h0
      exact (mul_eq_zero.mp e).resolve_left n2
  · have e : (a₂ * b₃ - a₃ * b₂) * (A * c₁ + B * c₂ + C * c₃) = 0 := by
      linear_combination A * hdet + (c₃ * a₂ - c₂ * a₃) * h1 + (c₂ * b₃ - c₃ * b₂) * h0
    exact (mul_eq_zero.mp e).resolve_left n1

/-- **The line of a `K`-crowded sub-box.**  For `1 ≤ K`, the more than `K` centres of the
sub-box of a `K`-crowded root lie on one primitive line `(A, B, C)` (`boxKey_collinear`,
`crowded_common_poly`) with `A ≠ 0` (`no_vertical`), entries at most `5 · 2^h`, and
`4 K |A| ≤ 2^h` (`line_sep_scaled`, `TangentCount.card_le_of_sep`).  So the residual node
`CrowdedKCount` is about lines with leading coefficient below `2^h / (4K)`. -/
@[blueprint (title := "More than K centres in one sub-box lie on one primitive line with 4K|A| <= 2^h")]
theorem crowdedK_line {h K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : x ∈ crowdedK h K) :
    ∃ p₁ p₂ q, IsCentre (2 ^ h) x p₁ p₂ q ∧ ∃ A B C : ℤ, A ≠ 0 ∧
      Int.gcd A (Int.gcd B C) = 1 ∧ |A| ≤ 5 * 2 ^ h ∧ |B| ≤ 5 * 2 ^ h ∧ |C| ≤ 5 * 2 ^ h ∧
      A * p₁ + B * p₂ + C * (q : ℤ) = 0 ∧ 4 * K * |A| ≤ 2 ^ h := by
  classical
  obtain ⟨hxs, p₁, p₂, q, hc, S, hS, hP⟩ := hx
  have hcard : 0 < (S.erase (p₁, p₂, q)).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := (p₁, p₂, q))
    omega
  obtain ⟨⟨p₁', p₂', q'⟩, hP'⟩ := Finset.card_pos.mp hcard
  have hP'S := Finset.mem_of_mem_erase hP'
  have hP'0 : (p₁', p₂', q') ≠ (p₁, p₂, q) := Finset.ne_of_mem_erase hP'
  obtain ⟨hk', x', hx', hc'⟩ := hP _ hP'S
  replace hc' : IsCentre (2 ^ h) x' p₁' p₂' q' := hc'
  replace hk' : boxKey h p₂' q' = boxKey h p₂ q := hk'
  obtain ⟨-, hx0, hx1, -⟩ := hxs.1
  obtain ⟨-, hx'0, hx'1, -⟩ := hx'.1
  have hne : (p₁, p₂, q) ≠ (p₁', p₂', q') := fun e => hP'0 e.symm
  obtain ⟨A₀, B₀, C₀, hnz, hA₀, hB₀, hC₀, o1, o2, -⟩ :=
    crowded_common_poly hc hc' hc' hx0 hx1 hx'0 hx'1 hne hk' hk'
  have hg : Int.gcd A₀ (Int.gcd B₀ C₀) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    obtain ⟨hA0, h0'⟩ := h0
    have h0'' : (Int.gcd B₀ C₀ : ℤ) = 0 := h0'
    rw [Int.natCast_eq_zero, Int.gcd_eq_zero_iff] at h0''
    exact hnz ⟨hA0, h0''.1, h0''.2⟩
  obtain ⟨k, A, B, C, hk0, eA, eB, eC, hprim⟩ := exists_primitive A₀ B₀ C₀ hg
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk0
  have hsz : ∀ {u v : ℤ}, u = (k : ℤ) * v → |u| ≤ 5 * 2 ^ h → |v| ≤ 5 * 2 ^ h := by
    intro u v e hu
    rw [e, abs_mul, abs_of_pos hkZ] at hu
    have : |v| ≤ (k : ℤ) * |v| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    linarith
  have hperp0 : A * p₁ + B * p₂ + C * (q : ℤ) = 0 := by
    have : (k : ℤ) * (A * p₁ + B * p₂ + C * (q : ℤ)) = 0 := by
      rw [eA, eB, eC] at o1; linear_combination o1
    exact (mul_eq_zero.mp this).resolve_left hkZ.ne'
  have hperp1 : A * p₁' + B * p₂' + C * (q' : ℤ) = 0 := by
    have : (k : ℤ) * (A * p₁' + B * p₂' + C * (q' : ℤ)) = 0 := by
      rw [eA, eB, eC] at o2; linear_combination o2
    exact (mul_eq_zero.mp this).resolve_left hkZ.ne'
  have hq0 : 0 < q := by have := hc.q_large; omega
  -- every centre of the sub-box lies on the line
  have hcross : ¬ (p₂ * (q' : ℤ) - (q : ℤ) * p₂' = 0 ∧ (q : ℤ) * p₁' - p₁ * (q' : ℤ) = 0 ∧
      p₁ * p₂' - p₂ * p₁' = 0) := by
    rintro ⟨c1, c2, -⟩
    exact hne (prim_eq_of_prop hq0 hc.prim hc'.prim (by linarith) (by linarith))
  have hperp : ∀ P ∈ S, A * P.1 + B * P.2.1 + C * (P.2.2 : ℤ) = 0 := by
    intro P hPS
    obtain ⟨hkP, y, -, hcP⟩ := hP P hPS
    have hdet := boxKey_collinear hc hc' hcP hk' hkP
    have hdet' : (P.1 : ℤ) * (p₂ * (q' : ℤ) - (q : ℤ) * p₂') + P.2.1 * ((q : ℤ) * p₁' - p₁ * (q' : ℤ)) +
        (P.2.2 : ℤ) * (p₁ * p₂' - p₂ * p₁') = 0 := by
      rw [← hdet, Matrix.det_fin_three]
      simp
      ring
    exact perp_of_det hperp0 hperp1 hdet' hcross
  -- no vertical line
  have hA : A ≠ 0 := by
    intro hA0
    rw [hA0, Int.gcd_zero_left, Int.natAbs_natCast] at hprim
    have hl : B * p₂ + C * (q : ℤ) = 0 := by rw [hA0] at hperp0; linarith
    have hv := no_vertical hc hprim hl
    have hB5 := hsz eB hB₀
    have hpos : (0 : ℤ) < 2 ^ h := by positivity
    push_cast at hv
    linarith
  refine ⟨p₁, p₂, q, hc, A, B, C, hA, hprim, hsz eA hA₀, hsz eB hB₀, hsz eC hC₀, hperp0, ?_⟩
  -- the separation count
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 q := ⟨_, rfl⟩
  have hsame : ∀ P ∈ S, Nat.log 2 P.2.2 = j ∧
      ⌊(2 : ℝ) ^ (2 * j + 4 - h) * ((P.2.1 : ℝ) / P.2.2)⌋ = (boxKey h p₂ q).2 := by
    intro P hPS
    obtain ⟨hkP, -⟩ := hP P hPS
    have h1 : Nat.log 2 P.2.2 = Nat.log 2 q := congrArg Prod.fst hkP
    have h2 := congrArg Prod.snd hkP
    simp only [boxKey] at h2 ⊢
    rw [h1] at h2
    rw [hj]
    exact ⟨h1, h2⟩
  have hAn : 0 < 4 * A.natAbs := by
    have := Int.natAbs_pos.mpr hA
    omega
  have hAR : (((4 * A.natAbs : ℕ)) : ℝ) = 4 * |(A : ℝ)| := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_abs, ← Int.natCast_natAbs]
    norm_cast
  have hcount := card_le_of_sep S (fun P => (2 : ℝ) ^ (2 * j + 4 - h) * ((P.2.1 : ℝ) / P.2.2))
    (boxKey h p₂ q).2 (2 ^ h) (4 * A.natAbs) hAn (fun P hPS => (hsame P hPS).2) (by
      intro P hPS P' hPS' hPP
      obtain ⟨-, y, -, hcP⟩ := hP P hPS
      obtain ⟨-, y', -, hcP'⟩ := hP P' hPS'
      have hsep := line_sep_scaled hcP hcP' hA hprim (hperp P hPS) (hperp P' hPS')
        (hsame P hPS).1 (hsame P' hPS').1 hPP
      rw [hAR]
      push_cast
      exact hsep)
  have hKle : K ≤ 2 ^ h / (4 * A.natAbs) := by omega
  have hKmul : K * (4 * A.natAbs) ≤ 2 ^ h := (Nat.le_div_iff_mul_le hAn).mp hKle
  have hZ : ((K * (4 * A.natAbs) : ℕ) : ℤ) ≤ ((2 ^ h : ℕ) : ℤ) := by exact_mod_cast hKmul
  push_cast at hZ
  linarith

end NormalNumbers.BorelClass.CrowdedK
