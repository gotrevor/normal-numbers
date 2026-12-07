/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineSecondMoment

/-!
# The cost of absolute values after splitting quadratic roots by discriminant

Every nonempty finite root block has normalized absolute correlation cost at
least one, for any positive horizon and any sequence of frequencies. A monic
subfamily already supplies quadratically many distinct discriminants at bounded
height. Thus discriminant grouping followed by absolute values in the exponent
pairs cannot meet the affine second-moment budget. Signed correlations remain
essential; no bound for their sum is asserted here.
-/

namespace NormalNumbers.BorelClass.DiscriminantCost

open NormalNumbers AffineHeight AffineFourier AffineSecondMoment DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The triangle-inequality cost, including the diagonal. -/
noncomputable def absoluteCost (S : Finset ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    ‖rootSum S (f m - f n)‖) / (N : ℝ) ^ 2

/-- Modulating a block by one of its own points exposes a positive diagonal
in the transposed energy identity. -/
theorem anchored_energy (S : Finset ℝ) (f : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    (∑ x ∈ S, ‖∑ m ∈ Finset.range N, ee (f m * (x - y))‖ ^ 2) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (ee (-(f m - f n) * y) * rootSum S (f m - f n)).re := by
  have hex (x : ℝ) := congrArg Complex.re
    (sq_norm_sum_ee (fun m => f m * (x - y)) N)
  simp only [Complex.ofReal_re, Complex.re_sum] at hex
  simp_rw [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [rootSum, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← ee_add]
  congr 2
  ring

/-- The absolute pair cost of any nonempty block never tends to zero.
This is independent of separation, irrationality, and frequency growth. -/
@[blueprint (title := "Every nonempty spectral block costs at least one after pairwise absolute values")]
theorem one_le_absoluteCost (S : Finset ℝ) (hS : S.Nonempty)
    (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) : 1 ≤ absoluteCost S f N := by
  obtain ⟨y, hy⟩ := hS
  have hdiag : (N : ℝ) ^ 2 ≤
      ∑ x ∈ S, ‖∑ m ∈ Finset.range N, ee (f m * (x - y))‖ ^ 2 := by
    have h := Finset.single_le_sum
      (f := fun x => ‖∑ m ∈ Finset.range N, ee (f m * (x - y))‖ ^ 2)
      (fun x _ => sq_nonneg _) hy
    simpa [ee] using h
  rw [anchored_energy] at hdiag
  have hbound : (N : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ‖rootSum S (f m - f n)‖ := by
    refine hdiag.trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_)
    calc
      _ ≤ ‖ee (-(f m - f n) * y) * rootSum S (f m - f n)‖ :=
        Complex.re_le_norm _
      _ = _ := by rw [norm_mul, norm_ee, one_mul]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mpr (by
    simpa using hbound)

/-- The original signed moment is bounded by the ungrouped triangle cost. -/
theorem moment_le_absoluteCost (S : Finset ℝ) (b N : ℕ) (h : ℤ) :
    moment S b N h ≤ absoluteCost S (fun n => (h : ℝ) * (b : ℝ) ^ n) N := by
  rw [moment_eq]
  unfold absoluteCost
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
  rw [← mul_sub]
  exact Complex.re_le_norm _

/-- Summing the triangle costs pays at least once for every nonempty block. -/
theorem card_le_sum_absoluteCost {ι : Type*} (G : Finset ι) (S : ι → Finset ℝ)
    (hS : ∀ i ∈ G, (S i).Nonempty) (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    (G.card : ℝ) ≤ ∑ i ∈ G, absoluteCost (S i) f N := by
  calc
    _ = ∑ _i ∈ G, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => one_le_absoluteCost _ (hS i hi) f hN

/-- Primitive integer quadratics with positive leading coefficient, at the
original coefficient height, whose discriminant is exactly `D`. -/
def HasDiscriminant (H : ℕ) (D : ℤ) (x : ℝ) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ |a| ≤ H ∧ |b| ≤ H ∧ |c| ≤ H ∧
    Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1 ∧
    b ^ 2 - 4 * a * c = D ∧ (a : ℝ) * x ^ 2 + b * x + c = 0

noncomputable def discRoots (H : ℕ) (D : ℤ) : Finset ℝ :=
  (roots H).filter (HasDiscriminant H D)

/-- The full primitive-discriminant triangle cost for one Fourier mode. -/
noncomputable def discriminantCost (H b N : ℕ) (h : ℤ) : ℝ :=
  ∑ D ∈ Finset.Icc (0 : ℤ) (5 * (H : ℤ) ^ 2),
    absoluteCost (discRoots H D) (fun n => (h : ℝ) * (b : ℝ) ^ n) N

/-- An explicit rectangular family of monic polynomials `X² - 2u X + c`. -/
def rectangle (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (L + 1) (2 * L)).product (Finset.Icc 1 L)

def disc (t : ℕ × ℕ) : ℤ := 4 * ((t.1 : ℤ) ^ 2 - t.2)

theorem card_rectangle (L : ℕ) : (rectangle L).card = L ^ 2 := by
  simp [rectangle, Nat.card_Icc, show 2 * L - L = L by omega, pow_two]

theorem disc_injective (L : ℕ) : Set.InjOn disc (rectangle L) := by
  rintro ⟨u, c⟩ ht ⟨v, d⟩ hs he
  change (u, c) ∈ rectangle L at ht
  change (v, d) ∈ rectangle L at hs
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at ht hs
  dsimp [disc] at he
  have he' : (u : ℤ) ^ 2 - c = (v : ℤ) ^ 2 - d := by omega
  have huv : u = v := by
    have hu : (L : ℤ) + 1 ≤ u := by exact_mod_cast ht.1.1
    have hv : (L : ℤ) + 1 ≤ v := by exact_mod_cast hs.1.1
    have hc0 : (1 : ℤ) ≤ c := by exact_mod_cast ht.2.1
    have hc : (c : ℤ) ≤ L := by exact_mod_cast ht.2.2
    have hd0 : (1 : ℤ) ≤ d := by exact_mod_cast hs.2.1
    have hd : (d : ℤ) ≤ L := by exact_mod_cast hs.2.2
    rcases lt_trichotomy u v with h | h | h
    · have h' : (u : ℤ) + 1 ≤ v := by exact_mod_cast h
      nlinarith [sq_nonneg ((v : ℤ) - u - 1)]
    · exact h
    · have h' : (v : ℤ) + 1 ≤ u := by exact_mod_cast h
      nlinarith [sq_nonneg ((u : ℤ) - v - 1)]
  subst v
  have : c = d := by exact_mod_cast (show (c : ℤ) = d by linarith)
  subst d
  rfl

theorem radicand_bounds {L u c : ℕ} (ht : (u, c) ∈ rectangle L) :
    ((u : ℤ) - 1) ^ 2 < (u : ℤ) ^ 2 - c ∧
      (u : ℤ) ^ 2 - c < (u : ℤ) ^ 2 := by
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at ht
  have hu : (L : ℤ) + 1 ≤ u := by exact_mod_cast ht.1.1
  have hc : (c : ℤ) ≤ L := by exact_mod_cast ht.2.2
  have hc0 : (1 : ℤ) ≤ c := by exact_mod_cast ht.2.1
  constructor <;> nlinarith

theorem not_isSquare_between {u d : ℤ} (hu : 0 < u)
    (hlo : (u - 1) ^ 2 < d) (hhi : d < u ^ 2) : ¬ IsSquare d := by
  rintro ⟨v, rfl⟩
  have hv : |v| ^ 2 = v * v := by rw [sq_abs, pow_two]
  have hl : u - 1 < |v| := by
    by_contra h
    have hle : |v| ≤ u - 1 := le_of_not_gt h
    nlinarith [abs_nonneg v]
  have hh : |v| < u := by
    by_contra h
    have hle : u ≤ |v| := le_of_not_gt h
    nlinarith [abs_nonneg v]
  omega

/-- Each member of the rectangle supplies an actual irrational root in `(0,1)`
of a primitive monic polynomial, with the stated discriminant and height. -/
@[blueprint (title := "A bounded-height monic family supplies quadratically many discriminants")]
theorem discRoots_nonempty {L H : ℕ} (hH : 4 * L ≤ H)
    {t : ℕ × ℕ} (ht : t ∈ rectangle L) : (discRoots H (disc t)).Nonempty := by
  rcases t with ⟨u, c⟩
  have hbounds := radicand_bounds ht
  have htb := ht
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at htb
  have hu0 : (0 : ℤ) < u := by exact_mod_cast (show 0 < u by omega)
  have hd0 : (0 : ℤ) ≤ (u : ℤ) ^ 2 - c := by nlinarith [sq_nonneg ((u : ℤ) - 1)]
  have hns := not_isSquare_between hu0 hbounds.1 hbounds.2
  let d : ℤ := (u : ℤ) ^ 2 - c
  let x : ℝ := u - Real.sqrt d
  have hirr : Irrational x :=
    ((irrational_sqrt_intCast_iff_of_nonneg hd0).mpr hns).natCast_sub u
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (u : ℝ) ^ 2 - c := by
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ d by dsimp [d]; exact_mod_cast hd0)]
    dsimp [d]
    push_cast
    rfl
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hlo : ((u : ℝ) - 1) ^ 2 < (u : ℝ) ^ 2 - c := by exact_mod_cast hbounds.1
  have hhi : (u : ℝ) ^ 2 - c < (u : ℝ) ^ 2 := by exact_mod_cast hbounds.2
  have hx0 : 0 < x := by dsimp [x]; nlinarith
  have hx1 : x < 1 := by dsimp [x]; nlinarith
  have heq : x ^ 2 + (-2 * (u : ℝ)) * x + c = 0 := by dsimp [x]; nlinarith
  have hH1 : (1 : ℤ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hb : |(-2 * (u : ℤ))| ≤ (H : ℤ) := by
    rw [abs_mul, show |(-2 : ℤ)| = 2 by norm_num, abs_of_nonneg hu0.le]
    exact_mod_cast (show 2 * u ≤ H by omega)
  have hc : |(c : ℤ)| ≤ (H : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg c)]
    exact_mod_cast (show c ≤ H by omega)
  have hp : (1 : ℝ) * x ^ 2 + ((-2 * (u : ℤ) : ℤ) : ℝ) * x + (c : ℤ) = 0 := by
    push_cast
    simpa using heq
  refine ⟨x, Finset.mem_filter.mpr ⟨(mem_roots H x).mpr ?_, ?_⟩⟩
  · exact ⟨hirr, hx0, hx1, by simp,
      1, -2 * (u : ℤ), c, by norm_num, by simpa using hH1, hb, hc, hp⟩
  · refine ⟨1, -2 * (u : ℤ), c, by norm_num, by simpa using hH1, hb, hc,
      by simp, ?_, hp⟩
    dsimp [disc]
    ring

theorem disc_mem_Icc {L H : ℕ} (hH : 4 * L ≤ H)
    {t : ℕ × ℕ} (ht : t ∈ rectangle L) :
    disc t ∈ Finset.Icc (0 : ℤ) (5 * (H : ℤ) ^ 2) := by
  rcases t with ⟨u, c⟩
  have hbounds := radicand_bounds ht
  simp only [rectangle, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at ht
  have hu : (u : ℤ) ≤ 2 * L := by exact_mod_cast ht.1.2
  have hh : 4 * (L : ℤ) ≤ H := by exact_mod_cast hH
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg _
  have hu0 : (0 : ℤ) ≤ u := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg _
  simp only [Finset.mem_Icc, disc]
  constructor
  · nlinarith [sq_nonneg ((u : ℤ) - 1)]
  · nlinarith [sq_nonneg ((H : ℤ) - 2 * u)]

theorem absoluteCost_nonneg (S : Finset ℝ) (f : ℕ → ℝ) (N : ℕ) :
    0 ≤ absoluteCost S f N := by
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (sq_nonneg _)

/-- Sharp known-answer control: a singleton pays exactly one. -/
theorem absoluteCost_singleton (x : ℝ) (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    absoluteCost {x} f N = 1 := by
  simp only [absoluteCost, rootSum, Finset.sum_singleton, norm_ee,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← pow_two, div_self (by positivity : (N : ℝ) ^ 2 ≠ 0)]

@[simp] theorem absoluteCost_zero_horizon (S : Finset ℝ) (f : ℕ → ℝ) :
    absoluteCost S f 0 = 0 := by simp [absoluteCost]

@[simp] theorem absoluteCost_empty (f : ℕ → ℝ) (N : ℕ) :
    absoluteCost ∅ f N = 0 := by simp [absoluteCost, rootSum]

/-- At height `H ≥ 4L`, discriminantwise pairwise absolute values cost at
least `L²`, independently of base, mode, and positive horizon. -/
@[blueprint (title := "Discriminantwise absolute correlation cost has a quadratic height floor")]
theorem sq_le_discriminantCost {L H N : ℕ} (hH : 4 * L ≤ H) (hN : 0 < N)
    (b : ℕ) (h : ℤ) : (L : ℝ) ^ 2 ≤ discriminantCost H b N h := by
  classical
  let G := (rectangle L).image disc
  have hcard : G.card = L ^ 2 := by
    rw [Finset.card_image_of_injOn (disc_injective L), card_rectangle]
  have hG : ∀ D ∈ G, (discRoots H D).Nonempty := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
    exact discRoots_nonempty hH ht
  have hsub : G ⊆ Finset.Icc (0 : ℤ) (5 * (H : ℤ) ^ 2) := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
    exact disc_mem_Icc hH ht
  calc
    (L : ℝ) ^ 2 = (G.card : ℝ) := by rw [hcard]; norm_cast
    _ ≤ ∑ D ∈ G, absoluteCost (discRoots H D)
        (fun n => (h : ℝ) * (b : ℝ) ^ n) N :=
      card_le_sum_absoluteCost G _ hG _ hN
    _ ≤ discriminantCost H b N h :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun D _ _ => absoluteCost_nonneg _ _ _)

/-- Even one mode's absolute discriminant cost exceeds the full affine
second-moment budget. This is a refutation of that envelope, not of the signed
moment estimate or `PolynomialFourierScarcity`. -/
@[blueprint (title := "Absolute discriminant grouping cannot meet the affine scarcity budget")]
theorem not_discriminantCost_lt_affine_budget {H M N : ℕ}
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 0 < N) (b : ℕ) (h : ℤ)
    {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) :
    ¬ discriminantCost (9 * H * M ^ 2) b N h < (M : ℝ) ^ 2 * delta ^ 2 := by
  have hheight : 4 * M ^ 2 ≤ 9 * H * M ^ 2 := by nlinarith
  have hfloor := sq_le_discriminantCost hheight hN b h
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : delta ^ 2 ≤ 1 := by nlinarith
  push_cast at hfloor
  have hM2 : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hbudget : (M : ℝ) ^ 2 * delta ^ 2 ≤ ((M : ℝ) ^ 2) ^ 2 := by nlinarith
  exact not_lt_of_ge (hbudget.trans hfloor)

/-- The full signed-mode union only increases the obstruction. -/
theorem not_sum_discriminantCost_lt_affine_budget {H M N K : ℕ}
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 0 < N) (hK : 1 ≤ K) (b : ℕ)
    {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) :
    ¬ (∑ h ∈ modes ((2 * M + 1) * K),
      discriminantCost (9 * H * M ^ 2) b N h) < (M : ℝ) ^ 2 * delta ^ 2 := by
  have hmode : (1 : ℤ) ∈ modes ((2 * M + 1) * K) := by
    rw [mem_modes]
    norm_num
    nlinarith
  have hle := Finset.single_le_sum
    (f := fun h => discriminantCost (9 * H * M ^ 2) b N h)
    (fun h _ => Finset.sum_nonneg fun D _ => absoluteCost_nonneg _ _ _) hmode
  intro hlt
  exact not_discriminantCost_lt_affine_budget hH hM hN b 1 hd0 hd1 (hle.trans_lt hlt)

/-- A smaller envelope: take only the absolute real part of each correlation. -/
noncomputable def realAbsoluteCost (S : Finset ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    |(rootSum S (f m - f n)).re|) / (N : ℝ) ^ 2

theorem moment_le_realAbsoluteCost (S : Finset ℝ) (b N : ℕ) (h : ℤ) :
    moment S b N h ≤ realAbsoluteCost S (fun n => (h : ℝ) * (b : ℝ) ^ n) N := by
  rw [moment_eq]
  unfold realAbsoluteCost
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
  rw [← mul_sub]
  exact le_abs_self _

lemma real_anchor_bound (t y : ℝ) (z : ℂ) :
    (ee (-t * y) * z).re + (ee (-t * -y) * z).re ≤ 2 * |z.re| := by
  have h1 : ee (-t * y) = (starRingEnd ℂ) (ee (t * y)) := by
    rw [conj_ee]
    congr 1
    ring
  have h2 : ee (-t * -y) = ee (t * y) := by congr 1; ring
  have ha : |(ee (t * y)).re| ≤ 1 := by
    simpa only [norm_ee] using Complex.abs_re_le_norm (ee (t * y))
  have hmul : (ee (t * y)).re * z.re ≤ |z.re| := by
    calc
      _ ≤ |(ee (t * y)).re * z.re| := le_abs_self _
      _ = |(ee (t * y)).re| * |z.re| := abs_mul _ _
      _ ≤ 1 * |z.re| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = _ := one_mul _
  rw [h1, h2]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith

/-- Retaining real parts before taking absolute values still pays at least
one half per nonempty block. This rules out that cosmetic repair. -/
@[blueprint (title := "Absolute real correlations still have a positive cost per root block")]
theorem half_le_realAbsoluteCost (S : Finset ℝ) (hS : S.Nonempty)
    (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) : (1 : ℝ) / 2 ≤ realAbsoluteCost S f N := by
  obtain ⟨y, hy⟩ := hS
  have hdiag : (N : ℝ) ^ 2 ≤
      ∑ x ∈ S, ‖∑ m ∈ Finset.range N, ee (f m * (x - y))‖ ^ 2 := by
    have h := Finset.single_le_sum
      (f := fun x => ‖∑ m ∈ Finset.range N, ee (f m * (x - y))‖ ^ 2)
      (fun x _ => sq_nonneg _) hy
    simpa [ee] using h
  have hnonneg : 0 ≤ ∑ x ∈ S,
      ‖∑ m ∈ Finset.range N, ee (f m * (x - -y))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum := hdiag.trans (le_add_of_nonneg_right hnonneg)
  rw [anchored_energy, anchored_energy, ← Finset.sum_add_distrib] at hsum
  have hbound : (N : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        2 * |(rootSum S (f m - f n)).re| := by
    refine hsum.trans (Finset.sum_le_sum fun m _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => real_anchor_bound _ _ _
  simp_rw [← Finset.mul_sum] at hbound
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mpr
  linarith

noncomputable def discriminantRealCost (H b N : ℕ) (h : ℤ) : ℝ :=
  ∑ D ∈ Finset.Icc (0 : ℤ) (5 * (H : ℤ) ^ 2),
    realAbsoluteCost (discRoots H D) (fun n => (h : ℝ) * (b : ℝ) ^ n) N

theorem realAbsoluteCost_nonneg (S : Finset ℝ) (f : ℕ → ℝ) (N : ℕ) :
    0 ≤ realAbsoluteCost S f N :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (sq_nonneg _)

theorem half_sq_le_discriminantRealCost {L H N : ℕ} (hH : 4 * L ≤ H) (hN : 0 < N)
    (b : ℕ) (h : ℤ) : (L : ℝ) ^ 2 / 2 ≤ discriminantRealCost H b N h := by
  classical
  let G := (rectangle L).image disc
  have hcard : G.card = L ^ 2 := by
    rw [Finset.card_image_of_injOn (disc_injective L), card_rectangle]
  have hsub : G ⊆ Finset.Icc (0 : ℤ) (5 * (H : ℤ) ^ 2) := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
    exact disc_mem_Icc hH ht
  calc
    (L : ℝ) ^ 2 / 2 = ∑ _D ∈ G, (1 : ℝ) / 2 := by simp [hcard, div_eq_mul_inv]
    _ ≤ ∑ D ∈ G, realAbsoluteCost (discRoots H D)
        (fun n => (h : ℝ) * (b : ℝ) ^ n) N := by
      refine Finset.sum_le_sum fun D hD => ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
      exact half_le_realAbsoluteCost _ (discRoots_nonempty hH ht) _ hN
    _ ≤ discriminantRealCost H b N h :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun D _ _ => realAbsoluteCost_nonneg _ _ _)

theorem not_discriminantRealCost_lt_affine_budget {H M N : ℕ}
    (hH : 1 ≤ H) (hM : 2 ≤ M) (hN : 0 < N) (b : ℕ) (h : ℤ)
    {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) :
    ¬ discriminantRealCost (9 * H * M ^ 2) b N h < (M : ℝ) ^ 2 * delta ^ 2 := by
  have hheight : 4 * M ^ 2 ≤ 9 * H * M ^ 2 := by nlinarith
  have hfloor := half_sq_le_discriminantRealCost hheight hN b h
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : delta ^ 2 ≤ 1 := by nlinarith
  push_cast at hfloor
  have hM2 : 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hbudget : (M : ℝ) ^ 2 * delta ^ 2 ≤ ((M : ℝ) ^ 2) ^ 2 / 2 := by nlinarith
  exact not_lt_of_ge (hbudget.trans hfloor)

theorem not_sum_discriminantRealCost_lt_affine_budget {H M N K : ℕ}
    (hH : 1 ≤ H) (hM : 2 ≤ M) (hN : 0 < N) (hK : 1 ≤ K) (b : ℕ)
    {delta : ℝ} (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) :
    ¬ (∑ h ∈ modes ((2 * M + 1) * K),
      discriminantRealCost (9 * H * M ^ 2) b N h) < (M : ℝ) ^ 2 * delta ^ 2 := by
  have hmode : (1 : ℤ) ∈ modes ((2 * M + 1) * K) := by
    rw [mem_modes]
    norm_num
    nlinarith
  have hle := Finset.single_le_sum
    (f := fun h => discriminantRealCost (9 * H * M ^ 2) b N h)
    (fun h _ => Finset.sum_nonneg fun D _ => realAbsoluteCost_nonneg _ _ _) hmode
  intro hlt
  exact not_discriminantRealCost_lt_affine_budget hH hM hN b 1 hd0 hd1 (hle.trans_lt hlt)

end NormalNumbers.BorelClass.DiscriminantCost
