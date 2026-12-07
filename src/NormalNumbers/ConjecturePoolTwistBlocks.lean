/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistGap
import NormalNumbers.ConjecturePoolTwistShift
import Mathlib.Data.Nat.Digits.Lemmas
import Architect

/-!
# The near share and the ternary boundaries of `c · 2^n`: what "the limit is not `δ₀`" says

The lane's open statements bound the share of *near* sites of a twisted triangle
(`TwistZones.nearSites`): sites `(n, j)` where the `r` ternary digits of `c · 2^n` just below
position `j` are all `0` or all `2`.  The lane's notes say that for the powers of two not even the
weakest such bound, a share bounded away from `1`, is known, and read this as a statement about
sparse signed ternary representations of `2^n`.  Until this file that reading was prose.  Here it
is an equivalence with a count of digit boundaries, for every twist and every `N`, so the place of
the lane's weakest open statement in the literature on digits of `a^n` in base `b` is a theorem.

* `tdigit c n i`: the ternary digit of `c · 2^n` at position `i`.  For `c = 1` it is the digit of
  `2^n` given by `Nat.digits` (`tdigit_one_eq_getD`).
* `IsBroken c (n, j)`: the digit at position `j - 1` is `1`, or differs from the digit at position
  `j - 2`.  `brokenSites c N` is the set of broken sites of the triangle; its cardinality is the sum
  over the rows `n ≤ N` of the number of positions below `height n` that carry a `1` or start a
  new block of equal digits.  `changeSites c N` (second clause only) counts the digit changes.
* `disjoint_nearSites_brokenSites`, `card_nearSites_add_card_brokenSites_le`: for `r ≥ 2` a near
  site is not broken, so `#near + #broken ≤ #sites`.
* `near_of_not_broken`, `card_sites_le`: a site `(n, j)` with `j ≥ r` and no broken site among
  `(n, j), …, (n, j - r + 1)` is near, so `#sites ≤ #near + r · #broken + r · N`.
* `share_lt_one_iff_boundaryDensity`: **the dictionary.**  For any choice of residues `cN N`, the
  near share is eventually at most `1 - κ` at some scale, for some `κ > 0`, if and only if the
  broken sites are eventually a positive proportion of the triangle.
* `powTwo_share_lt_one_iff`: the case of the powers of two.  "No limit of the triangle of `2^n` is
  the point mass at `0`" (along any sequence of cutoffs the near share stays below `1 - κ`) is
  equivalent to: the number of ternary digits of `2^n` that are `1` or start a new block is at
  least `κ' n` on average over `n ≤ N`.
* `boundaryDensity_of_zoneWeight`, `boundaryDensity_one_of_zoneWeight`,
  `boundaryDensity_of_halfAtom`: the lane's Props imply that linear average count, for the twist,
  for the powers of two, and (Half-Atom) for every unit twist.
* `share_lt_one_of_changeDensity`: a linear average number of digit *changes* is sufficient.

## Why this matters for the crux (difficulty check)

The known lower bounds for these counts are far from linear.  Stewart 1980, Theorems 1 and 2, and
Bugeaud-Cipu-Mignotte as quoted in Bugeaud's book (Theorem 6.9) bound from below the number of
nonzero digits, or of digit changes, of `2^n` in base 3 by about `log n / log log n` (sources read
for `docs/conjecture-pool/ternary-senary-check.md`, Part E; they are context, not inputs, and no
theorem here depends on them).  By `powTwo_share_lt_one_iff` and
`boundaryDensity_one_of_zoneWeight`, a proof of `ZoneWeight (natDigits 1)`, or of any bound
`< 1` on the near share of the powers of two, gives a linear lower bound on average.  That is the
gap a mechanism for the crux has to cross.

Everything in this file is proved and unconditional.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistBlocks

open TwistReset TwistZones TwistAmplify TwistShift Filter

/-! ### Digits and broken sites -/

/-- The ternary digit of `c · 2^n` at position `i`. -/
def tdigit (c n i : ℕ) : ℕ := c * 2 ^ n / 3 ^ i % 3

theorem tdigit_lt (c n i : ℕ) : tdigit c n i < 3 := Nat.mod_lt _ (by decide)

/-- For the powers of two, `tdigit` is the digit of `2^n` in base 3. -/
theorem tdigit_one_eq_getD (n i : ℕ) : tdigit 1 n i = (Nat.digits 3 (2 ^ n)).getD i 0 := by
  rw [Nat.getD_digits _ _ (by decide : 2 ≤ 3), tdigit, one_mul]

/-- The digit below position `j` can be read from the residue modulo `3^j`. -/
theorem tdigit_eq_of_lt (c n : ℕ) {i j : ℕ} (hij : i < j) :
    tdigit c n i = c * 2 ^ n % 3 ^ j / 3 ^ i % 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  rw [tdigit, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero m))]

/-- A site is *broken* when the digit just below it is `1`, or differs from the digit below that
one: the position `j - 1` carries a `1` or starts a new block of equal digits. -/
def IsBroken (c : ℕ) (p : ℕ × ℕ) : Prop :=
  tdigit c p.1 (p.2 - 1) = 1 ∨ (2 ≤ p.2 ∧ tdigit c p.1 (p.2 - 1) ≠ tdigit c p.1 (p.2 - 2))

/-- The second clause alone: a digit change between positions `j - 2` and `j - 1`. -/
def IsChange (c : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ≤ p.2 ∧ tdigit c p.1 (p.2 - 1) ≠ tdigit c p.1 (p.2 - 2)

/-- The broken sites of the triangle through row `N`. -/
noncomputable def brokenSites (c N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter (IsBroken c)

/-- The sites of the triangle through row `N` at a digit change. -/
noncomputable def changeSites (c N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter (IsChange c)

theorem mem_brokenSites {c N : ℕ} {p : ℕ × ℕ} :
    p ∈ brokenSites c N ↔ p ∈ sites 2 3 N Set.univ ∧ IsBroken c p := by
  classical
  simp [brokenSites]

theorem mem_changeSites {c N : ℕ} {p : ℕ × ℕ} :
    p ∈ changeSites c N ↔ p ∈ sites 2 3 N Set.univ ∧ IsChange c p := by
  classical
  simp [changeSites]

theorem mem_sites_iff {N n j : ℕ} :
    (n, j) ∈ sites 2 3 N Set.univ ↔ 1 ≤ n ∧ n ≤ N ∧ 1 ≤ j ∧ 3 ^ j ≤ 2 ^ n := by
  simp [mem_sites (by decide : 2 ≤ 3)]

theorem brokenSites_subset (c N : ℕ) : brokenSites c N ⊆ sites 2 3 N Set.univ :=
  fun _ hp => (mem_brokenSites.mp hp).1

theorem changeSites_subset_brokenSites (c N : ℕ) : changeSites c N ⊆ brokenSites c N :=
  fun _ hp => mem_brokenSites.mpr ⟨(mem_changeSites.mp hp).1, Or.inr (mem_changeSites.mp hp).2⟩

/-- The broken sites through row `N` depend on the twist modulo `3^height N` only. -/
theorem brokenSites_mod (c N : ℕ) : brokenSites (c % 3 ^ height N) N = brokenSites c N := by
  classical
  have hd : ∀ n j i : ℕ, (n, j) ∈ sites 2 3 N Set.univ → i < j →
      tdigit (c % 3 ^ height N) n i = tdigit c n i := by
    intro n j i hp hij
    obtain ⟨hn, hnN, hj, hpow⟩ := mem_sites_iff.mp hp
    have hjN : j ≤ height N :=
      (Nat.le_log_of_pow_le (by decide) hpow).trans
        (Nat.log_monotone (Nat.pow_le_pow_right (by decide) hnN))
    rw [tdigit_eq_of_lt _ _ hij, tdigit_eq_of_lt _ _ hij]
    have hmod : c % 3 ^ height N * 2 ^ n % 3 ^ j = c * 2 ^ n % 3 ^ j :=
      (((Nat.mod_modEq c (3 ^ height N)).of_dvd (pow_dvd_pow 3 hjN)).mul_right (2 ^ n))
    rw [hmod]
  ext ⟨n, j⟩
  rw [mem_brokenSites, mem_brokenSites]
  refine and_congr_right fun hp => ?_
  have hj : 1 ≤ j := (mem_sites_iff.mp hp).2.2.1
  unfold IsBroken
  dsimp only
  rw [hd n j (j - 1) hp (by omega)]
  constructor
  · rintro (h | ⟨h2, h⟩)
    · exact Or.inl h
    · rw [hd n j (j - 2) hp (by omega)] at h
      exact Or.inr ⟨h2, h⟩
  · rintro (h | ⟨h2, h⟩)
    · exact Or.inl h
    · rw [← hd n j (j - 2) hp (by omega)] at h
      exact Or.inr ⟨h2, h⟩

/-! ### A near site is not broken -/

/-- For `r ≥ 2` a near site is not broken: its two top digits are both `0` or both `2`. -/
theorem not_isBroken_of_mem_nearSites {c N r n j : ℕ} (hr : 2 ≤ r)
    (h : (n, j) ∈ nearSites c N r) : ¬ IsBroken c (n, j) := by
  obtain ⟨⟨hn, hnN, hj, hpow⟩, hnear⟩ := mem_nearSites_iff.mp h
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h9 : 9 ≤ 3 ^ r := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hρ : c * 2 ^ n % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt _ (by positivity)
  have hm1 : tdigit c n m = c * 2 ^ n % 3 ^ (m + 1) / 3 ^ m % 3 :=
    tdigit_eq_of_lt c n (Nat.lt_succ_self m)
  have e1 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
  unfold IsBroken
  dsimp only
  rw [Nat.add_sub_cancel]
  rcases hnear with h0 | h1
  · -- near zero: the residue is below `3^(m+1) / 9`
    have h9ρ : 9 * (c * 2 ^ n % 3 ^ (m + 1)) < 3 ^ (m + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h9) h0
    have hd1 : tdigit c n m = 0 := by
      rw [hm1, Nat.div_eq_of_lt (by omega)]
    rintro (hb | ⟨h2, hb⟩)
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e2 : 3 ^ (k + 1 + 1) = 9 * 3 ^ k := by ring
      have hd2 : tdigit c n k = 0 := by
        rw [tdigit_eq_of_lt c n (by omega : k < k + 1 + 1), Nat.div_eq_of_lt (by omega)]
      apply hb
      rw [hd1]
      have e3 : k + 1 + 1 - 2 = k := by omega
      rw [e3, hd2]
  · -- near one: the residue is at least `8/9` of `3^(m+1)`
    have h9ρ : 9 * (3 ^ (m + 1) - c * 2 ^ n % 3 ^ (m + 1)) ≤ 3 ^ (m + 1) :=
      le_trans (Nat.mul_le_mul_right _ h9) h1
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      subst hm0'
      norm_num at h9ρ hρ
      omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e2 : 3 ^ (k + 1 + 1) = 9 * 3 ^ k := by ring
    have e2' : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    have hlo : 8 * 3 ^ k ≤ c * 2 ^ n % 3 ^ (k + 1 + 1) := by omega
    have hhi : c * 2 ^ n % 3 ^ (k + 1 + 1) < 9 * 3 ^ k := by omega
    have hd1 : tdigit c n (k + 1) = 2 := by
      rw [hm1, Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]
    have hd2 : tdigit c n k = 2 := by
      rw [tdigit_eq_of_lt c n (by omega : k < k + 1 + 1),
        Nat.div_eq_of_lt_le (k := 8) (by omega) (by omega)]
    rintro (hb | ⟨h2, hb⟩)
    · omega
    · apply hb
      have e3 : k + 1 + 1 - 2 = k := by omega
      rw [hd1, e3, hd2]

/-- For `r ≥ 2` the near sites and the broken sites are disjoint. -/
theorem disjoint_nearSites_brokenSites (c N : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (nearSites c N r) (brokenSites c N) := by
  rw [Finset.disjoint_left]
  rintro ⟨n, j⟩ hnear hbroken
  exact not_isBroken_of_mem_nearSites hr hnear (mem_brokenSites.mp hbroken).2

theorem nearSites_subset_sites (c N r : ℕ) : nearSites c N r ⊆ sites 2 3 N Set.univ := by
  rintro ⟨n, j⟩ h
  exact mem_sites_iff.mpr (mem_nearSites_iff.mp h).1

/-- **Broken sites are not near**: for `r ≥ 2`, `#near + #broken ≤ #sites`. -/
@[blueprint (title := "Near sites and digit boundaries are disjoint: near + broken is at most the triangle")]
theorem card_nearSites_add_card_brokenSites_le (c N : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (nearSites c N r).card + (brokenSites c N).card ≤ (sites 2 3 N Set.univ).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_nearSites_brokenSites c N hr)]
  exact Finset.card_le_card
    (Finset.union_subset (nearSites_subset_sites c N r) (brokenSites_subset c N))

/-! ### A window without a broken site is near -/

/-- If the `r` lowest ternary digits of `y` are all `0`, then `3^r ∣ y`. -/
theorem mod_pow_eq_zero_of_digits {y r : ℕ} (h : ∀ i < r, y / 3 ^ i % 3 = 0) : y % 3 ^ r = 0 := by
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    rw [Nat.mod_pow_succ, ih fun i hi => h i (by omega), h r (Nat.lt_succ_self r), mul_zero,
      add_zero]

/-- If the `r` lowest ternary digits of `y` are all `2`, then `y ≡ -1` modulo `3^r`. -/
theorem mod_pow_add_one_of_digits {y r : ℕ} (h : ∀ i < r, y / 3 ^ i % 3 = 2) :
    y % 3 ^ r + 1 = 3 ^ r := by
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have ih' := ih fun i hi => h i (by omega)
    rw [Nat.mod_pow_succ, h r (Nat.lt_succ_self r)]
    have e : 3 ^ (r + 1) = 3 * 3 ^ r := by ring
    omega

/-- **A window without a broken site is near.**  If `r ≤ j` and none of the sites
`(n, j), (n, j - 1), …, (n, j - r + 1)` is broken, then the `r` digits below position `j` are all
`0` or all `2`, and the site `(n, j)` is near at scale `r`. -/
theorem near_of_not_broken {c N r n j : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j)
    (hp : (n, j) ∈ sites 2 3 N Set.univ) (hnb : ∀ t < r, ¬ IsBroken c (n, j - t)) :
    (n, j) ∈ nearSites c N r := by
  have hsite := mem_sites_iff.mp hp
  -- the digits `j - 1 - t`, `t < r`, are all equal to the top one
  have hconst : ∀ t < r, tdigit c n (j - 1 - t) = tdigit c n (j - 1) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h1 := hnb t (by omega)
      unfold IsBroken at h1
      dsimp only at h1
      have h2 : ¬ (2 ≤ j - t ∧ tdigit c n (j - t - 1) ≠ tdigit c n (j - t - 2)) :=
        fun hc => h1 (Or.inr hc)
      have h3 : tdigit c n (j - t - 1) = tdigit c n (j - t - 2) := by
        by_contra hne
        exact h2 ⟨by omega, hne⟩
      have e1 : j - 1 - (t + 1) = j - t - 2 := by omega
      have e2 : j - 1 - t = j - t - 1 := by omega
      rw [e1, ← h3, ← e2]
      exact ih (by omega)
  have htop : tdigit c n (j - 1) ≠ 1 := by
    have h1 := hnb 0 (by omega)
    unfold IsBroken at h1
    dsimp only at h1
    exact fun hc => h1 (Or.inl (by simpa using hc))
  -- the digits of `y = c 2^n / 3^(j - r)` below `r`
  have hy : ∀ i < r, c * 2 ^ n / 3 ^ (j - r) / 3 ^ i % 3 = tdigit c n (j - 1) := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    have e : j - r + i = j - 1 - (r - 1 - i) := by omega
    rw [e]
    exact hconst (r - 1 - i) (by omega)
  have hsplit : 3 ^ j = 3 ^ (j - r) * 3 ^ r := by rw [← pow_add]; congr 1; omega
  have hdiv : c * 2 ^ n % 3 ^ j / 3 ^ (j - r) = c * 2 ^ n / 3 ^ (j - r) % 3 ^ r := by
    rw [hsplit, Nat.mod_mul_right_div_self]
  have hpos : 0 < 3 ^ (j - r) := by positivity
  rw [mem_nearSites_iff]
  refine ⟨hsite, ?_⟩
  have hlt := tdigit_lt c n (j - 1)
  have hcases : tdigit c n (j - 1) = 0 ∨ tdigit c n (j - 1) = 2 := by omega
  rcases hcases with h0 | h2
  · -- all digits `0`: near zero
    left
    have hz := mod_pow_eq_zero_of_digits (y := c * 2 ^ n / 3 ^ (j - r)) (r := r)
      (fun i hi => by rw [hy i hi, h0])
    rw [← hdiv] at hz
    have hlt' : c * 2 ^ n % 3 ^ j < 3 ^ (j - r) := by
      rcases (Nat.div_eq_zero_iff).mp hz with h | h
      · omega
      · exact h
    calc 3 ^ r * (c * 2 ^ n % 3 ^ j) < 3 ^ r * 3 ^ (j - r) :=
          Nat.mul_lt_mul_of_pos_left hlt' (by positivity)
      _ = 3 ^ j := by rw [hsplit, mul_comm]
  · -- all digits `2`: near one
    right
    have hz := mod_pow_add_one_of_digits (y := c * 2 ^ n / 3 ^ (j - r)) (r := r)
      (fun i hi => by rw [hy i hi, h2])
    rw [← hdiv] at hz
    have hge : (c * 2 ^ n % 3 ^ j / 3 ^ (j - r)) * 3 ^ (j - r) ≤ c * 2 ^ n % 3 ^ j :=
      Nat.div_mul_le_self _ _
    have hle : 3 ^ j - c * 2 ^ n % 3 ^ j ≤ 3 ^ (j - r) := by
      have e : 3 ^ j = (c * 2 ^ n % 3 ^ j / 3 ^ (j - r) + 1) * 3 ^ (j - r) := by
        rw [hz, hsplit, mul_comm]
      have e' : (c * 2 ^ n % 3 ^ j / 3 ^ (j - r) + 1) * 3 ^ (j - r) =
          c * 2 ^ n % 3 ^ j / 3 ^ (j - r) * 3 ^ (j - r) + 3 ^ (j - r) := by ring
      omega
    calc 3 ^ r * (3 ^ j - c * 2 ^ n % 3 ^ j) ≤ 3 ^ r * 3 ^ (j - r) :=
          Nat.mul_le_mul_left _ hle
      _ = 3 ^ j := by rw [hsplit, mul_comm]

/-- **Sites are near, or within `r` above a broken site, or in the lowest `r` columns**:
`#sites ≤ #near + r · #broken + r · N`. -/
@[blueprint (title := "A site that is not near has a digit boundary within r positions below it")]
theorem card_sites_le (c N : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (sites 2 3 N Set.univ).card ≤
      (nearSites c N r).card + r * (brokenSites c N).card + r * N := by
  classical
  have hsub : sites 2 3 N Set.univ ⊆ nearSites c N r ∪
      ((brokenSites c N ×ˢ Finset.range r).image fun z => (z.1.1, z.1.2 + z.2)) ∪
      (Finset.Icc 1 N ×ˢ Finset.range r) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨hn, hnN, hj, hpow⟩ := mem_sites_iff.mp hp
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hjr : j < r
    · right
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hnN⟩, Finset.mem_range.mpr hjr⟩
    · left
      by_cases hnear : (n, j) ∈ nearSites c N r
      · exact Or.inl hnear
      · right
        have hex : ∃ t < r, IsBroken c (n, j - t) := by
          by_contra hno
          push_neg at hno
          exact hnear (near_of_not_broken hr (by omega) hp hno)
        obtain ⟨t, ht, hb⟩ := hex
        have hsite : (n, j - t) ∈ sites 2 3 N Set.univ :=
          mem_sites_iff.mpr ⟨hn, hnN, by omega,
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le j t)).trans hpow⟩
        refine Finset.mem_image.mpr ⟨((n, j - t), t), Finset.mem_product.mpr
          ⟨mem_brokenSites.mpr ⟨hsite, hb⟩, Finset.mem_range.mpr ht⟩, ?_⟩
        show (n, j - t + t) = (n, j)
        rw [Nat.sub_add_cancel (by omega)]
  calc (sites 2 3 N Set.univ).card
      ≤ (nearSites c N r ∪
          ((brokenSites c N ×ˢ Finset.range r).image fun z => (z.1.1, z.1.2 + z.2)) ∪
          (Finset.Icc 1 N ×ˢ Finset.range r)).card := Finset.card_le_card hsub
    _ ≤ (nearSites c N r).card +
          ((brokenSites c N ×ˢ Finset.range r).image fun z => (z.1.1, z.1.2 + z.2)).card +
          (Finset.Icc 1 N ×ˢ Finset.range r).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (nearSites c N r).card + (brokenSites c N).card * r + N * r := by
        have h1 := Finset.card_image_le (s := brokenSites c N ×ˢ Finset.range r)
          (f := fun z : (ℕ × ℕ) × ℕ => (z.1.1, z.1.2 + z.2))
        rw [Finset.card_product, Finset.card_range] at h1
        have h2 : (Finset.Icc 1 N ×ˢ Finset.range r).card = N * r := by
          rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
        omega
    _ = (nearSites c N r).card + r * (brokenSites c N).card + r * N := by ring

/-! ### The dictionary -/

/-- The triangle outgrows any multiple of its number of rows. -/
theorem eventually_mul_le_card_sites (M : ℕ) :
    ∀ᶠ N in atTop, M * N ≤ (sites 2 3 N Set.univ).card := by
  filter_upwards [eventually_ge_atTop (4 * M + 8)] with N hN
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h3 : (N + 1) * (N / 2) ≤ (N + 1) * height N := Nat.mul_le_mul_left _ h2
  have h4 : (N + 1) * (2 * M + 3) ≤ (N + 1) * (N / 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : (N + 1) * (2 * M + 3) = 2 * (M * N) + (3 * N + 2 * M + 3) := by ring
  omega

/-- **The dictionary between the near share and the digit boundaries.**  For any choice of
residues `cN N` (a fixed integer, or the truncations of a 3-adic twist), the following are
equivalent: (1) for some `κ > 0` and some scale `r ≥ 1` the near share is eventually at most
`1 - κ`; (2) for some `κ > 0` the broken sites are eventually at least a proportion `κ` of the
triangle. -/
@[blueprint (title := "Near share bounded away from 1 iff the digit boundaries have positive density")]
theorem share_lt_one_iff_boundaryDensity (cN : ℕ → ℕ) :
    (∃ κ : ℝ, 0 < κ ∧ ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
        ((nearSites (cN N) N r).card : ℝ) ≤ (1 - κ) * (sites 2 3 N Set.univ).card) ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop,
        κ * (sites 2 3 N Set.univ).card ≤ ((brokenSites (cN N) N).card : ℝ) := by
  constructor
  · rintro ⟨κ, hκ, r, hr, hev⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * (r : ℝ) / κ)
    refine ⟨κ / (2 * r), by positivity, ?_⟩
    filter_upwards [hev, eventually_mul_le_card_sites M] with N hN hMN
    have h1 : ((sites 2 3 N Set.univ).card : ℝ) ≤
        (nearSites (cN N) N r).card + r * (brokenSites (cN N) N).card + r * N := by
      exact_mod_cast card_sites_le (cN N) N hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hMN' : (M : ℝ) * N ≤ (sites 2 3 N Set.univ).card := by exact_mod_cast hMN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : (r : ℝ) * N ≤ κ / 2 * (sites 2 3 N Set.univ).card := by
      have h3 : 2 * (r : ℝ) / κ * N ≤ (sites 2 3 N Set.univ).card :=
        (mul_le_mul_of_nonneg_right hM hN0).trans hMN'
      have h4 : (r : ℝ) * N = κ / 2 * (2 * (r : ℝ) / κ * N) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : κ / 2 * (sites 2 3 N Set.univ).card ≤ r * (brokenSites (cN N) N).card := by
      linarith
    have h6 : κ / (2 * r) * (sites 2 3 N Set.univ).card =
        (κ / 2 * (sites 2 3 N Set.univ).card) / r := by field_simp
    rw [h6, div_le_iff₀ hrpos]
    linarith
  · rintro ⟨κ, hκ, hev⟩
    refine ⟨κ, hκ, 2, by norm_num, ?_⟩
    filter_upwards [hev] with N hN
    have h1 : ((nearSites (cN N) N 2).card : ℝ) + (brokenSites (cN N) N).card ≤
        (sites 2 3 N Set.univ).card := by
      exact_mod_cast card_nearSites_add_card_brokenSites_le (cN N) N (le_refl 2)
    linarith

/-- **The powers of two.**  The near share of the triangle of `2^n` is eventually at most `1 - κ`
at some scale (no limit of the triangle is the point mass at `0`) if and only if, on average over
the rows `n ≤ N`, a positive proportion of the ternary digits of `2^n` are `1` or start a new
block of equal digits. -/
@[blueprint (title := "Powers of two: the limit is not the point mass at 0 iff 2^n has linearly many ternary digit boundaries on average")]
theorem powTwo_share_lt_one_iff :
    (∃ κ : ℝ, 0 < κ ∧ ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
        ((nearSites 1 N r).card : ℝ) ≤ (1 - κ) * (sites 2 3 N Set.univ).card) ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop,
        κ * (sites 2 3 N Set.univ).card ≤ ((brokenSites 1 N).card : ℝ) :=
  share_lt_one_iff_boundaryDensity fun _ => 1

/-- `ZoneWeight` for a twist gives a positive density of digit boundaries along its rows. -/
theorem boundaryDensity_of_zoneWeight {d : ℕ → Fin 3} (h : ZoneWeight d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop,
      κ * (sites 2 3 N Set.univ).card ≤ ((brokenSites (digitsVal d (height N)) N).card : ℝ) := by
  obtain ⟨r, hr, hev⟩ := h (1 / 2) (by norm_num)
  refine (share_lt_one_iff_boundaryDensity fun N => digitsVal d (height N)).mp
    ⟨1 / 2, by norm_num, r, hr, hev.mono fun N hN => ?_⟩
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e]
  exact hN

/-- **The crux at `c = 1` implies a linear average number of ternary digit boundaries of `2^n`.**
`ZoneWeight (natDigits 1)` gives `κ > 0` such that, for all large `N`, at least `κ · #sites` of the
pairs (`n ≤ N`, position below `height n`) carry a digit `1` of `2^n` or start a new block. -/
@[blueprint (title := "ZoneWeight at c = 1 implies linearly many ternary digit boundaries of 2^n on average")]
theorem boundaryDensity_one_of_zoneWeight (h : ZoneWeight (natDigits 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop,
      κ * (sites 2 3 N Set.univ).card ≤ ((brokenSites 1 N).card : ℝ) := by
  obtain ⟨κ, hκ, hev⟩ := boundaryDensity_of_zoneWeight h
  refine ⟨κ, hκ, hev.mono fun N hN => ?_⟩
  rwa [digitsVal_natDigits, brokenSites_mod] at hN

/-- Half-Atom gives every unit twist a positive density of digit boundaries. -/
theorem boundaryDensity_of_halfAtom (h : HalfAtom) (d : ℕ → Fin 3) (hd : d 0 ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop,
      κ * (sites 2 3 N Set.univ).card ≤ ((brokenSites (digitsVal d (height N)) N).card : ℝ) := by
  obtain ⟨r, hr, hev⟩ := h d hd (1 / 4) (by norm_num)
  refine (share_lt_one_iff_boundaryDensity fun N => digitsVal d (height N)).mp
    ⟨1 / 4, by norm_num, r, hr, hev.mono fun N hN => ?_⟩
  have e : (1 : ℝ) - 1 / 4 = 1 / 2 + 1 / 4 := by norm_num
  rw [e]
  exact hN

/-- A positive density of digit *changes* is sufficient for a near share bounded away from `1`. -/
theorem share_lt_one_of_changeDensity (cN : ℕ → ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hev : ∀ᶠ N in atTop,
      κ * (sites 2 3 N Set.univ).card ≤ ((changeSites (cN N) N).card : ℝ)) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      ((nearSites (cN N) N r).card : ℝ) ≤ (1 - κ') * (sites 2 3 N Set.univ).card := by
  refine (share_lt_one_iff_boundaryDensity cN).mpr ⟨κ, hκ, hev.mono fun N hN => ?_⟩
  have h1 : ((changeSites (cN N) N).card : ℝ) ≤ (brokenSites (cN N) N).card := by
    exact_mod_cast Finset.card_le_card (changeSites_subset_brokenSites (cN N) N)
  linarith

end NormalNumbers.ConjecturePoolDigits.TwistBlocks
