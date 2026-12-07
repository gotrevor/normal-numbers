/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistShift

/-!
# Counting twists by the digits their near sites force

A near site `(n, j)` of a twist `c` at scale `r` says that the ternary digits `j - r, …, j - 1`
of `c 2^n` are all `0` or all `2`.  Given the lower digits of `c`, that fixes the digits
`j - r, …, j - 1` of `c` itself (`TwistZones.card_zone_le`).  So a twist with many near sites in a
few rows is determined by few of its digits, *whatever the lengths of its runs*: the count below
does not separate long, middle and short runs.

The point of the file is the entropy of the configurations.  The near columns of one row inside
a block of `r` consecutive columns all force the same digits as the lowest and the highest of
them, so a row is described by two columns (and two signs) per block of `r` columns: at most
`(2 (r + 1))^(2 (B / r + 1))` descriptions for `B` columns, which is `3^(o(B))` as `r → ∞`.

* `rowNear`, `covered`: the near columns of a row; the digit positions covered by the near
  windows of a set of rows.
* `card_covered_le`: for rows `R` and every `m`, the residues `c` modulo `3^B` with at least `m`
  covered positions number at most `(2 (r + 1))^(2 #R (B / r + 1)) · 3^(B - m)`.
* `card_twists_near_le`: the residues modulo `3^height N` with at least `M` near sites through
  row `N` number at most `N (2 (r + 1))^(2 (height N / r + 1)) 3^(height N - ⌈M / N⌉)`
  (some row holds `M / N` of them).
* `card_twists_share_le`: for `0 < β ≤ 1` and `η > 0`, at every scale `r ≥ r₀(η)` and every large
  `N`, the residues modulo `3^height N` whose near share is at least `β` number at most
  `3^((1 - β/2 + η) height N)`.

What this is and is not.  It bounds the *set* of twists that carry a near share `β`, uniformly in
the run lengths, with no cited theorem.  It says nothing about a single twist: for the powers of
two (`c = 1`) it is empty of content.  The exponent `β / 2` uses one row; several rows and the
capacity of the columns give `1 - √(1 - β)` (`TwistCountSharp.card_twists_share_le_sqrt`).

Every theorem of this file is proved.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistRowCount

open TwistReset TwistZones TwistAmplify TwistShift Filter

/-! ### Rows and covered positions -/

/-- The near columns of row `n` of the twist `c` at scale `r`. -/
def rowNear (c n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (height n)).filter fun j =>
    3^r * ((c*2^n) % 3^j) < 3^j ∨ 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j

theorem mem_rowNear {c n r j : ℕ} : j ∈ rowNear c n r ↔ (1 ≤ j ∧ j ≤ height n) ∧
    (3^r * ((c*2^n) % 3^j) < 3^j ∨ 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j) := by
  simp only [rowNear, Finset.mem_filter, Finset.mem_Icc]

/-- The digit positions covered by the near windows of the rows `R`: the union of the ranges
`[j - r, j)` over the near sites `(n, j)`, `n ∈ R`. -/
def covered (c : ℕ) (R : Finset ℕ) (r : ℕ) : Finset ℕ :=
  R.biUnion fun n => (rowNear c n r).biUnion fun j => Finset.Ico (j - r) j

/-- A site near `0` from above is a zone of zeros: the digits `j - r, …, j - 1` of `c 2^n`
vanish. -/
theorem zone_of_nearZero {c n r j : ℕ} (h : 3^r * ((c*2^n) % 3^j) < 3^j) :
    ZoneConstraint c n (j - r) j true := by
  rw [ZoneConstraint, ite_eq_left rfl]
  generalize (c*2^n) % 3^j = ρ at h ⊢
  rcases le_or_gt r j with hrj | hrj
  · have e : 3^j = 3^r * 3^(j - r) := by rw [← pow_add]; congr 1; omega
    have h' : 3^r * ρ < 3^r * 3^(j - r) := by rw [← e]; exact h
    exact Nat.lt_of_mul_lt_mul_left h'
  · have e : j - r = 0 := by omega
    rw [e, pow_zero]
    by_contra hne
    have h1 : 1 ≤ ρ := by omega
    have h2 : 3^j < 3^r := Nat.pow_lt_pow_right (by norm_num) hrj
    have h3 : 3^r ≤ 3^r * ρ := Nat.le_mul_of_pos_right _ h1
    omega

/-- A site near `0` from below is a zone of twos. -/
theorem zone_of_nearOne {c n r j : ℕ} (h : 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j) :
    ZoneConstraint c n (j - r) j false := by
  have hf : ¬ ((false : Bool) = true) := by decide
  rw [ZoneConstraint, ite_eq_right hf]
  have hlt : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  generalize (c*2^n) % 3^j = ρ at h hlt ⊢
  rcases le_or_gt r j with hrj | hrj
  · have e : 3^j = 3^r * 3^(j - r) := by rw [← pow_add]; congr 1; omega
    have h' : 3^r * (3^j - ρ) ≤ 3^r * 3^(j - r) := by rw [← e]; exact h
    have h2 := Nat.le_of_mul_le_mul_left h' (by positivity)
    omega
  · exfalso
    have h2 : 3^j < 3^r := Nat.pow_lt_pow_right (by norm_num) hrj
    have h3 : 3^r ≤ 3^r * (3^j - ρ) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-! ### Descriptions of a configuration -/

/-- A cell: a row of `R`, a block of `r` consecutive columns, and a side (lowest or highest). -/
private abbrev Cell (R : Finset ℕ) (q : ℕ) : Type := ↥R × Fin q × Bool

/-- The values a description may take on a cell: no column (`0`) or a column of the block, with
a sign. -/
private def target (r : ℕ) {R : Finset ℕ} {q : ℕ} (a : Cell R q) : Finset (ℕ × Bool) :=
  (insert 0 (Finset.Icc (a.2.1.1 * r + 1) (a.2.1.1 * r + r))) ×ˢ (Finset.univ : Finset Bool)

private theorem card_target_le (r : ℕ) {R : Finset ℕ} {q : ℕ} (a : Cell R q) :
    (target r a).card ≤ 2 * (r + 1) := by
  unfold target
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have h1 := Finset.card_insert_le 0 (Finset.Icc (a.2.1.1 * r + 1) (a.2.1.1 * r + r))
  rw [Nat.card_Icc] at h1
  have h2 : (insert 0 (Finset.Icc (a.2.1.1 * r + 1) (a.2.1.1 * r + r))).card ≤ r + 1 := by omega
  calc _ ≤ (r + 1) * 2 := Nat.mul_le_mul_right 2 h2
    _ = 2 * (r + 1) := Nat.mul_comm _ _

/-- The column recorded by a value, or `0` when it is out of range. -/
private def zB (B : ℕ) (v : ℕ × Bool) : ℕ := if v.1 ≤ B then v.1 else 0

/-- The twists that meet a description. -/
private def meets (r B : ℕ) {R : Finset ℕ} {q : ℕ} (σ : Cell R q → ℕ × Bool) : Finset ℕ :=
  (Finset.range (3^B)).filter fun c =>
    ∀ a ∈ (Finset.univ : Finset (Cell R q)),
      ZoneConstraint c a.1.1 (zB B (σ a) - r) (zB B (σ a)) (σ a).2

/-- The digit positions a description forces. -/
private def forced (r B : ℕ) {R : Finset ℕ} {q : ℕ} (σ : Cell R q → ℕ × Bool) : Finset ℕ :=
  (Finset.univ : Finset (Cell R q)).biUnion fun a => Finset.Ico (zB B (σ a) - r) (zB B (σ a))

private theorem card_meets_le (r B : ℕ) {R : Finset ℕ} {q : ℕ} (σ : Cell R q → ℕ × Bool) :
    (meets r B σ).card ≤ 3^(B - (forced r B σ).card) := by
  have hB' : ∀ a ∈ (Finset.univ : Finset (Cell R q)), zB B (σ a) ≤ B := by
    intro a _
    unfold zB
    split_ifs <;> omega
  have h := card_zone_le (Finset.univ : Finset (Cell R q)) (fun a => a.1.1)
    (fun a => zB B (σ a) - r) (fun a => zB B (σ a)) (fun a => (σ a).2) hB'
  unfold meets forced
  convert h

/-- Each cell has a value: the extreme near column of its block with its sign, or `0`. -/
private theorem exists_value (c r B : ℕ) {R : Finset ℕ} {q : ℕ} (hB : ∀ n ∈ R, height n ≤ B)
    (a : Cell R q) :
    ∃ v : ℕ × Bool, v ∈ target r a ∧
      ZoneConstraint c a.1.1 (zB B v - r) (zB B v) v.2 ∧
      ∀ j ∈ rowNear c a.1.1 r, a.2.1.1 * r + 1 ≤ j → j ≤ a.2.1.1 * r + r →
        (v.1 ≤ B ∧ a.2.1.1 * r + 1 ≤ v.1 ∧ v.1 ≤ a.2.1.1 * r + r ∧
          (if a.2.2 = true then v.1 ≤ j else j ≤ v.1)) := by
  obtain ⟨⟨n, hn⟩, k, w⟩ := a
  simp only
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
      A = (rowNear c n r).filter fun j => k.1 * r + 1 ≤ j ∧ j ≤ k.1 * r + r := ⟨_, rfl⟩
  have hmemA : ∀ j, j ∈ A ↔ j ∈ rowNear c n r ∧ k.1 * r + 1 ≤ j ∧ j ≤ k.1 * r + r := by
    intro j
    rw [hA, Finset.mem_filter]
  by_cases hne : A.Nonempty
  · obtain ⟨j₀, hj₀A, hj₀⟩ : ∃ j₀ ∈ A, ∀ j ∈ A, if w = true then j₀ ≤ j else j ≤ j₀ := by
      cases w
      · exact ⟨A.max' hne, Finset.max'_mem A hne, fun j hj => by
          simpa using Finset.le_max' A j hj⟩
      · exact ⟨A.min' hne, Finset.min'_mem A hne, fun j hj => by
          simpa using Finset.min'_le A j hj⟩
    obtain ⟨hj₀R, hj₀lo, hj₀hi⟩ := (hmemA j₀).mp hj₀A
    obtain ⟨⟨hj1, hjh⟩, hnear⟩ := mem_rowNear.mp hj₀R
    have hjB : j₀ ≤ B := hjh.trans (hB n hn)
    refine ⟨(j₀, decide (3^r * ((c*2^n) % 3^j₀) < 3^j₀)), ?_, ?_, ?_⟩
    · simp only [target, Finset.mem_product, Finset.mem_insert, Finset.mem_Icc, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨hj₀lo, hj₀hi⟩
    · have hz : zB B (j₀, decide (3^r * ((c*2^n) % 3^j₀) < 3^j₀)) = j₀ := by
        simp only [zB, ite_eq_left hjB]
      rw [hz]
      by_cases h0 : 3^r * ((c*2^n) % 3^j₀) < 3^j₀
      · simp only [h0, decide_true]
        exact zone_of_nearZero h0
      · simp only [h0, decide_false]
        exact zone_of_nearOne (hnear.resolve_left h0)
    · intro j hj hlo hhi
      exact ⟨hjB, hj₀lo, hj₀hi, hj₀ j ((hmemA j).mpr ⟨hj, hlo, hhi⟩)⟩
  · refine ⟨(0, true), ?_, ?_, ?_⟩
    · simp [target]
    · simp [zB, ZoneConstraint, Nat.mod_one]
    · intro j hj hlo hhi
      exact absurd ⟨j, (hmemA j).mpr ⟨hj, hlo, hhi⟩⟩ hne

/-- **Counting twists by covered digits.**  For rows `R` (of height at most `B`) and every `m`,
the residues `c` modulo `3^B` whose near windows in the rows `R` cover at least `m` digit
positions number at most `(2 (r + 1))^(2 #R (B / r + 1)) · 3^(B - m)`.  The first factor counts
descriptions (two columns and two signs per row and block of `r` columns); the second is
`card_zone_le`.  No condition on the lengths of the runs. -/
@[blueprint (title := "Twists whose near windows cover m digit positions: at most (2(r+1))^(2 #R (B/r+1)) 3^(B-m) residues mod 3^B")]
theorem card_covered_le (R : Finset ℕ) (r B m : ℕ) (hr : 1 ≤ r) (hB : ∀ n ∈ R, height n ≤ B) :
    ((Finset.range (3^B)).filter fun c => m ≤ (covered c R r).card).card ≤
      (2 * (r + 1))^(2 * (R.card * (B / r + 1))) * 3^(B - m) := by
  obtain ⟨q, hq⟩ : ∃ q, q = B / r + 1 := ⟨_, rfl⟩
  rw [← hq]
  -- every twist with `m` covered positions meets a description forcing `m` positions
  have hcover : ((Finset.range (3^B)).filter fun c => m ≤ (covered c R r).card) ⊆
      (Fintype.piFinset (fun a : Cell R q => target r a)).biUnion fun σ =>
        if m ≤ (forced r B σ).card then meets r B σ else ∅ := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcB, hcm⟩ := hc
    choose σ hσT hσZ hσC using fun a : Cell R q => exists_value c r B hB a
    rw [Finset.mem_biUnion]
    refine ⟨σ, Fintype.mem_piFinset.mpr hσT, ?_⟩
    have hsub : covered c R r ⊆ forced r B σ := by
      intro p hp
      simp only [covered, Finset.mem_biUnion] at hp
      obtain ⟨n, hn, j, hj, hpj⟩ := hp
      obtain ⟨hpl, hpu⟩ := Finset.mem_Ico.mp hpj
      obtain ⟨⟨hj1, hjh⟩, -⟩ := mem_rowNear.mp hj
      have hjB : j ≤ B := hjh.trans (hB n hn)
      have hk : (j - 1) / r < q := by
        rw [hq]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hdm := Nat.div_add_mod (j - 1) r
      have hmod := Nat.mod_lt (j - 1) hr
      have hcomm : (j - 1) / r * r = r * ((j - 1) / r) := Nat.mul_comm _ _
      have hlo : (j - 1) / r * r + 1 ≤ j := by omega
      have hhi : j ≤ (j - 1) / r * r + r := by omega
      have h1 := hσC (⟨n, hn⟩, ⟨(j - 1) / r, hk⟩, true) j hj hlo hhi
      have h2 := hσC (⟨n, hn⟩, ⟨(j - 1) / r, hk⟩, false) j hj hlo hhi
      simp only [ite_true] at h1
      simp only [Bool.false_eq_true, ite_false] at h2
      obtain ⟨hloB, hlo1, hlo2, hlo3⟩ := h1
      obtain ⟨hhiB, hhi1, hhi2, hhi3⟩ := h2
      simp only [forced, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico]
      by_cases hplo : p < (σ (⟨n, hn⟩, ⟨(j - 1) / r, hk⟩, true)).1
      · refine ⟨(⟨n, hn⟩, ⟨(j - 1) / r, hk⟩, true), ?_⟩
        rw [zB, ite_eq_left hloB]
        omega
      · refine ⟨(⟨n, hn⟩, ⟨(j - 1) / r, hk⟩, false), ?_⟩
        rw [zB, ite_eq_left hhiB]
        omega
    have hmU : m ≤ (forced r B σ).card := hcm.trans (Finset.card_le_card hsub)
    rw [ite_eq_left hmU]
    exact Finset.mem_filter.mpr ⟨hcB, fun a _ => hσZ a⟩
  have hcount : (Fintype.piFinset (fun a : Cell R q => target r a)).card ≤
      (2 * (r + 1))^(2 * (R.card * q)) := by
    rw [Fintype.card_piFinset]
    calc ∏ a : Cell R q, (target r a).card
        ≤ (2 * (r + 1))^(Finset.univ : Finset (Cell R q)).card :=
          Finset.prod_le_pow_card _ _ _ (fun a _ => card_target_le r a)
      _ = (2 * (r + 1))^(Fintype.card (Cell R q)) := by rw [Finset.card_univ]
      _ = (2 * (r + 1))^(2 * (R.card * q)) := by
          congr 1
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
            Fintype.card_bool]
          ring
  calc ((Finset.range (3^B)).filter fun c => m ≤ (covered c R r).card).card
      ≤ ((Fintype.piFinset (fun a : Cell R q => target r a)).biUnion fun σ =>
          if m ≤ (forced r B σ).card then meets r B σ else ∅).card := Finset.card_le_card hcover
    _ ≤ ∑ σ ∈ Fintype.piFinset (fun a : Cell R q => target r a),
          (if m ≤ (forced r B σ).card then meets r B σ else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ Fintype.piFinset (fun a : Cell R q => target r a), 3^(B - m) := by
        apply Finset.sum_le_sum
        intro σ _
        split_ifs with h
        · exact (card_meets_le r B σ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        · simp
    _ = (Fintype.piFinset (fun a : Cell R q => target r a)).card * 3^(B - m) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * (r + 1))^(2 * (R.card * q)) * 3^(B - m) := Nat.mul_le_mul_right _ hcount

/-! ### The triangle -/

/-- The near sites through row `N` are the near columns of the rows `1, …, N`. -/
theorem nearSites_card_le_sum (c N r : ℕ) :
    (nearSites c N r).card ≤ ∑ n ∈ Finset.Icc 1 N, (rowNear c n r).card := by
  have hsub : nearSites c N r ⊆
      (Finset.Icc 1 N).biUnion fun n => (rowNear c n r).image fun j => (n, j) := by
    rintro ⟨n, j⟩ hp
    rw [mem_nearSites_iff] at hp
    obtain ⟨⟨hn1, hnN, hj1, hpow⟩, hnear⟩ := hp
    rw [Finset.mem_biUnion]
    exact ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnN⟩, Finset.mem_image.mpr
      ⟨j, mem_rowNear.mpr ⟨⟨hj1, Nat.le_log_of_pow_le (by decide) hpow⟩, hnear⟩, rfl⟩⟩
  calc (nearSites c N r).card
      ≤ ((Finset.Icc 1 N).biUnion fun n => (rowNear c n r).image fun j => (n, j)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((rowNear c n r).image fun j => (n, j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (rowNear c n r).card :=
        Finset.sum_le_sum fun n _ => Finset.card_image_le

/-- Each near column of a row covers its own top position. -/
theorem rowNear_card_le_covered (c n r : ℕ) (hr : 1 ≤ r) :
    (rowNear c n r).card ≤ (covered c {n} r).card := by
  apply Finset.card_le_card_of_injOn (fun j => j - 1)
  · intro j hj
    have hj' := (mem_rowNear.mp (Finset.mem_coe.mp hj)).1
    rw [Finset.mem_coe]
    simp only [covered, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨n, rfl, j, Finset.mem_coe.mp hj, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  · intro j hj j' hj' he
    have h1 := (mem_rowNear.mp (Finset.mem_coe.mp hj)).1
    have h2 := (mem_rowNear.mp (Finset.mem_coe.mp hj')).1
    simp only at he
    omega

/-- **Twists with many near sites are few.**  The residues `c` modulo `3^height N` with at least
`M` near sites through row `N` at scale `r` number at most
`N (2 (r + 1))^(2 (height N / r + 1)) 3^(height N - ⌈M / N⌉)`: one of the `N` rows holds at least
`M / N` near columns, and `card_covered_le` counts the twists for that row. -/
@[blueprint (title := "Twists with M near sites through row N: at most N (2(r+1))^(2(h/r+1)) 3^(h - ceil(M/N)) residues mod 3^h, h = height N")]
theorem card_twists_near_le (N r M : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ((Finset.range (3^height N)).filter fun c => M ≤ (nearSites c N r).card).card ≤
      N * ((2 * (r + 1))^(2 * (height N / r + 1)) * 3^(height N - (M + N - 1) / N)) := by
  have hsub : ((Finset.range (3^height N)).filter fun c => M ≤ (nearSites c N r).card) ⊆
      (Finset.Icc 1 N).biUnion fun n => (Finset.range (3^height N)).filter fun c =>
        (M + N - 1) / N ≤ (covered c {n} r).card := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcB, hcM⟩ := hc
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hlt : ∀ n ∈ Finset.Icc 1 N, (covered c {n} r).card < (M + N - 1) / N := by
      intro n hn
      by_contra h
      exact hcon n hn (Finset.mem_filter.mpr ⟨hcB, not_lt.mp h⟩)
    have h1N : (1:ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl _, hN⟩
    obtain ⟨m', hm'⟩ : ∃ m', (M + N - 1) / N = m' + 1 :=
      ⟨(M + N - 1) / N - 1, by have := hlt 1 h1N; omega⟩
    have hdiv := Nat.div_mul_le_self (M + N - 1) N
    rw [hm'] at hdiv
    have hsum : ∑ n ∈ Finset.Icc 1 N, (rowNear c n r).card ≤ (Finset.Icc 1 N).card • m' := by
      apply Finset.sum_le_card_nsmul
      intro n hn
      have h1 := hlt n hn
      have h2 := rowNear_card_le_covered c n r hr
      omega
    rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at hsum
    have h3 := nearSites_card_le_sum c N r
    have h4 : (m' + 1) * N = N * m' + N := by ring
    omega
  calc ((Finset.range (3^height N)).filter fun c => M ≤ (nearSites c N r).card).card
      ≤ ((Finset.Icc 1 N).biUnion fun n => (Finset.range (3^height N)).filter fun c =>
          (M + N - 1) / N ≤ (covered c {n} r).card).card := Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((Finset.range (3^height N)).filter fun c =>
          (M + N - 1) / N ≤ (covered c {n} r).card).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ Finset.Icc 1 N,
          (2 * (r + 1))^(2 * (height N / r + 1)) * 3^(height N - (M + N - 1) / N) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN := (Finset.mem_Icc.mp hn).2
        have h := card_covered_le {n} r (height N) ((M + N - 1) / N) hr (by
          intro n' hn'
          rw [Finset.mem_singleton] at hn'
          rw [hn']
          exact Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hnN))
        rw [Finset.card_singleton, one_mul] at h
        exact h
    _ = N * ((2 * (r + 1))^(2 * (height N / r + 1)) * 3^(height N - (M + N - 1) / N)) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]

/-! ### The share form -/

/-- A square of a linear function is below an exponential from some point on. -/
private theorem exists_scale {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      (2 * ((r:ℝ) + 1))^2 ≤ (3:ℝ)^(η/4 * (r:ℝ)) := by
  have ha : (1:ℝ) < (3:ℝ)^(η/4) := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 ha
  have hev : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 / ((3:ℝ)^(η/4))^n < 1/16 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp hev
  refine ⟨max r₁ 1, le_max_right _ _, fun r hr => ?_⟩
  have h1 := hr₁ r ((le_max_left _ _).trans hr)
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_max_right r₁ 1).trans hr
  have hpos : (0:ℝ) < ((3:ℝ)^(η/4))^r := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have h2 : ((3:ℝ)^(η/4))^r = (3:ℝ)^(η/4 * (r:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h2] at h1
  have h3 : ((r:ℝ) + 1)^2 ≤ (2 * (r:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

/-- **Twists with near share `β` are exponentially few**, at every large scale and for every run
length.  For `0 < β ≤ 1` and `η > 0` there is `r₀` such that for every scale `r ≥ r₀` and every
large `N`, the residues `c` modulo `3^height N` with `#near ≥ β #sites` number at most
`3^((1 - β/2 + η) height N)`.  (The condition is written with a ceiling:
`⌈β #sites⌉ ≤ #near` is `β #sites ≤ #near`.)  No cited theorem. -/
@[blueprint (title := "Twists with near share beta are at most 3^((1 - beta/2 + eta) height N) residues mod 3^height N, at every large scale")]
theorem card_twists_share_le {β η : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ᶠ N in atTop,
      (((Finset.range (3^height N)).filter fun c =>
          ⌈β * ((sites 2 3 N Set.univ).card : ℝ)⌉₊ ≤ (nearSites c N r).card).card : ℝ) ≤
        (3:ℝ)^((1 - β/2 + η) * (height N : ℝ)) := by
  obtain ⟨r₀, hr₀1, hr₀⟩ := exists_scale hη
  refine ⟨r₀, hr₀1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀1.trans hr
  have hscale := hr₀ r hr
  have hpos3 : (0:ℝ) < 3 := by norm_num
  have h1le3 : (1:ℝ) ≤ 3 := by norm_num
  have ha : (1:ℝ) < (3:ℝ)^(η/4) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (3:ℝ)^(β/2 + η/4 * (r:ℝ) + η/4) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 ha
  have hev : ∀ᶠ N : ℕ in atTop, (N:ℝ)^1 / ((3:ℝ)^(η/4))^N < 1 / C :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  have hN1 : 1 ≤ N := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = height N := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (sites 2 3 N Set.univ).card := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈β * (S:ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = (M + N - 1) / N := ⟨_, rfl⟩
  rw [← hh, ← hS, ← hM]
  have hcount := card_twists_near_le N r M hN1 hr1
  rw [← hh, ← hmdef] at hcount
  have hcountR : (((Finset.range (3^h)).filter fun c => M ≤ (nearSites c N r).card).card : ℝ) ≤
      (N:ℝ) * (((2 * ((r:ℝ) + 1))^2)^(h / r + 1) * (3:ℝ)^(h - m)) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast at h1
    rw [pow_mul] at h1
    exact h1
  -- the row holding `M / N` near columns
  have hNm : M ≤ N * m := by
    have h1 := Nat.div_add_mod (M + N - 1) N
    have h2 := Nat.mod_lt (M + N - 1) (by omega : 0 < N)
    rw [← hmdef] at h1
    omega
  have hNmR : (M:ℝ) ≤ (N:ℝ) * (m:ℝ) := by exact_mod_cast hNm
  have hMβ : β * (S:ℝ) ≤ (M:ℝ) := by rw [hM]; exact Nat.le_ceil _
  have hSl : ((N:ℝ) + 1) * (h:ℝ) ≤ 2 * (S:ℝ) + ((N:ℝ) + 1) := by
    rw [hh, hS]
    exact_mod_cast le_two_mul_card_sites N
  have hh1 : (1:ℝ) ≤ (h:ℝ) := by
    have h1 := half_le_height N
    have h2 : 1 ≤ h := by rw [hh]; omega
    exact_mod_cast h2
  have hhN : (N:ℝ) ≤ 2 * (h:ℝ) + 1 := by
    have h1 := half_le_height N
    have h2 : N ≤ 2 * h + 1 := by rw [hh]; omega
    exact_mod_cast h2
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have hm_ge : β * ((h:ℝ) - 1) / 2 ≤ (m:ℝ) := by
    have h1 : (N:ℝ) * (β * ((h:ℝ) - 1) / 2) ≤ (N:ℝ) * (m:ℝ) := by
      have h2 : ((N:ℝ) + 1) * ((h:ℝ) - 1) ≤ 2 * (S:ℝ) := by linarith
      have h3 : (N:ℝ) * ((h:ℝ) - 1) ≤ ((N:ℝ) + 1) * ((h:ℝ) - 1) := by nlinarith
      have h4 : β * ((N:ℝ) * ((h:ℝ) - 1)) ≤ β * (2 * (S:ℝ)) :=
        mul_le_mul_of_nonneg_left (h3.trans h2) hβ.le
      linarith
    exact le_of_mul_le_mul_left h1 hNpos
  -- the three factors as powers of 3
  have hNle : (N:ℝ) ≤ (3:ℝ)^(η/4 * (2 * (h:ℝ) + 1) - (β/2 + η/4 * (r:ℝ) + η/4)) := by
    have hpowpos : (0:ℝ) < ((3:ℝ)^(η/4))^N := by positivity
    rw [pow_one, div_lt_iff₀ hpowpos] at hN
    have h2 : ((3:ℝ)^(η/4))^N = (3:ℝ)^(η/4 * (N:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos3.le]
    rw [h2] at hN
    have h3 : (3:ℝ)^(η/4 * (N:ℝ)) ≤ (3:ℝ)^(η/4 * (2 * (h:ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le h1le3 (by nlinarith)
    rw [Real.rpow_sub hpos3, ← hC, le_div_iff₀ hCpos]
    have h4 : (N:ℝ) * C ≤ (3:ℝ)^(η/4 * (N:ℝ)) := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hCpos] at hN
      exact hN.le
    exact h4.trans h3
  have hFle : ((2 * ((r:ℝ) + 1))^2)^(h / r + 1) ≤ (3:ℝ)^(η/4 * ((h:ℝ) + (r:ℝ))) := by
    have h1 : ((2 * ((r:ℝ) + 1))^2)^(h / r + 1) ≤ ((3:ℝ)^(η/4 * (r:ℝ)))^(h / r + 1) :=
      pow_le_pow_left₀ (by positivity) hscale _
    have h2 : ((3:ℝ)^(η/4 * (r:ℝ)))^(h / r + 1) =
        (3:ℝ)^(η/4 * (r:ℝ) * ((h / r + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos3.le]
    have h3 : (r:ℝ) * ((h / r + 1 : ℕ) : ℝ) ≤ (h:ℝ) + (r:ℝ) := by
      have h4 : r * (h / r + 1) ≤ h + r := by
        have h5 := Nat.mul_div_le h r
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact_mod_cast h4
    rw [h2] at h1
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ η/4)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le h1le3 (by linarith))
  have hPle : (3:ℝ)^(h - m) ≤ (3:ℝ)^((h:ℝ) - β * ((h:ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h1le3
    rcases le_total m h with hmh | hmh
    · rw [Nat.cast_sub hmh]
      linarith
    · rw [Nat.sub_eq_zero_of_le hmh, Nat.cast_zero]
      have h1 : β * ((h:ℝ) - 1) ≤ 1 * ((h:ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hβ1 (by linarith)
      linarith
  calc (((Finset.range (3^h)).filter fun c => M ≤ (nearSites c N r).card).card : ℝ)
      ≤ (N:ℝ) * (((2 * ((r:ℝ) + 1))^2)^(h / r + 1) * (3:ℝ)^(h - m)) := hcountR
    _ ≤ (3:ℝ)^(η/4 * (2 * (h:ℝ) + 1) - (β/2 + η/4 * (r:ℝ) + η/4)) *
          ((3:ℝ)^(η/4 * ((h:ℝ) + (r:ℝ))) * (3:ℝ)^((h:ℝ) - β * ((h:ℝ) - 1) / 2)) :=
        mul_le_mul hNle (mul_le_mul hFle hPle (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = (3:ℝ)^(η/4 * (2 * (h:ℝ) + 1) - (β/2 + η/4 * (r:ℝ) + η/4) +
          (η/4 * ((h:ℝ) + (r:ℝ)) + ((h:ℝ) - β * ((h:ℝ) - 1) / 2))) := by
        rw [← Real.rpow_add hpos3, ← Real.rpow_add hpos3]
    _ ≤ (3:ℝ)^((1 - β/2 + η) * (h:ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le h1le3
        nlinarith [mul_nonneg hη.le (by linarith : (0:ℝ) ≤ (h:ℝ))]

end NormalNumbers.ConjecturePoolDigits.TwistRowCount
