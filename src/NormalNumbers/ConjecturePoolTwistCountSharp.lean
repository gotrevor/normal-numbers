/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistCountLower

/-!
# The sharp count over all residues: several rows and the capacity of the columns

`TwistCountLower.card_twists_share_ge_all` shows that at least `3^((1 - v) height N)` residues
modulo `3^height N` have near share `2v - v² - η` (the multiples of `3^(v height N)`).  This file
proves the matching upper bound: at every large scale, at most `3^((1 - v + η) height N)` residues
have near share `2v - v² + η`.  So the exponential rate of the count over all residues is `1 - v` at
share `2v - v²`, i.e. `√(1 - β)` at share `β`.  It replaces the one-row exponent `1 - β/2` of
`TwistRowCount.card_twists_share_le`.

The argument, for one residue `c` with many near sites:

* `cov c N r p`: the number of rows `n ≤ N` whose near windows cover the digit position `p`.  A
  double count gives `#near ≤ Σ_p cov p` (`nearSites_card_le_sum_cov`).
* `cap N p`: the number of rows that reach beyond position `p`.  It bounds `cov`, it is antitone,
  and `Σ_{p < m} cap p ≤ #lowRegion N m` (`sum_cap_le_lowRegion`).  By rearrangement
  (`sum_le_sum_range_of_antitone`) the positions covered in at least `w` rows, `H`, satisfy
  `#near ≤ #lowRegion N #H + w height N`.
* `lowRegion_card_le`: the low region below column `v height N` holds a share `2v - v²` of the
  triangle, up to `3N + 2` sites.  Hence `#H > v height N`.
* `exists_rows`: greedily, `ρ` rows cover all of `H` but a `(1 - w/N)^ρ` part.
* `card_near_gt_le`: the union over the `≤ N^ρ` choices of rows of
  `TwistRowCount.card_covered_le`.

Results:

* `card_twists_share_le_sharp`: the upper count in the `v`-form.
* `card_twists_share_rate`: both sides together.
* `card_twists_share_le_sqrt`: the `β`-form, exponent `√(1 - β) + η`.

These are counts of residues, unit or not.  They say nothing about one twist, and nothing about
the unit residues beyond what holds for all residues.

Every theorem of this file is proved.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistCountSharp

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistStripRigidity
  TwistRowCount TwistSpectrum TwistResetShare TwistCountLower Filter

/-! ### Rows covering a position -/

/-- The number of rows `n ≤ N` whose near windows cover the digit position `p`. -/
def cov (c N r p : ℕ) : ℕ := ((Finset.Icc 1 N).filter fun n => p ∈ covered c {n} r).card

/-- The number of rows `n ≤ N` that reach beyond the digit position `p`. -/
def cap (N p : ℕ) : ℕ := ((Finset.Icc 1 N).filter fun n => p < height n).card

theorem covered_singleton (c n r : ℕ) :
    covered c {n} r = (rowNear c n r).biUnion fun j => Finset.Ico (j - r) j := by
  unfold covered
  exact Finset.singleton_biUnion

/-- A position covered by a near window of row `n` lies below the height of the row. -/
theorem lt_height_of_mem_covered {c n r p : ℕ} (h : p ∈ covered c {n} r) : p < height n := by
  rw [covered_singleton, Finset.mem_biUnion] at h
  obtain ⟨j, hj, hp⟩ := h
  have h1 := (mem_rowNear.mp hj).1
  have h2 := (Finset.mem_Ico.mp hp).2
  omega

theorem covered_insert (c n : ℕ) (R : Finset ℕ) (r : ℕ) :
    covered c (insert n R) r = covered c {n} r ∪ covered c R r := by
  unfold covered
  rw [Finset.biUnion_insert, Finset.singleton_biUnion]

theorem cov_le_cap (c N r p : ℕ) : cov c N r p ≤ cap N p := by
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, lt_height_of_mem_covered hn.2⟩

theorem cap_antitone (N : ℕ) : Antitone (cap N) := by
  intro p q hpq
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, lt_of_le_of_lt hpq hn.2⟩

/-- Double count: the covered positions of the rows `1, …, N`, summed by row or by position. -/
theorem sum_card_covered_eq (c N r : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (covered c {n} r).card =
      ∑ p ∈ Finset.range (height N), cov c N r p := by
  have h1 : ∀ n ∈ Finset.Icc 1 N, (covered c {n} r).card =
      ∑ p ∈ Finset.range (height N), if p ∈ covered c {n} r then 1 else 0 := by
    intro n hn
    have hsub : covered c {n} r ⊆ Finset.range (height N) := by
      intro p hp
      rw [Finset.mem_range]
      exact (lt_height_of_mem_covered hp).trans_le (hmono' (Finset.mem_Icc.mp hn).2)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have h2 : ∀ p, cov c N r p = ∑ n ∈ Finset.Icc 1 N, if p ∈ covered c {n} r then 1 else 0 := by
    intro p
    rw [cov, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => (h2 p).symm

/-- The near sites are at most the covered positions counted with their rows. -/
theorem nearSites_card_le_sum_cov (c N r : ℕ) (hr : 1 ≤ r) :
    (nearSites c N r).card ≤ ∑ p ∈ Finset.range (height N), cov c N r p := by
  rw [← sum_card_covered_eq]
  exact (nearSites_card_le_sum c N r).trans
    (Finset.sum_le_sum fun n _ => rowNear_card_le_covered c n r hr)

/-- Double count over a set of positions. -/
theorem sum_card_filter_covered (c N r : ℕ) (U : Finset ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (U.filter fun p => p ∈ covered c {n} r).card =
      ∑ p ∈ U, cov c N r p := by
  simp only [Finset.card_filter, cov]
  exact Finset.sum_comm

/-! ### Rearrangement and the low region -/

/-- **Rearrangement.**  An antitone function summed over any `k` positions is at most its sum
over the first `k`. -/
theorem sum_le_sum_range_of_antitone {f : ℕ → ℕ} (hf : Antitone f) (H : Finset ℕ) :
    ∑ p ∈ H, f p ≤ ∑ p ∈ Finset.range H.card, f p := by
  induction H using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (hs a h)
    have hcard : s.card ≤ a := by
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hs x hx)
      simpa using Finset.card_le_card hsub
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Finset.sum_range_succ]
    have := hf hcard
    omega

/-- The capacities of the first `m` positions add up to at most the low region. -/
theorem sum_cap_le_lowRegion (N m : ℕ) :
    ∑ p ∈ Finset.range m, cap N p ≤ (lowRegion N m).card := by
  have h1 : ∑ p ∈ Finset.range m, cap N p =
      ((Finset.range m ×ˢ Finset.Icc 1 N).filter fun x => x.1 < height x.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => by rw [cap, Finset.card_filter]
  rw [h1]
  apply Finset.card_le_card_of_injOn (fun x => (x.2, x.1 + 1))
  · rintro ⟨p, n⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hx
    obtain ⟨⟨hp, hn1, hnN⟩, hlt⟩ := hx
    have hlt' : p + 1 ≤ height n := hlt
    rw [Finset.mem_coe, lowRegion, Finset.mem_filter, mem_sites (by decide : 2 ≤ 3)]
    exact ⟨⟨hn1, hnN, by omega, Nat.pow_le_of_le_log (by positivity) hlt', Set.mem_univ _⟩, hp⟩
  · rintro ⟨p, n⟩ _ ⟨p', n'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

/-- The triangle through row `N - m` embeds above column `b` when `3^b ≤ 2^m`:
`(n, j) ↦ (n + m, j + b)`. -/
theorem card_sites_add_lowRegion_le {N b m : ℕ} (hm : 3^b ≤ 2^m) :
    (sites 2 3 (N - m) Set.univ).card + (lowRegion N b).card ≤ (sites 2 3 N Set.univ).card := by
  rw [← card_lowRegion_add N b, add_comm]
  apply Nat.add_le_add_left
  apply Finset.card_le_card_of_injOn (fun p => (p.1 + m, p.2 + b))
  · rintro ⟨n, j⟩ hp
    rw [Finset.mem_coe, mem_sites (by decide : 2 ≤ 3)] at hp
    obtain ⟨h1, h2, h3, h4, -⟩ := hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_sites (by decide : 2 ≤ 3)]
    refine ⟨⟨by omega, by omega, by omega, ?_, Set.mem_univ _⟩, ?_⟩
    · rw [pow_add, pow_add]
      exact Nat.mul_le_mul h4 hm
    · show b < j + b
      omega
  · rintro ⟨n, j⟩ _ ⟨n', j'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

theorem theta_log_le (b : ℕ) : theta * ((Nat.log 2 (3^b) : ℕ) : ℝ) ≤ (b:ℝ) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 2^(Nat.log 2 (3^b)) ≤ 3^b := Nat.pow_log_le_self 2 (by positivity)
  have h2 : (2:ℝ)^(Nat.log 2 (3^b)) ≤ (3:ℝ)^b := by exact_mod_cast h1
  have h4 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h4
  unfold theta
  rw [div_mul_eq_mul_div, div_le_iff₀ h3]
  linarith

/-- The real arithmetic of `lowRegion_card_le`: `M` the last row of the embedded triangle, `SM` its
size, `L` the low region. -/
private theorem low_arith {θ v n M S SM L : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hn : 0 ≤ n) (hM0 : 0 ≤ M) (hMn : M ≤ n) (hM : (1 - v) * n - 1 ≤ M)
    (hS : 2 * S ≤ θ * n * (n + 1)) (hSM : (M + 1) * (θ * M - 2) ≤ 2 * SM) (hL : SM + L ≤ S) :
    L ≤ (2*v - v^2) * S + 3 * n + 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - v := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have han0 : 0 ≤ a * n := mul_nonneg ha0 hn
  have han : a * n ≤ n := by
    have := mul_le_mul_of_nonneg_right ha1 hn
    linarith
  have hM' : a * n - 1 ≤ M := by rw [ha]; exact hM
  have hM2 : (a * n)^2 - 2 * (a * n) ≤ M^2 := by
    rcases le_or_gt 1 (a * n) with h1 | h1
    · have h2 : (a * n - 1)^2 ≤ M^2 := pow_le_pow_left₀ (by linarith) hM' 2
      nlinarith
    · nlinarith [sq_nonneg M]
  have h3 : θ * ((a * n)^2 - 2 * (a * n)) ≤ θ * M^2 := mul_le_mul_of_nonneg_left hM2 hθ0.le
  have h4 : θ * (a * n) ≤ a * n := by
    have := mul_le_mul_of_nonneg_right hθ1.le han0
    linarith
  have h5 : 0 ≤ θ * M := mul_nonneg hθ0.le hM0
  have h6 : θ * (a * n)^2 - 4 * n - 2 ≤ 2 * SM := by nlinarith
  have ha2 : a^2 ≤ 1 := by nlinarith
  have ha2' : 0 ≤ a^2 := sq_nonneg a
  have h7 : a^2 * (2 * S) ≤ a^2 * (θ * n * (n + 1)) := mul_le_mul_of_nonneg_left hS ha2'
  have h8 : a^2 * (θ * n) ≤ n := by
    have hθn : θ * n ≤ 1 * n := mul_le_mul_of_nonneg_right hθ1.le hn
    have : a^2 * (θ * n) ≤ 1 * (1 * n) :=
      mul_le_mul ha2 hθn (mul_nonneg hθ0.le hn) (by norm_num)
    linarith
  have e : 2*v - v^2 = 1 - a^2 := by rw [ha]; ring
  rw [e]
  nlinarith

/-- **The low region holds a share `2v - v²`.**  For `0 ≤ v ≤ 1` and `b ≤ v height N` the sites in
the columns `j ≤ b` number at most `(2v - v²) #sites + 3N + 2`. -/
theorem lowRegion_card_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N b : ℕ}
    (hb : (b:ℝ) ≤ v * (height N : ℝ)) :
    ((lowRegion N b).card : ℝ) ≤
      (2*v - v^2) * ((sites 2 3 N Set.univ).card : ℝ) + 3 * (N:ℝ) + 2 := by
  have hθ := theta_pos
  have hθ1 := theta_lt_one
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 2 (3^b) + 1 := ⟨_, rfl⟩
  have hm3 : 3^b ≤ 2^m := by
    rw [hm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^b)).le
  have hcard := card_sites_add_lowRegion_le (N := N) hm3
  obtain ⟨M, hM⟩ : ∃ M, M = N - m := ⟨_, rfl⟩
  rw [← hM] at hcard
  have hcardR : ((sites 2 3 M Set.univ).card : ℝ) + ((lowRegion N b).card : ℝ) ≤
      ((sites 2 3 N Set.univ).card : ℝ) := by exact_mod_cast hcard
  have hmR : (m:ℝ) = ((Nat.log 2 (3^b) : ℕ) : ℝ) + 1 := by exact_mod_cast hm
  have hmθ : theta * ((m:ℝ) - 1) ≤ (b:ℝ) := by
    have := theta_log_le b
    rw [hmR]
    linarith
  have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hmN : (m:ℝ) - 1 ≤ v * N := by
    have h1 : v * (height N : ℝ) ≤ v * (theta * N) :=
      mul_le_mul_of_nonneg_left (height_le_theta N) hv0
    have h2 : theta * ((m:ℝ) - 1) ≤ theta * (v * N) := by linarith
    exact le_of_mul_le_mul_left h2 hθ
  have hMN : M ≤ N := by omega
  have hMNR : (M:ℝ) ≤ N := by exact_mod_cast hMN
  have hMge : (1 - v) * (N:ℝ) - 1 ≤ (M:ℝ) := by
    have h1 : N ≤ M + m := by omega
    have h2 : (N:ℝ) ≤ (M:ℝ) + (m:ℝ) := by exact_mod_cast h1
    linarith
  exact low_arith hθ hθ1 hv0 hv1 hNr (Nat.cast_nonneg M) hMNR hMge
    (two_mul_card_sites_le_theta N) (theta_le_two_mul_card_sites M) hcardR

/-! ### The greedy choice of rows -/

/-- The sets of rows built by adding one row of `1, …, N` at a time, `ρ` times. -/
def rowSets (N : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | ρ + 1 => (rowSets N ρ).biUnion fun R => (Finset.Icc 1 N).image fun n => insert n R

theorem card_rowSets_le (N ρ : ℕ) : (rowSets N ρ).card ≤ N^ρ := by
  induction ρ with
  | zero => simp [rowSets]
  | succ ρ ih =>
    calc (rowSets N (ρ + 1)).card
        ≤ ∑ R ∈ rowSets N ρ, ((Finset.Icc 1 N).image fun n => insert n R).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _R ∈ rowSets N ρ, N := Finset.sum_le_sum fun R _ =>
          Finset.card_image_le.trans (by simp)
      _ = (rowSets N ρ).card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N^ρ * N := Nat.mul_le_mul_right _ ih
      _ = N^(ρ + 1) := (pow_succ _ _).symm

theorem mem_rowSets {N ρ : ℕ} {R : Finset ℕ} (h : R ∈ rowSets N ρ) :
    R ⊆ Finset.Icc 1 N ∧ R.card ≤ ρ := by
  induction ρ generalizing R with
  | zero =>
    simp only [rowSets, Finset.mem_singleton] at h
    subst h
    simp
  | succ ρ ih =>
    simp only [rowSets, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨R', hR', n, hn, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hR'
    exact ⟨Finset.insert_subset hn h1, (Finset.card_insert_le n R').trans (by omega)⟩

/-- **Greedy cover.**  If every position of `H` is covered in at least `w` of the rows `1, …, N`,
then some `ρ` rows leave at most a `((N - w)/N)^ρ` part of `H` uncovered. -/
theorem exists_rows {c N r w : ℕ} (hN : 1 ≤ N) (hw : w ≤ N) {H : Finset ℕ}
    (hH : ∀ p ∈ H, w ≤ cov c N r p) (ρ : ℕ) :
    ∃ R ∈ rowSets N ρ, N^ρ * (H \ covered c R r).card ≤ (N - w)^ρ * H.card := by
  induction ρ with
  | zero =>
    refine ⟨∅, by simp [rowSets], ?_⟩
    simp [covered]
  | succ ρ ih =>
    obtain ⟨R, hR, hle⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U, U = H \ covered c R r := ⟨_, rfl⟩
    rw [← hU] at hle
    have hUH : U ⊆ H := by rw [hU]; exact Finset.sdiff_subset
    have hsum : w * U.card ≤
        ∑ n ∈ Finset.Icc 1 N, (U.filter fun p => p ∈ covered c {n} r).card := by
      rw [sum_card_filter_covered]
      calc w * U.card = ∑ _p ∈ U, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ U, cov c N r p := Finset.sum_le_sum fun p hp => hH p (hUH hp)
    obtain ⟨n, hn, hnle⟩ : ∃ n ∈ Finset.Icc 1 N,
        w * U.card ≤ N * (U.filter fun p => p ∈ covered c {n} r).card := by
      by_contra hcon
      push Not at hcon
      have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hN⟩⟩
      have hlt : ∑ n ∈ Finset.Icc 1 N, N * (U.filter fun p => p ∈ covered c {n} r).card <
          ∑ _n ∈ Finset.Icc 1 N, w * U.card := Finset.sum_lt_sum_of_nonempty hne hcon
      rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
        at hlt
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    refine ⟨insert n R, ?_, ?_⟩
    · simp only [rowSets, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨R, hR, n, hn, rfl⟩
    · have hsplit : H \ covered c (insert n R) r =
          U.filter fun p => ¬ p ∈ covered c {n} r := by
        rw [covered_insert, hU]
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [hsplit]
      have hadd := Finset.card_filter_add_card_filter_not (s := U)
        (p := fun p => p ∈ covered c {n} r)
      obtain ⟨x, hx⟩ : ∃ x, x = (U.filter fun p => ¬ p ∈ covered c {n} r).card := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = (U.filter fun p => p ∈ covered c {n} r).card := ⟨_, rfl⟩
      rw [← hx, ← ha] at hadd
      rw [← ha] at hnle
      rw [← hx]
      have h1 : N * x + N * a = N * U.card := by rw [← Nat.mul_add, add_comm, hadd]
      have h2 : (N - w) * U.card + w * U.card = N * U.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hw]
      have h3 : N * x ≤ (N - w) * U.card := by omega
      calc N^(ρ + 1) * x = N^ρ * (N * x) := by ring
        _ ≤ N^ρ * ((N - w) * U.card) := Nat.mul_le_mul_left _ h3
        _ = (N - w) * (N^ρ * U.card) := by ring
        _ ≤ (N - w) * ((N - w)^ρ * H.card) := Nat.mul_le_mul_left _ hle
        _ = (N - w)^(ρ + 1) * H.card := by ring

/-! ### The finite count -/

/-- **The several-row count.**  The residues modulo `3^height N` with more than
`#lowRegion N b + w height N` near sites number at most
`N^ρ (2 (r + 1))^(2 ρ (height N / r + 1)) 3^(height N - m)`, whenever
`N^ρ m ≤ (N^ρ - (N - w)^ρ) (b + 1)`: more than `b` positions are covered in at least `w` rows, `ρ`
rows chosen greedily cover `m` of them, and `TwistRowCount.card_covered_le` counts the twists for
each choice of rows. -/
theorem card_near_gt_le {N r w ρ b m : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hw : w ≤ N)
    (hm : N^ρ * m ≤ (N^ρ - (N - w)^ρ) * (b + 1)) :
    ((Finset.range (3^height N)).filter fun c =>
        (lowRegion N b).card + w * height N < (nearSites c N r).card).card ≤
      N^ρ * ((2 * (r + 1))^(2 * ρ * (height N / r + 1)) * 3^(height N - m)) := by
  have hsub : ((Finset.range (3^height N)).filter fun c =>
        (lowRegion N b).card + w * height N < (nearSites c N r).card) ⊆
      (rowSets N ρ).biUnion fun R => (Finset.range (3^height N)).filter fun c =>
        m ≤ (covered c R r).card := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcB, hcM⟩ := hc
    obtain ⟨H, hHdef⟩ : ∃ H, H = (Finset.range (height N)).filter fun p => w ≤ cov c N r p :=
      ⟨_, rfl⟩
    have hHw : ∀ p ∈ H, w ≤ cov c N r p := by
      intro p hp
      rw [hHdef, Finset.mem_filter] at hp
      exact hp.2
    have hnear : (nearSites c N r).card ≤ (lowRegion N H.card).card + w * height N := by
      have h1 := nearSites_card_le_sum_cov c N r hr
      have h2 : ∑ p ∈ Finset.range (height N), cov c N r p =
          ∑ p ∈ H, cov c N r p +
            ∑ p ∈ (Finset.range (height N)).filter (fun p => ¬ w ≤ cov c N r p),
              cov c N r p := by
        rw [hHdef, Finset.sum_filter_add_sum_filter_not]
      have h3 : ∑ p ∈ H, cov c N r p ≤ (lowRegion N H.card).card :=
        calc ∑ p ∈ H, cov c N r p ≤ ∑ p ∈ H, cap N p :=
              Finset.sum_le_sum fun p _ => cov_le_cap c N r p
          _ ≤ ∑ p ∈ Finset.range H.card, cap N p :=
              sum_le_sum_range_of_antitone (cap_antitone N) H
          _ ≤ (lowRegion N H.card).card := sum_cap_le_lowRegion N H.card
      have h4 : ∑ p ∈ (Finset.range (height N)).filter (fun p => ¬ w ≤ cov c N r p),
          cov c N r p ≤ w * height N :=
        calc ∑ p ∈ (Finset.range (height N)).filter (fun p => ¬ w ≤ cov c N r p), cov c N r p
            ≤ ∑ _p ∈ (Finset.range (height N)).filter (fun p => ¬ w ≤ cov c N r p), w :=
              Finset.sum_le_sum fun p hp => by
                have := (Finset.mem_filter.mp hp).2
                omega
          _ = ((Finset.range (height N)).filter (fun p => ¬ w ≤ cov c N r p)).card * w := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ height N * w :=
              Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
          _ = w * height N := Nat.mul_comm _ _
      omega
    have hHb : b + 1 ≤ H.card := by
      by_contra hcon
      have hle : H.card ≤ b := by omega
      have hmono : (lowRegion N H.card).card ≤ (lowRegion N b).card := by
        apply Finset.card_le_card
        intro p hp
        rw [lowRegion, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.trans hle⟩
      omega
    obtain ⟨R, hR, hgreedy⟩ := exists_rows hN hw hHw ρ
    rw [Finset.mem_biUnion]
    refine ⟨R, hR, Finset.mem_filter.mpr ⟨hcB, ?_⟩⟩
    have hpow : (N - w)^ρ ≤ N^ρ := Nat.pow_le_pow_left (Nat.sub_le N w) ρ
    have hcard : H.card ≤ (H \ covered c R r).card + (covered c R r).card :=
      calc H.card ≤ ((H \ covered c R r) ∪ covered c R r).card :=
            Finset.card_le_card (by
              intro p hp
              rw [Finset.mem_union, Finset.mem_sdiff]
              tauto)
        _ ≤ _ := Finset.card_union_le _ _
    have h5 : (N^ρ - (N - w)^ρ) * H.card ≤ N^ρ * (covered c R r).card := by
      have e : (N^ρ - (N - w)^ρ) * H.card + (N - w)^ρ * H.card = N^ρ * H.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
      have h6 : N^ρ * H.card ≤
          N^ρ * (H \ covered c R r).card + N^ρ * (covered c R r).card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ hcard
      omega
    have h7 : N^ρ * m ≤ N^ρ * (covered c R r).card :=
      hm.trans ((Nat.mul_le_mul_left _ hHb).trans h5)
    exact Nat.le_of_mul_le_mul_left h7 (pow_pos (by omega) ρ)
  calc ((Finset.range (3^height N)).filter fun c =>
        (lowRegion N b).card + w * height N < (nearSites c N r).card).card
      ≤ ((rowSets N ρ).biUnion fun R => (Finset.range (3^height N)).filter fun c =>
          m ≤ (covered c R r).card).card := Finset.card_le_card hsub
    _ ≤ ∑ R ∈ rowSets N ρ, ((Finset.range (3^height N)).filter fun c =>
          m ≤ (covered c R r).card).card := Finset.card_biUnion_le
    _ ≤ ∑ _R ∈ rowSets N ρ,
          (2 * (r + 1))^(2 * ρ * (height N / r + 1)) * 3^(height N - m) := by
        apply Finset.sum_le_sum
        intro R hR
        obtain ⟨hRsub, hRcard⟩ := mem_rowSets hR
        have h := card_covered_le R r (height N) m hr
          (fun n hn => hmono' (Finset.mem_Icc.mp (hRsub hn)).2)
        refine h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_))
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hRcard)
    _ = (rowSets N ρ).card *
          ((2 * (r + 1))^(2 * ρ * (height N / r + 1)) * 3^(height N - m)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N^ρ * ((2 * (r + 1))^(2 * ρ * (height N / r + 1)) * 3^(height N - m)) :=
        Nat.mul_le_mul_right _ (card_rowSets_le N ρ)

/-! ### The share form -/

/-- A power of a linear function is below an exponential from some point on. -/
private theorem exists_scale_pow {η : ℝ} (hη : 0 < η) (ρ : ℕ) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      (2 * ((r:ℝ) + 1))^(2 * ρ) ≤ (3:ℝ)^(η/4 * (r:ℝ)) := by
  have ha : (1:ℝ) < (3:ℝ)^(η/4) := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * ρ) ha
  have h4pos : (0:ℝ) < (4:ℝ)^(2 * ρ) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2 * ρ) / ((3:ℝ)^(η/4))^n < 1 / (4:ℝ)^(2 * ρ) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp hev
  refine ⟨max r₁ 1, le_max_right _ _, fun r hr => ?_⟩
  have h1 := hr₁ r ((le_max_left _ _).trans hr)
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (le_max_right r₁ 1).trans hr
  have hpos : (0:ℝ) < ((3:ℝ)^(η/4))^r := by positivity
  rw [div_lt_iff₀ hpos] at h1
  have h2 : ((3:ℝ)^(η/4))^r = (3:ℝ)^(η/4 * (r:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h2] at h1
  have h5 : (r:ℝ)^(2 * ρ) * (4:ℝ)^(2 * ρ) < (3:ℝ)^(η/4 * (r:ℝ)) := by
    have h6 := mul_lt_mul_of_pos_right h1 h4pos
    calc (r:ℝ)^(2 * ρ) * (4:ℝ)^(2 * ρ)
        < 1 / (4:ℝ)^(2 * ρ) * (3:ℝ)^(η/4 * (r:ℝ)) * (4:ℝ)^(2 * ρ) := h6
      _ = (3:ℝ)^(η/4 * (r:ℝ)) := by field_simp
  have h3 : (2 * ((r:ℝ) + 1))^(2 * ρ) ≤ ((r:ℝ) * 4)^(2 * ρ) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h7 : ((r:ℝ) * 4)^(2 * ρ) = (r:ℝ)^(2 * ρ) * (4:ℝ)^(2 * ρ) := mul_pow _ _ _
  rw [h7] at h3
  exact h3.trans h5.le

private theorem card_twists_share_le_sharp_aux {v η : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ᶠ N in atTop,
      (((Finset.range (3^height N)).filter fun c =>
          (2*v - v^2 + η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
            ((nearSites c N r).card : ℝ)).card : ℝ) ≤
        (3:ℝ)^((1 - v + η) * (height N : ℝ)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, (1 - η/8)^ρ < η/2 :=
    exists_pow_lt_of_lt_one (by positivity) (by linarith)
  obtain ⟨r₀, hr₀1, hr₀⟩ := exists_scale_pow hη ρ
  refine ⟨r₀, hr₀1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀1.trans hr
  have hscale := hr₀ r hr
  have hpos3 : (0:ℝ) < 3 := by norm_num
  have h1le3 : (1:ℝ) ≤ 3 := by norm_num
  have ha : (1:ℝ) < (3:ℝ)^(η/8) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (3:ℝ)^(η/8 + η/4 * (r:ℝ) + 1) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt ρ ha
  have hev : ∀ᶠ N : ℕ in atTop, (N:ℝ)^ρ / ((3:ℝ)^(η/8))^N < 1 / C :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, eventually_ge_atTop (2 * ⌈(18:ℝ)/η⌉₊ + 2)] with N hN hNbig
  have hN1 : 1 ≤ N := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = height N := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (sites 2 3 N Set.univ).card := ⟨_, rfl⟩
  rw [← hh, ← hS]
  -- sizes
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have hhalf := half_le_height N
  rw [← hh] at hhalf
  have hhN : (N:ℝ) ≤ 2 * (h:ℝ) + 1 := by
    have h2 : N ≤ 2 * h + 1 := by omega
    exact_mod_cast h2
  have hhle : (h:ℝ) ≤ (N:ℝ) := by
    rw [hh]
    exact_mod_cast height_le N
  have hηh : 18 ≤ η * (h:ℝ) := by
    have h2 : ⌈(18:ℝ)/η⌉₊ ≤ h := by omega
    have h3 : (18:ℝ)/η ≤ (h:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [div_le_iff₀ hη] at h3
    linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by
    by_contra hcon
    have : (h:ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg h)
    rw [this] at hηh
    linarith
  have hSl : ((N:ℝ) + 1) * (h:ℝ) ≤ 2 * (S:ℝ) + ((N:ℝ) + 1) := by
    rw [hh, hS]
    exact_mod_cast le_two_mul_card_sites N
  -- the threshold `w`, the cut `b`, the number `m` of forced digits
  obtain ⟨w, hwdef⟩ : ∃ w, w = ⌈η/8 * (N:ℝ)⌉₊ := ⟨_, rfl⟩
  have hw0 : η/8 * (N:ℝ) ≤ (w:ℝ) := by rw [hwdef]; exact Nat.le_ceil _
  have hw1 : (w:ℝ) < η/8 * (N:ℝ) + 1 := by
    rw [hwdef]
    exact Nat.ceil_lt_add_one (by positivity)
  have hwN : w ≤ N := by
    rw [hwdef]
    apply Nat.ceil_le.mpr
    have := mul_le_mul_of_nonneg_right (by linarith : η/8 ≤ 1) hNpos.le
    linarith
  obtain ⟨b, hbdef⟩ : ∃ b, b = ⌊v * (h:ℝ)⌋₊ := ⟨_, rfl⟩
  have hvh : 0 ≤ v * (h:ℝ) := mul_nonneg hv0 hhpos.le
  have hvh1 : v * (h:ℝ) ≤ (h:ℝ) := by
    have := mul_le_mul_of_nonneg_right hv1 hhpos.le
    linarith
  have hble : (b:ℝ) ≤ v * (h:ℝ) := by rw [hbdef]; exact Nat.floor_le hvh
  have hbgt : v * (h:ℝ) < (b:ℝ) + 1 := by rw [hbdef]; exact Nat.lt_floor_add_one _
  obtain ⟨m, hmdef⟩ : ∃ m, m = ⌊(1 - η/2) * (v * (h:ℝ))⌋₊ := ⟨_, rfl⟩
  have hmnn : 0 ≤ (1 - η/2) * (v * (h:ℝ)) := mul_nonneg (by linarith) hvh
  have hmle : (m:ℝ) ≤ (1 - η/2) * (v * (h:ℝ)) := by rw [hmdef]; exact Nat.floor_le hmnn
  have hmgt : (1 - η/2) * (v * (h:ℝ)) < (m:ℝ) + 1 := by
    rw [hmdef]
    exact Nat.lt_floor_add_one _
  -- the hypothesis of the finite count
  obtain ⟨d, hd⟩ : ∃ d, d = N - w := ⟨_, rfl⟩
  have hdw : d + w = N := by omega
  have hdwR : (d:ℝ) + (w:ℝ) = (N:ℝ) := by exact_mod_cast hdw
  have hpow : d^ρ ≤ N^ρ := Nat.pow_le_pow_left (by omega) ρ
  obtain ⟨D, hD⟩ : ∃ D, D = N^ρ - d^ρ := ⟨_, rfl⟩
  have hDd : D + d^ρ = N^ρ := by rw [hD]; exact Nat.sub_add_cancel hpow
  have hDdR : (D:ℝ) + (d:ℝ)^ρ = (N:ℝ)^ρ := by exact_mod_cast hDd
  have hNρ : (0:ℝ) < (N:ℝ)^ρ := by positivity
  have hm : N^ρ * m ≤ D * (b + 1) := by
    have hdle : (d:ℝ) ≤ (1 - η/8) * (N:ℝ) := by linarith
    have h1 : (d:ℝ)^ρ ≤ (η/2) * (N:ℝ)^ρ :=
      calc (d:ℝ)^ρ ≤ ((1 - η/8) * (N:ℝ))^ρ := pow_le_pow_left₀ (Nat.cast_nonneg _) hdle ρ
        _ = (1 - η/8)^ρ * (N:ℝ)^ρ := mul_pow _ _ _
        _ ≤ (η/2) * (N:ℝ)^ρ := mul_le_mul_of_nonneg_right hρ.le hNρ.le
    have h4 : (1 - η/2) * (N:ℝ)^ρ ≤ (D:ℝ) := by linarith
    have h5 : (m:ℝ) ≤ (1 - η/2) * ((b:ℝ) + 1) := by
      have : (1 - η/2) * (v * (h:ℝ)) ≤ (1 - η/2) * ((b:ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hbgt.le (by linarith)
      linarith
    have h3 : (N:ℝ)^ρ * (m:ℝ) ≤ (D:ℝ) * ((b:ℝ) + 1) :=
      calc (N:ℝ)^ρ * (m:ℝ) ≤ (N:ℝ)^ρ * ((1 - η/2) * ((b:ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h5 hNρ.le
        _ = ((1 - η/2) * (N:ℝ)^ρ) * ((b:ℝ) + 1) := by ring
        _ ≤ (D:ℝ) * ((b:ℝ) + 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
    exact_mod_cast h3
  have hcount := card_near_gt_le (N := N) (r := r) (w := w) (ρ := ρ) (b := b) (m := m)
    hN1 hr1 hwN (by rw [← hd, ← hD]; exact hm)
  rw [← hh] at hcount
  -- the share condition implies the count condition
  have hlow := lowRegion_card_le hv0 hv1 (N := N) (b := b) (by rw [← hh]; exact hble)
  rw [← hS] at hlow
  have hincl : ((Finset.range (3^h)).filter fun c =>
        (2*v - v^2 + η) * (S:ℝ) ≤ ((nearSites c N r).card : ℝ)) ⊆
      (Finset.range (3^h)).filter fun c =>
        (lowRegion N b).card + w * h < (nearSites c N r).card := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have hc2 := hc.2
    have hwh : (w:ℝ) * (h:ℝ) < (η/8 * (N:ℝ) + 1) * (h:ℝ) := mul_lt_mul_of_pos_right hw1 hhpos
    have hp1 : 18 * (N:ℝ) ≤ η * (h:ℝ) * (N:ℝ) := mul_le_mul_of_nonneg_right hηh hNpos.le
    have hp2 : η * (((N:ℝ) + 1) * (h:ℝ)) ≤ η * (2 * (S:ℝ) + ((N:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hSl hη.le
    have hp3 : η * (N:ℝ) ≤ (N:ℝ) := by
      have := mul_le_mul_of_nonneg_right hη1 hNpos.le
      linarith
    have h1 : ((lowRegion N b).card : ℝ) + (w:ℝ) * (h:ℝ) < ((nearSites c N r).card : ℝ) := by
      linarith
    exact_mod_cast h1
  have hcountR : (((Finset.range (3^h)).filter fun c =>
        (2*v - v^2 + η) * (S:ℝ) ≤ ((nearSites c N r).card : ℝ)).card : ℝ) ≤
      (N:ℝ)^ρ * (((2 * ((r:ℝ) + 1))^(2 * ρ))^(h / r + 1) * (3:ℝ)^(h - m)) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hincl).trans hcount)
    push_cast at h1
    rw [pow_mul] at h1
    exact h1
  -- the three factors as powers of 3
  have hNle : (N:ℝ)^ρ ≤ (3:ℝ)^(η/8 * (2 * (h:ℝ) + 1) - (η/8 + η/4 * (r:ℝ) + 1)) := by
    have hpowpos : (0:ℝ) < ((3:ℝ)^(η/8))^N := by positivity
    rw [div_lt_iff₀ hpowpos] at hN
    have h2 : ((3:ℝ)^(η/8))^N = (3:ℝ)^(η/8 * (N:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos3.le]
    rw [h2] at hN
    have h3 : (3:ℝ)^(η/8 * (N:ℝ)) ≤ (3:ℝ)^(η/8 * (2 * (h:ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le h1le3
        (mul_le_mul_of_nonneg_left hhN (by positivity))
    rw [Real.rpow_sub hpos3, ← hC, le_div_iff₀ hCpos]
    have h4 : (N:ℝ)^ρ * C ≤ (3:ℝ)^(η/8 * (N:ℝ)) := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hCpos] at hN
      exact hN.le
    exact h4.trans h3
  have hFle : ((2 * ((r:ℝ) + 1))^(2 * ρ))^(h / r + 1) ≤ (3:ℝ)^(η/4 * ((h:ℝ) + (r:ℝ))) := by
    have h1 : ((2 * ((r:ℝ) + 1))^(2 * ρ))^(h / r + 1) ≤ ((3:ℝ)^(η/4 * (r:ℝ)))^(h / r + 1) :=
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
  have hPle : (3:ℝ)^(h - m) ≤ (3:ℝ)^((1 - v + η/2) * (h:ℝ) + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h1le3
    have hq1 : η/2 * (v * (h:ℝ)) ≤ η/2 * (h:ℝ) :=
      mul_le_mul_of_nonneg_left hvh1 (by positivity)
    rcases le_total m h with hmh | hmh
    · rw [Nat.cast_sub hmh]
      linarith
    · rw [Nat.sub_eq_zero_of_le hmh, Nat.cast_zero]
      have hq2 : 0 ≤ η/2 * (h:ℝ) := by positivity
      linarith
  calc (((Finset.range (3^h)).filter fun c =>
        (2*v - v^2 + η) * (S:ℝ) ≤ ((nearSites c N r).card : ℝ)).card : ℝ)
      ≤ (N:ℝ)^ρ * (((2 * ((r:ℝ) + 1))^(2 * ρ))^(h / r + 1) * (3:ℝ)^(h - m)) := hcountR
    _ ≤ (3:ℝ)^(η/8 * (2 * (h:ℝ) + 1) - (η/8 + η/4 * (r:ℝ) + 1)) *
          ((3:ℝ)^(η/4 * ((h:ℝ) + (r:ℝ))) * (3:ℝ)^((1 - v + η/2) * (h:ℝ) + 1)) :=
        mul_le_mul hNle (mul_le_mul hFle hPle (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = (3:ℝ)^(η/8 * (2 * (h:ℝ) + 1) - (η/8 + η/4 * (r:ℝ) + 1) +
          (η/4 * ((h:ℝ) + (r:ℝ)) + ((1 - v + η/2) * (h:ℝ) + 1))) := by
        rw [← Real.rpow_add hpos3, ← Real.rpow_add hpos3]
    _ ≤ (3:ℝ)^((1 - v + η) * (h:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1le3 (le_of_eq (by ring))

/-- **The sharp upper count over all residues.**  For `0 ≤ v ≤ 1` and `η > 0` there is `r₀` such
that for every scale `r ≥ r₀` and every large `N`, the residues `c` modulo `3^height N` with
`#near ≥ (2v - v² + η) #sites` number at most `3^((1 - v + η) height N)`.  With
`TwistCountLower.card_twists_share_ge_all` the exponent `1 - v` is exact.  No cited theorem; the
bound counts residues, unit or not, and says nothing about one twist. -/
@[blueprint (title := "Residues mod 3^height N with near share 2v - v^2 + eta: at most 3^((1 - v + eta) height N), matching the lower count")]
theorem card_twists_share_le_sharp {v η : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hη : 0 < η) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ᶠ N in atTop,
      (((Finset.range (3^height N)).filter fun c =>
          (2*v - v^2 + η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
            ((nearSites c N r).card : ℝ)).card : ℝ) ≤
        (3:ℝ)^((1 - v + η) * (height N : ℝ)) := by
  have hη' : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨r₀, hr₀1, hr₀⟩ := card_twists_share_le_sharp_aux hv0 hv1 hη' (min_le_right _ _)
  refine ⟨r₀, hr₀1, fun r hr => ?_⟩
  filter_upwards [hr₀ r hr] with N hN
  have hsub : ((Finset.range (3^height N)).filter fun c =>
        (2*v - v^2 + η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card ≤
      ((Finset.range (3^height N)).filter fun c =>
        (2*v - v^2 + min η 1) * ((sites 2 3 N Set.univ).card : ℝ) ≤
          ((nearSites c N r).card : ℝ)).card := by
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, le_trans ?_ hc.2⟩
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left η 1]) (Nat.cast_nonneg _)
  calc _ ≤ _ := by exact_mod_cast hsub
    _ ≤ (3:ℝ)^((1 - v + min η 1) * (height N : ℝ)) := hN
    _ ≤ (3:ℝ)^((1 - v + η) * (height N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by linarith [min_le_left η 1]) (Nat.cast_nonneg _))

/-- **The rate of the count over all residues.**  For `0 ≤ v ≤ 1` and `η > 0`, at every scale
`r ≥ r₀` and every large `N`: at least `3^((1 - v) height N)` residues modulo `3^height N` have
near share `≥ 2v - v² - η`, and at most `3^((1 - v + η) height N)` have near share
`≥ 2v - v² + η`. -/
@[blueprint (title := "The count of residues mod 3^height N by near share has exponential rate 1 - v at share 2v - v^2 (two-sided)")]
theorem card_twists_share_rate {v η : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hη : 0 < η) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ᶠ N in atTop,
      (3:ℝ)^((1 - v) * (height N : ℝ)) ≤
        (((Finset.range (3^height N)).filter fun c =>
          (2*v - v^2 - η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
            ((nearSites c N r).card : ℝ)).card : ℝ) ∧
      (((Finset.range (3^height N)).filter fun c =>
          (2*v - v^2 + η) * ((sites 2 3 N Set.univ).card : ℝ) ≤
            ((nearSites c N r).card : ℝ)).card : ℝ) ≤
        (3:ℝ)^((1 - v + η) * (height N : ℝ)) := by
  obtain ⟨r₀, hr₀1, hr₀⟩ := card_twists_share_le_sharp hv0 hv1 hη
  refine ⟨r₀, hr₀1, fun r hr => ?_⟩
  filter_upwards [hr₀ r hr, card_twists_share_ge_all hv0 hv1 hη r] with N hN hN'
  exact ⟨hN', hN⟩

/-- **The `β`-form.**  For `β ≤ 1` and `η > 0`, at every scale `r ≥ r₀` and every large `N`,
the residues modulo `3^height N` with near share `≥ β` number at most
`3^((√(1 - β) + η) height N)`.  Since `√(1 - β) ≤ 1 - β/2` this contains
`TwistRowCount.card_twists_share_le`. -/
@[blueprint (title := "Residues mod 3^height N with near share beta: at most 3^((sqrt(1 - beta) + eta) height N)")]
theorem card_twists_share_le_sqrt {β η : ℝ} (hβ1 : β ≤ 1) (hη : 0 < η) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r, r₀ ≤ r → ∀ᶠ N in atTop,
      (((Finset.range (3^height N)).filter fun c =>
          β * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((nearSites c N r).card : ℝ)).card : ℝ) ≤
        (3:ℝ)^((Real.sqrt (1 - β) + η) * (height N : ℝ)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 - β) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s^2 = 1 - β := by rw [hs]; exact Real.sq_sqrt (by linarith)
  rw [← hs]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min η 1 / 2 := ⟨_, rfl⟩
  have hmin : 0 < min η 1 := lt_min hη one_pos
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hεη : 2 * ε ≤ η := by rw [hε]; linarith [min_le_left η 1]
  have hε1 : ε ≤ 1 := by rw [hε]; linarith [min_le_right η 1]
  rcases le_or_gt (s + ε) 1 with hcase | hcase
  · obtain ⟨r₀, hr₀1, hr₀⟩ := card_twists_share_le_sharp (v := 1 - s - ε) (η := ε^2)
      (by linarith) (by linarith) (by positivity)
    refine ⟨r₀, hr₀1, fun r hr => ?_⟩
    filter_upwards [hr₀ r hr] with N hN
    have hsub : ((Finset.range (3^height N)).filter fun c =>
          β * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((nearSites c N r).card : ℝ)).card ≤
        ((Finset.range (3^height N)).filter fun c =>
          (2*(1 - s - ε) - (1 - s - ε)^2 + ε^2) * ((sites 2 3 N Set.univ).card : ℝ) ≤
            ((nearSites c N r).card : ℝ)).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, le_trans ?_ hc.2⟩
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      nlinarith [mul_nonneg hs0 hε0.le]
    have hexp : 1 - (1 - s - ε) + ε^2 ≤ s + η := by nlinarith
    calc _ ≤ _ := by exact_mod_cast hsub
      _ ≤ (3:ℝ)^((1 - (1 - s - ε) + ε^2) * (height N : ℝ)) := hN
      _ ≤ (3:ℝ)^((s + η) * (height N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))
  · refine ⟨1, le_refl _, fun r _ => Filter.Eventually.of_forall fun N => ?_⟩
    have h1 : ((Finset.range (3^height N)).filter fun c =>
          β * ((sites 2 3 N Set.univ).card : ℝ) ≤ ((nearSites c N r).card : ℝ)).card ≤
        3^height N := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (((3^height N : ℕ)) : ℝ) = (3:ℝ)^((height N : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      ring
    calc _ ≤ (((3^height N : ℕ)) : ℝ) := by exact_mod_cast h1
      _ = (3:ℝ)^((height N : ℕ) : ℝ) := h2
      _ ≤ (3:ℝ)^((s + η) * (height N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))

end NormalNumbers.ConjecturePoolDigits.TwistCountSharp
