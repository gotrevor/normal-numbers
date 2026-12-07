/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpPrime

/-!
# Dyadic roots of `e`: cutoffs whose numerator vanishes at every prime of a set are rare

Read `../../../MAZE.md` (row "Dyadic roots of e: prefix frequencies").

The CRT observation.  For a prime `q` and any `Q`, `numer Q j mod q` depends only
on `j mod q` (`numer_mod_periodic`: at `q ∣ j` the recursion resets to `1`), and two consecutive
residues are never both `0` (`P_(j+1) = 1 + (j+1) Q P_j`).  So the zero set `Z_q ⊆ range q` has
`2 |Z_q| ≤ q` (`zeroSet_card`).  By the Chinese remainder theorem (`crt_count`), among
`j < N ∏ q` the cutoffs with `q ∣ numer Q j` for **every** `q` in a set `S` of primes number
exactly `N ∏ |Z_q|`, at most `N ∏ q / 2^|S|` (`bad_count_le`).  Uniform in `Q`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpCRT

open Finset NormalNumbers.SqrtTwoRoutes.ExpCutoff

/-! ## Residues of the numerator modulo a prime -/

theorem numer_mod_periodic (Q q j : ℕ) (hq : 0 < q) : numer Q j % q = numer Q (j % q) % q := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hdiv : (j + 1) % q = 0
    · rw [hdiv, numer, numer]
      have : (j + 1) * Q * numer Q j % q = 0 := by
        rw [Nat.mul_mod, Nat.mul_mod (j + 1), hdiv]; simp
      rw [Nat.add_mod, this]; simp
    · have hlt : j % q + 1 < q := by
        by_contra hge
        apply hdiv
        rw [Nat.add_mod, show j % q = q - 1 by have := Nat.mod_lt j hq; omega]
        rcases Nat.lt_or_ge 1 q with h1 | h1
        · rw [Nat.one_mod_eq_one.2 (by omega), Nat.sub_add_cancel hq, Nat.mod_self]
        · have : q = 1 := by omega
          subst this; simp
      have hi : (j + 1) % q = j % q + 1 := by
        rw [Nat.add_mod]
        rcases Nat.lt_or_ge 1 q with h1 | h1
        · rw [Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt hlt]
        · omega
      rw [hi]
      have h1 : j + 1 ≡ j % q + 1 [MOD q] := by
        show (j + 1) % q = (j % q + 1) % q
        rw [hi, Nat.mod_eq_of_lt hlt]
      have h2 : numer Q j ≡ numer Q (j % q) [MOD q] := ih
      have := Nat.ModEq.add_left 1 (Nat.ModEq.mul (Nat.ModEq.mul_right Q h1) h2)
      exact this

/-- The residues `i < q` at which `q ∣ numer Q i`. -/
def zeroSet (Q q : ℕ) : Finset ℕ := (range q).filter fun i => numer Q i % q = 0

/-- **At most half the residues are zeros.** -/
theorem zeroSet_card (Q q : ℕ) (hq : 2 ≤ q) : 2 * (zeroSet Q q).card ≤ q := by
  set Z := zeroSet Q q
  have hsub : Z.image (fun i => (i + 1) % q) ⊆ range q \ Z := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨hiq, hz⟩ := mem_filter.1 hi
    have hiq := mem_range.1 hiq
    refine mem_sdiff.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), fun hm => ?_⟩
    obtain ⟨-, hz'⟩ := mem_filter.1 hm
    rw [← numer_mod_periodic Q q (i + 1) (by omega), numer, Nat.add_mod, Nat.mul_mod, hz] at hz'
    simp [Nat.one_mod_eq_one.2 (by omega : q ≠ 1)] at hz'
  have hinj : Set.InjOn (fun i => (i + 1) % q) Z := by
    intro i hi i' hi' h
    have h1 := mem_range.1 (mem_filter.1 hi).1
    have h2 := mem_range.1 (mem_filter.1 hi').1
    simp only at h
    rcases Nat.lt_or_ge (i + 1) q with a1 | a1 <;> rcases Nat.lt_or_ge (i' + 1) q with a2 | a2
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h; omega
    · rw [Nat.mod_eq_of_lt a1, show i' + 1 = q by omega, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt a2, show i + 1 = q by omega, Nat.mod_self] at h; omega
    · omega
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  have h2 := card_sdiff_add_card_eq_card (show Z ⊆ range q from filter_subset _ _)
  rw [card_range] at h2
  omega

/-! ## The Chinese remainder count -/

/-- Two coprime moduli: residues pairs are counted by the product. -/
theorem crt_pair (A q : ℕ) (hA : 0 < A) (hq : 0 < q) (hc : Nat.Coprime A q) (X Y : Finset ℕ)
    (hX : X ⊆ range A) (hY : Y ⊆ range q) :
    ((range (A * q)).filter fun j => j % A ∈ X ∧ j % q ∈ Y).card = X.card * Y.card := by
  set φ : ℕ → ℕ × ℕ := fun j => (j % A, j % q)
  have hinj : Set.InjOn φ (range (A * q)) := by
    intro j hj j' hj' h
    simp only [φ, Prod.mk.injEq] at h
    have h1 : j ≡ j' [MOD A] := h.1
    have h2 : j ≡ j' [MOD q] := h.2
    have := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨h1, h2⟩
    have hj := mem_range.1 (mem_coe.1 hj); have hj' := mem_range.1 (mem_coe.1 hj')
    exact Nat.ModEq.eq_of_lt_of_lt this hj hj'
  have himg : (range (A * q)).image φ = range A ×ˢ range q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hA), mem_range.2 (Nat.mod_lt _ hq)⟩
    · rw [card_image_of_injOn hinj, card_product, card_range, card_range, card_range]
  have hfil : ((range (A * q)).filter fun j => j % A ∈ X ∧ j % q ∈ Y).image φ = X ×ˢ Y := by
    ext ⟨x, y⟩
    constructor
    · intro hx
      obtain ⟨j, hj, he⟩ := mem_image.1 hx
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
      simp only [φ, Prod.mk.injEq] at he
      rw [← he.1, ← he.2]; exact mem_product.2 ⟨h1, h2⟩
    · intro hxy
      obtain ⟨hx, hy⟩ := mem_product.1 hxy
      have : (x, y) ∈ (range (A * q)).image φ := by
        rw [himg]; exact mem_product.2 ⟨hX hx, hY hy⟩
      obtain ⟨j, hj, he⟩ := mem_image.1 this
      refine mem_image.2 ⟨j, mem_filter.2 ⟨hj, ?_, ?_⟩, he⟩
      · simp only [φ, Prod.mk.injEq] at he; rw [he.1]; exact hx
      · simp only [φ, Prod.mk.injEq] at he; rw [he.2]; exact hy
  rw [← card_product, ← hfil, card_image_of_injOn (hinj.mono (by
    intro j hj; exact mem_coe.2 (mem_filter.1 (mem_coe.1 hj)).1))]

/-- **CRT count over a set of primes.** -/
theorem crt_count (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (Z : ℕ → Finset ℕ)
    (hZ : ∀ q ∈ S, Z q ⊆ range q) :
    ((range (∏ q ∈ S, q)).filter fun j => ∀ q ∈ S, j % q ∈ Z q).card = ∏ q ∈ S, (Z q).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hqS ih =>
    have hq := hS q (mem_insert_self q S)
    have hS' : ∀ q' ∈ S, q'.Prime := fun q' h => hS q' (mem_insert_of_mem h)
    have hZ' : ∀ q' ∈ S, Z q' ⊆ range q' := fun q' h => hZ q' (mem_insert_of_mem h)
    set A := ∏ q' ∈ S, q'
    have hA : 0 < A := prod_pos fun q' h => (hS' q' h).pos
    have hc : Nat.Coprime A q := by
      apply Nat.Coprime.prod_left
      intro q' hq'
      exact (Nat.coprime_primes (hS' q' hq') hq).2 (by rintro rfl; exact hqS hq')
    set X := (range A).filter fun j => ∀ q' ∈ S, j % q' ∈ Z q'
    have key := crt_pair A q hA hq.pos hc X (Z q) (filter_subset _ _) (hZ q (mem_insert_self q S))
    rw [prod_insert hqS, prod_insert hqS, mul_comm q A, mul_comm ((Z q).card), ← ih hS' hZ', ← key]
    congr 1
    refine filter_congr fun j _ => ?_
    simp only [X, mem_filter, mem_range, forall_mem_insert]
    have hmod : ∀ q' ∈ S, j % A % q' = j % q' := fun q' h =>
      Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ h)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Nat.mod_lt _ hA, fun q' h => by rw [hmod q' h]; exact h2 q' h⟩, h1⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, fun q' h => by rw [← hmod q' h]; exact h1 q' h⟩

/-- **Cutoffs bad at every prime of `S` are rare**: among `j < J` at most
`(J + ∏ q) / 2^|S|` have `q ∣ numer Q j` for all `q ∈ S`. -/
theorem bad_count_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (Q J : ℕ) :
    2 ^ S.card * ((range J).filter fun j => ∀ q ∈ S, numer Q j % q = 0).card
      ≤ J + ∏ q ∈ S, q := by
  classical
  set M := ∏ q ∈ S, q
  have hM : 0 < M := prod_pos fun q h => (hS q h).pos
  set bad := fun j => ∀ q ∈ S, numer Q j % q = 0
  -- periodicity: `bad j` depends on `j % M`
  have hper : ∀ j, bad j ↔ ∀ q ∈ S, j % M % q ∈ zeroSet Q q := by
    intro j
    simp only [bad, zeroSet, mem_filter, mem_range]
    refine forall₂_congr fun q hq => ?_
    have hqp := (hS q hq).pos
    rw [Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ hq), numer_mod_periodic Q q j hqp]
    exact ⟨fun h => ⟨Nat.mod_lt _ hqp, h⟩, fun h => h.2⟩
  have hone : ((range M).filter bad).card = ∏ q ∈ S, (zeroSet Q q).card := by
    rw [← crt_count S hS (zeroSet Q) (fun q _ => filter_subset _ _)]
    congr 1
    refine filter_congr fun j hj => ?_
    rw [hper, Nat.mod_eq_of_lt (mem_range.1 hj)]
  -- `N` periods
  set N := J / M + 1
  have hJN : J ≤ N * M := by
    have := Nat.lt_div_mul_add (a := J) hM; simp only [N, add_mul, one_mul]; omega
  have hNcount : ((range (N * M)).filter bad).card = N * ∏ q ∈ S, (zeroSet Q q).card := by
    rw [card_filter, ExpDyadic.sum_range_mul_blocks, ← hone, card_filter]
    have hk : ∀ k, (∑ r ∈ range M, if bad (k * M + r) then 1 else 0)
        = ∑ r ∈ range M, if bad r then 1 else 0 := by
      intro k
      refine sum_congr rfl fun r hr => ?_
      have : bad (k * M + r) ↔ bad r := by
        rw [hper, hper, Nat.mul_add_mod_of_lt (mem_range.1 hr), Nat.mod_eq_of_lt (mem_range.1 hr)]
      simp only [this]
    rw [sum_congr rfl fun k _ => hk k, sum_const, card_range, smul_eq_mul]
  have hsub : ((range J).filter bad).card ≤ ((range (N * M)).filter bad).card :=
    card_le_card (filter_subset_filter _ fun x hx =>
      mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hJN))
  -- `2^|S| ∏ |Z_q| ≤ ∏ q`
  have hprod : 2 ^ S.card * ∏ q ∈ S, (zeroSet Q q).card ≤ M := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun q hq => zeroSet_card Q q (hS q hq).two_le
  calc 2 ^ S.card * ((range J).filter bad).card
      ≤ 2 ^ S.card * (N * ∏ q ∈ S, (zeroSet Q q).card) := by
        rw [← hNcount]; exact Nat.mul_le_mul_left _ hsub
    _ = N * (2 ^ S.card * ∏ q ∈ S, (zeroSet Q q).card) := by ring
    _ ≤ N * M := Nat.mul_le_mul_left _ hprod
    _ ≤ J + M := by
        have := Nat.div_mul_le_self J M
        simp only [N, add_mul, one_mul]; omega

end NormalNumbers.SqrtTwoRoutes.ExpCRT
