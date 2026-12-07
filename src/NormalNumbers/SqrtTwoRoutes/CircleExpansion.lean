/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CompressedGrid
import NormalNumbers.SqrtTwoRoutes.GoodBatch
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.NumberTheory.Bertrand

/-!
# Difference-set expansion on the circle (direction C)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

This transports the squared-cardinality injection (`CompressedGrid.sq_card`) from `ℤ/h` to the
circle.

Part 1, cells: `cell p y = ⌊p y⌋ mod p`; `cell_inj`: if a finite set `B` of reals has every
`g / p` (mod 1) within `η` of a difference `b - b'`, with `2 p η < 1`, then
`p |cell S| ≤ 6 |cell (S + B)|^2`.

Part 2: `iterate_num`, `packet_cells` (`J` slots with `p ≤ 2^b < 2^(2^J)` reach more than
`p/12` cells, via `M_j = 6 N_j` and `CompressedGrid.half_of_pow`), `csum` and `csum_card`
(iterated `ZMod.cauchy_davenport`), `csum_recover` and `cover_of_csum` (a full cell sumset puts
every target within `n/p` of a real sum).

Part 3: `labset`, `Lset` (labels in consecutive slots, legal with `2F < 2^((m+j)G)`,
`Lset_legal`, additive across ranges, `Lset_add`), `Ph`, `slotB`, `Ph_step`, and
`good_packets`: at `13 J` good positions (`approx_good` plus `difference_iff` make each slot's
difference set `1/(2(Q+1))`-dense), thirteen packets of `J` slots reach every normalized target
within `13/p`, `p` prime, `131 ≤ p ≤ Q`.

POSITIVE (kernel).  Scope: a net of normalized phases at good positions; the good/bad
dichotomy and the coarse grid are `FourRun`'s.
-/

namespace NormalNumbers.SqrtTwoRoutes.CircleExpansion

open Finset Pointwise LegalPrefixDifferences

/-- The cell of a real at resolution `1/p`, as a residue mod `p`. -/
noncomputable def cell (p : ℕ) (y : ℝ) : ZMod p := ((⌊(p : ℝ) * y⌋ : ℤ) : ZMod p)

/-- Floors of a sum: `⌊x + y⌋ - ⌊x⌋ - ⌊y⌋ ∈ {0, 1}`. -/
theorem floor_add_cases (x y : ℝ) : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ ∨ ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + 1 := by
  have h1 := Int.floor_le x; have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y; have h4 := Int.lt_floor_add_one y
  have h5 := Int.floor_le (x + y); have h6 := Int.lt_floor_add_one (x + y)
  have a1 : ((⌊x + y⌋ : ℤ) : ℝ) < ⌊x⌋ + ⌊y⌋ + 2 := by linarith
  have a2 : ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) < ⌊x + y⌋ + 1 := by push_cast; linarith
  have b1 : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by exact_mod_cast a1
  have b2 : ⌊x⌋ + ⌊y⌋ < ⌊x + y⌋ + 1 := by exact_mod_cast a2
  omega

/-- Floors of nearly-integer-apart reals: `|u - v - n| < 1/2` gives
`⌊u⌋ - ⌊v⌋ ∈ {n - 1, n, n + 1}`. -/
theorem floor_sub_cases (u v : ℝ) (n : ℤ) (h : |u - v - n| < 1 / 2) :
    ⌊u⌋ - ⌊v⌋ = n - 1 ∨ ⌊u⌋ - ⌊v⌋ = n ∨ ⌊u⌋ - ⌊v⌋ = n + 1 := by
  have h1 := Int.floor_le u; have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v; have h4 := Int.lt_floor_add_one v
  obtain ⟨h5, h6⟩ := abs_lt.mp h
  have a1 : ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) < n + 2 := by push_cast; linarith
  have a2 : ((n : ℤ) : ℝ) < ⌊u⌋ - ⌊v⌋ + 2 := by linarith
  have b1 : ⌊u⌋ - ⌊v⌋ < n + 2 := by exact_mod_cast a1
  have b2 : n < ⌊u⌋ - ⌊v⌋ + 2 := by exact_mod_cast a2
  omega

/-- **Cell injection.**  Every residue `g` realized (within `η`, mod 1) as a difference in `B`
gives `p |cell S| ≤ 6 |cell (S + B)|^2`. -/
theorem cell_inj (p : ℕ) [NeZero p] (S B : Finset ℝ) {η : ℝ} (hη : 2 * p * η < 1)
    (hB : ∀ g : ZMod p, ∃ b ∈ B, ∃ b' ∈ B, ∃ k : ℤ, |b - b' - (g.val : ℝ) / p - k| ≤ η) :
    p * (S.image (cell p)).card ≤ 6 * ((S + B).image (cell p)).card ^ 2 := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (NeZero.pos p)
  choose bg hbg bg' hbg' kg hkg using hB
  have hrep : ∀ c ∈ S.image (cell p), ∃ s ∈ S, cell p s = c := fun c hc => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc; exact ⟨s, hs, rfl⟩
  choose! rep hrepS hrepc using hrep
  set f : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun x => (cell p (rep x.2 + bg x.1), cell p (rep x.2 + bg' x.1)) with hf
  set D := (univ : Finset (ZMod p)) ×ˢ (S.image (cell p))
  set T := ((S + B).image (cell p)) ×ˢ ((S + B).image (cell p))
  have hmaps : D.image f ⊆ T := by
    intro o ho
    obtain ⟨⟨g, c⟩, hx, rfl⟩ := mem_image.mp ho
    have hc := (mem_product.mp hx).2
    simp only [hf, T, mem_product]
    exact ⟨mem_image_of_mem _ (add_mem_add (hrepS c hc) (hbg g)),
      mem_image_of_mem _ (add_mem_add (hrepS c hc) (hbg' g))⟩
  -- fibers have at most six points
  have hfib : ∀ o ∈ D.image f, (D.filter fun x => f x = o).card ≤ 6 := by
    intro o _
    set E : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)
    set hmap : ℤ × ℤ → ZMod p × ZMod p := fun e =>
      (o.1 - o.2 + (e.1 : ZMod p),
        o.1 - ((⌊(p : ℝ) * bg (o.1 - o.2 + (e.1 : ZMod p))⌋ : ℤ) : ZMod p) - (e.2 : ZMod p))
    have hsub : D.filter (fun x => f x = o) ⊆ E.image hmap := by
      intro x hx
      obtain ⟨hxD, hfx⟩ := mem_filter.mp hx
      obtain ⟨g, c⟩ := x
      have hc := (mem_product.mp hxD).2
      set s := rep c
      have hsc : cell p s = c := hrepc c hc
      simp only [hf] at hfx
      -- the g offset
      have hgo : ∃ e ∈ ({-1, 0, 1} : Finset ℤ), g = o.1 - o.2 + (e : ZMod p) := by
        have hk := hkg g
        have hlt : |(p : ℝ) * (s + bg g) - (p : ℝ) * (s + bg' g) - ((g.val : ℤ) + p * kg g : ℤ)|
            < 1 / 2 := by
          have e1 : (p : ℝ) * (s + bg g) - (p : ℝ) * (s + bg' g) - ((g.val : ℤ) + p * kg g : ℤ) =
              p * (bg g - bg' g - (g.val : ℝ) / p - kg g) := by
            push_cast; field_simp; ring
          rw [e1, abs_mul, abs_of_pos hp0]
          calc (p : ℝ) * |bg g - bg' g - (g.val : ℝ) / p - kg g| ≤ p * η :=
                mul_le_mul_of_nonneg_left hk hp0.le
            _ < 1 / 2 := by linarith
        have hcases := floor_sub_cases _ _ _ hlt
        have ho1 : o.1 = cell p (s + bg g) := by rw [← hfx]
        have ho2 : o.2 = cell p (s + bg' g) := by rw [← hfx]
        have hdiff : o.1 - o.2 =
            ((⌊(p : ℝ) * (s + bg g)⌋ - ⌊(p : ℝ) * (s + bg' g)⌋ : ℤ) : ZMod p) := by
          rw [ho1, ho2, cell, cell]; push_cast; ring
        have hgv : ((g.val : ℕ) : ZMod p) + (p : ZMod p) * (kg g : ZMod p) = g := by
          rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
        rcases hcases with h | h | h
        · refine ⟨1, by simp, ?_⟩
          rw [hdiff, h]; push_cast; linear_combination (-1 : ZMod p) * hgv
        · refine ⟨0, by simp, ?_⟩
          rw [hdiff, h]; push_cast; linear_combination (-1 : ZMod p) * hgv
        · refine ⟨-1, by simp, ?_⟩
          rw [hdiff, h]; push_cast; linear_combination (-1 : ZMod p) * hgv
      obtain ⟨e, he, hge⟩ := hgo
      -- the c offset
      have hco : ∃ e' ∈ ({0, 1} : Finset ℤ),
          c = o.1 - ((⌊(p : ℝ) * bg g⌋ : ℤ) : ZMod p) - (e' : ZMod p) := by
        have ho1 : o.1 = cell p (s + bg g) := by rw [← hfx]
        have hsplit : (p : ℝ) * (s + bg g) = p * s + p * bg g := by ring
        rcases floor_add_cases ((p : ℝ) * s) ((p : ℝ) * bg g) with h | h
        · refine ⟨0, by simp, ?_⟩
          rw [ho1, cell, hsplit, h, ← hsc, cell]; push_cast; ring
        · refine ⟨1, by simp, ?_⟩
          rw [ho1, cell, hsplit, h, ← hsc, cell]; push_cast; ring
      obtain ⟨e', he', hce⟩ := hco
      refine mem_image.mpr ⟨(e, e'), mem_product.mpr ⟨he, he'⟩, ?_⟩
      simp only [hmap, Prod.mk.injEq]
      exact ⟨hge.symm, by rw [hce, ← hge]⟩
    calc (D.filter fun x => f x = o).card ≤ (E.image hmap).card := card_le_card hsub
      _ ≤ E.card := card_image_le
      _ = 6 := by simp [E]
  have h1 := card_le_mul_card_image D 6 hfib
  have h2 : (D.image f).card ≤ T.card := card_le_card hmaps
  have hD : D.card = p * (S.image (cell p)).card := by simp [D, card_product, ZMod.card]
  have hT : T.card = ((S + B).image (cell p)).card ^ 2 := by simp [T, card_product, sq]
  rw [hD] at h1; rw [hT] at h2
  calc p * (S.image (cell p)).card ≤ 6 * (D.image f).card := h1
    _ ≤ 6 * ((S + B).image (cell p)).card ^ 2 := Nat.mul_le_mul_left _ h2

/-! ### Part 2: growth along a packet, the Cauchy-Davenport finish, recovery -/

theorem iterate_num (N J : ℕ) (M : ℕ → ℕ) (h0 : 1 ≤ M 0)
    (hs : ∀ j < J, N * M j ≤ M (j + 1) ^ 2) : ∀ j ≤ J, N ^ (2 ^ j - 1) ≤ M j ^ (2 ^ j) := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have ih := ih (by omega)
    have e : 2 ^ (j + 1) - 1 = 2 ^ j + (2 ^ j - 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    rw [e, pow_add, show 2 ^ (j + 1) = 2 * 2 ^ j by ring, pow_mul]
    calc N ^ 2 ^ j * N ^ (2 ^ j - 1) ≤ N ^ 2 ^ j * M j ^ 2 ^ j := Nat.mul_le_mul_left _ ih
      _ = (N * M j) ^ 2 ^ j := (mul_pow _ _ _).symm
      _ ≤ (M (j + 1) ^ 2) ^ 2 ^ j := Nat.pow_le_pow_left (hs j (by omega)) _

/-- **A packet fills more than a twelfth of the cells** after `J` slots, once
`p ≤ 2^b < 2^(2^J)`. -/
theorem packet_cells (p : ℕ) [NeZero p] (Sq B : ℕ → Finset ℝ) {η : ℝ} (hη : 2 * p * η < 1)
    {J b : ℕ} (hB : ∀ j < J, ∀ g : ZMod p, ∃ x ∈ B j, ∃ x' ∈ B j, ∃ k : ℤ,
      |x - x' - (g.val : ℝ) / p - k| ≤ η)
    (h0 : (Sq 0).Nonempty) (hS : ∀ j, Sq j + B j ⊆ Sq (j + 1)) (hpb : p ≤ 2 ^ b)
    (hbJ : b < 2 ^ J) : p < 12 * ((Sq J).image (cell p)).card := by
  classical
  set M : ℕ → ℕ := fun j => 6 * ((Sq j).image (cell p)).card with hM
  have hstep : ∀ j < J, p * M j ≤ M (j + 1) ^ 2 := by
    intro j hj
    have h1 := cell_inj p (Sq j) (B j) hη (hB j hj)
    have h2 : ((Sq j + B j).image (cell p)).card ≤ ((Sq (j + 1)).image (cell p)).card :=
      card_le_card (image_subset_image (hS j))
    have h3 := Nat.pow_le_pow_left h2 2
    simp only [hM]
    nlinarith
  have hM0 : 1 ≤ M 0 := by
    simp only [hM]
    have : 0 < ((Sq 0).image (cell p)).card := card_pos.mpr (h0.image _)
    omega
  have hit := iterate_num p J M hM0 hstep J le_rfl
  have := CompressedGrid.half_of_pow hpb hbJ hit (NeZero.pos p)
  simp only [hM] at this
  omega

/-- Iterated sumset of cell sets. -/
def csum {p : ℕ} (C : ℕ → Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | n + 1 => csum C n + C n

theorem csum_nonempty {p : ℕ} (C : ℕ → Finset (ZMod p)) (hC : ∀ i, (C i).Nonempty) :
    ∀ n, (csum C n).Nonempty
  | 0 => singleton_nonempty _
  | n + 1 => (csum_nonempty C hC n).add (hC n)

/-- **Iterated Cauchy-Davenport**: either the sumset is everything, or it has lost at most one
per summand. -/
theorem csum_card {p : ℕ} (hp : p.Prime) (C : ℕ → Finset (ZMod p)) (hC : ∀ i, (C i).Nonempty) :
    ∀ n, (csum C n).card = p ∨ ∑ i ∈ range n, (C i).card + 1 ≤ (csum C n).card + n := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : ∀ X : Finset (ZMod p), X.card ≤ p := fun X => by
    have := card_le_univ X; rwa [ZMod.card] at this
  intro n
  induction n with
  | zero => right; simp [csum]
  | succ n ih =>
    have hcd := ZMod.cauchy_davenport hp (csum_nonempty C hC n) (hC n)
    have hC1 : 1 ≤ (C n).card := card_pos.mpr (hC n)
    have hD := hle (csum C n + C n)
    show (csum C n + C n).card = p ∨
      ∑ i ∈ range (n + 1), (C i).card + 1 ≤ (csum C n + C n).card + (n + 1)
    rw [sum_range_succ]
    rcases le_total p ((csum C n).card + (C n).card - 1) with h | h
    · rw [min_eq_left h] at hcd
      left; exact le_antisymm (hle _) hcd
    · rw [min_eq_right h] at hcd
      rcases ih with h' | h'
      · left; omega
      · right; omega

/-- **Recovery**: an element of the cell sumset is the cell-sum of real phases whose sum `s`
satisfies `z ≤ p s ≤ z + n` for an integer lift `z`. -/
theorem csum_recover (p : ℕ) (Ph R : ℕ → Finset ℝ) (hR0 : (0 : ℝ) ∈ R 0)
    (hR : ∀ i, R i + Ph i ⊆ R (i + 1)) :
    ∀ n, ∀ x ∈ csum (fun i => (Ph i).image (cell p)) n, ∃ s ∈ R n, ∃ z : ℤ,
      (z : ZMod p) = x ∧ (z : ℝ) ≤ p * s ∧ (p : ℝ) * s ≤ z + n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [csum, mem_singleton] at hx
    exact ⟨0, hR0, 0, by simp [hx], by simp, by simp⟩
  | succ n ih =>
    intro x hx
    simp only [csum] at hx
    obtain ⟨x', hx', c, hc, rfl⟩ := mem_add.mp hx
    obtain ⟨sc, hsc, rfl⟩ := mem_image.mp hc
    obtain ⟨s', hs', z', hz', h1, h2⟩ := ih x' hx'
    refine ⟨s' + sc, hR n (add_mem_add hs' hsc), z' + ⌊(p : ℝ) * sc⌋, ?_, ?_, ?_⟩
    · rw [← hz', cell]; push_cast; ring
    · have := Int.floor_le ((p : ℝ) * sc); push_cast; linarith
    · have := Int.lt_floor_add_one ((p : ℝ) * sc); push_cast; linarith

/-- **Cover from a full cell sumset**: every target is within `n / p` (mod 1) of `R n`. -/
theorem cover_of_csum (p : ℕ) [NeZero p] (Ph R : ℕ → Finset ℝ) (hR0 : (0 : ℝ) ∈ R 0)
    (hR : ∀ i, R i + Ph i ⊆ R (i + 1)) (n : ℕ) (hn : 1 ≤ n)
    (hfull : csum (fun i => (Ph i).image (cell p)) n = univ) (y : ℝ) :
    ∃ s ∈ R n, ∃ k : ℤ, |s - y - k| ≤ n / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (NeZero.pos p)
  obtain ⟨s, hs, z, hz, h1, h2⟩ :=
    csum_recover p Ph R hR0 hR n (cell p y) (by rw [hfull]; exact mem_univ _)
  rw [cell, ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨s, hs, -k, ?_⟩
  have hk' : (z : ℝ) = ⌊(p : ℝ) * y⌋ - p * k := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hk; push_cast at this; linarith
  have f1 := Int.floor_le ((p : ℝ) * y)
  have f2 := Int.lt_floor_add_one ((p : ℝ) * y)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (p : ℝ) * (s - y - ((-k : ℤ) : ℝ)) = (p * s - z) - (p * y - ⌊(p : ℝ) * y⌋) := by
    push_cast; rw [hk']; ring
  have hab : |(p : ℝ) * (s - y - ((-k : ℤ) : ℝ))| ≤ n := by
    rw [e, abs_le]; constructor <;> linarith
  rw [le_div_iff₀ hp0]
  rw [abs_mul, abs_of_pos hp0] at hab
  linarith

/-! ### Part 3: labels, slots and the good packets -/

/-- Legal labels below `4^K`. -/
def labset (K : ℕ) : Finset ℕ := (range (4 ^ K)).filter fun a => ModGrid.Fib a

/-- Labels placed in the slots `m, …, m + j - 1` at spacing `G`. -/
def Lset (G K m : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => (Lset G K m j ×ˢ labset K).image fun x => x.1 + 2 ^ ((m + j) * G) * x.2

theorem zero_mem_Lset (G K m : ℕ) : ∀ j, 0 ∈ Lset G K m j
  | 0 => mem_singleton_self _
  | j + 1 => mem_image.mpr ⟨(0, 0), mem_product.mpr ⟨zero_mem_Lset G K m j,
      mem_filter.mpr ⟨mem_range.mpr (by positivity), by decide⟩⟩, by simp⟩

theorem Lset_legal {G K m : ℕ} (hKG : 2 * K + 1 ≤ G) :
    ∀ j, ∀ F ∈ Lset G K m j, ModGrid.Fib F ∧ 2 * F < 2 ^ ((m + j) * G)
  | 0 => by
    intro F hF
    simp only [Lset, mem_singleton] at hF
    subst hF; exact ⟨by decide, by positivity⟩
  | j + 1 => by
    intro F hF
    simp only [Lset, mem_image, mem_product] at hF
    obtain ⟨⟨F0, a⟩, ⟨hF0, ha⟩, rfl⟩ := hF
    dsimp only
    obtain ⟨hf0, hb0⟩ := Lset_legal hKG j F0 hF0
    obtain ⟨har, haf⟩ := mem_filter.mp ha
    have hab := mem_range.mp har
    have h4 : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
    constructor
    · rw [add_comm]
      rcases Nat.eq_zero_or_pos ((m + j) * G) with h0 | hpos
      · rw [h0] at hb0 ⊢
        have : F0 = 0 := by simp at hb0; omega
        subst this; simpa using haf
      · obtain ⟨jj, hjj⟩ : ∃ jj, (m + j) * G = jj + 1 := ⟨(m + j) * G - 1, by omega⟩
        rw [hjj] at hb0 ⊢
        exact SwitchGrid.concat hf0 haf (by rw [pow_succ] at hb0; omega)
    · have e1 : (m + (j + 1)) * G = (m + j) * G + G := by ring
      rw [e1, pow_add]
      have h5 : 2 * a + 1 ≤ 2 ^ G := by
        have : 2 ^ (2 * K + 1) ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) hKG
        rw [pow_succ] at this; omega
      have h6 := Nat.mul_le_mul_left (2 ^ ((m + j) * G)) h5
      have h7 : 2 ^ ((m + j) * G) * (2 * a + 1) = 2 * (2 ^ ((m + j) * G) * a) +
          2 ^ ((m + j) * G) := by ring
      omega

theorem Lset_add {G K : ℕ} (m j : ℕ) :
    ∀ j', ∀ F ∈ Lset G K m j, ∀ F' ∈ Lset G K (m + j) j', F + F' ∈ Lset G K m (j + j')
  | 0 => by
    intro F hF F' hF'
    simp only [Lset, mem_singleton] at hF'
    subst hF'; simpa using hF
  | j' + 1 => by
    intro F hF F' hF'
    simp only [Lset, mem_image, mem_product] at hF'
    obtain ⟨⟨F0, a⟩, ⟨hF0, ha⟩, rfl⟩ := hF'
    have ih := Lset_add m j j' F hF F0 hF0
    show F + (F0 + 2 ^ ((m + j + j') * G) * a) ∈ Lset G K m (j + j' + 1)
    simp only [Lset, mem_image, mem_product]
    exact ⟨(F + F0, a), ⟨ih, ha⟩, by rw [show m + (j + j') = m + j + j' by ring]; ring⟩

/-- Phases `F ξ` of the labels in slots `m, …, m + j - 1`. -/
noncomputable def Ph (G K : ℕ) (ξ : ℝ) (m j : ℕ) : Finset ℝ :=
  (Lset G K m j).image fun F : ℕ => (F : ℝ) * ξ

/-- Phases of a single slot `t`. -/
noncomputable def slotB (G K : ℕ) (ξ : ℝ) (t : ℕ) : Finset ℝ :=
  (labset K).image fun a => ((2 ^ (t * G) * a : ℕ) : ℝ) * ξ

theorem Ph_step (G K : ℕ) (ξ : ℝ) (m j : ℕ) :
    Ph G K ξ m j + slotB G K ξ (m + j) ⊆ Ph G K ξ m (j + 1) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨F + 2 ^ ((m + j) * G) * a, mem_image.mpr ⟨(F, a),
    mem_product.mpr ⟨hF, ha⟩, rfl⟩, ?_⟩
  push_cast; ring

/-- **Good packets.**  If the normalized rotations at the `13 J` batch positions are good, the
labels of thirteen packets of `J` slots reach every target within `13 / p`, `p` a prime with
`131 ≤ p ≤ Q` and `p ≤ 2^b < 2^(2^J)`. -/
theorem good_packets {σ : ℝ} {P N J G K Q p b : ℕ} (hQ : 0 < Q) {β : ℝ} (hβ : 0 < β)
    (hK : (Q : ℝ) * (1 / β + 1) ≤ 2 * mask K) (hKG : 2 * K + 1 ≤ G)
    (hgood : ∀ t < 13 * J, ∀ q : ℤ, 1 ≤ q → q ≤ Q → ∀ j : ℤ,
      β ≤ |q * ((P : ℝ) * (2 ^ (N + 1 + t * G) / σ)) - j|)
    (hp : p.Prime) (hpQ : p ≤ Q) (hp131 : 131 ≤ p) (hpb : p ≤ 2 ^ b) (hbJ : b < 2 ^ J)
    (y : ℝ) : ∃ F : ℕ, ModGrid.Fib F ∧ F < 2 ^ (13 * J * G) ∧ ∃ k : ℤ,
      |(P : ℝ) * ((2 ^ (N + 1) * F : ℕ) / σ) - y - k| ≤ 13 / p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  set ξ : ℝ := (P : ℝ) * (2 ^ (N + 1) / σ) with hξ
  have hx : ∀ t, (P : ℝ) * (2 ^ (N + 1 + t * G) / σ) = 2 ^ (t * G) * ξ := by
    intro t; rw [hξ, pow_add]; ring
  set η : ℝ := 1 / (2 * (Q + 1)) with hηdef
  have hη : 2 * p * η < 1 := by
    have hQ1 : (p : ℝ) < Q + 1 := by have : (p : ℝ) ≤ Q := by exact_mod_cast hpQ
                                     linarith
    rw [hηdef, mul_one_div, div_lt_one (by positivity)]; linarith
  -- every slot's difference set is η-dense
  have hdens : ∀ t < 13 * J, ∀ g : ZMod p, ∃ x ∈ slotB G K ξ t, ∃ x' ∈ slotB G K ξ t,
      ∃ k : ℤ, |x - x' - (g.val : ℝ) / p - k| ≤ η := by
    intro t ht g
    obtain ⟨d, k, h1, h2⟩ := GoodBatch.approx_good (2 ^ (t * G) * ξ) Q hQ hβ (by
      intro q hq hqQ j; have := hgood t ht q hq hqQ j; rwa [hx] at this) ((g.val : ℝ) / p)
    have hb : |d| ≤ 2 * (mask K : ℤ) := by
      have : ((|d| : ℤ) : ℝ) ≤ 2 * (mask K : ℝ) := by rw [Int.cast_abs]; linarith
      exact_mod_cast this
    obtain ⟨a, a', ha, ha', hfa, hfa', hd⟩ := (difference_iff K d).mpr hb
    refine ⟨((2 ^ (t * G) * a : ℕ) : ℝ) * ξ,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr ha, hfa⟩),
      ((2 ^ (t * G) * a' : ℕ) : ℝ) * ξ,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr ha', hfa'⟩), k, ?_⟩
    have e : ((2 ^ (t * G) * a : ℕ) : ℝ) * ξ - ((2 ^ (t * G) * a' : ℕ) : ℝ) * ξ =
        (d : ℝ) * (2 ^ (t * G) * ξ) := by
      rw [← hd]; push_cast; ring
    rw [e]; exact h2
  -- each packet fills more than a twelfth of the cells
  set C : ℕ → Finset (ZMod p) := fun i => (Ph G K ξ (i * J) J).image (cell p) with hC
  have hCne : ∀ i, (C i).Nonempty := fun i =>
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (zero_mem_Lset G K (i * J) J))⟩
  have hCbig : ∀ i < 13, p < 12 * (C i).card := by
    intro i hi
    exact packet_cells p (fun j => Ph G K ξ (i * J) j) (fun j => slotB G K ξ (i * J + j)) hη
      (fun j hj g => hdens (i * J + j) (by nlinarith) g)
      ⟨_, mem_image_of_mem _ (zero_mem_Lset G K (i * J) 0)⟩
      (fun j => Ph_step G K ξ (i * J) j) hpb hbJ
  -- thirteen packets fill every cell
  have hsum : p + 12 ≤ ∑ i ∈ range 13, (C i).card := by
    have h1 : ∑ i ∈ range 13, (p + 1) ≤ ∑ i ∈ range 13, 12 * (C i).card :=
      sum_le_sum fun i hi => by have := hCbig i (mem_range.mp hi); omega
    rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h1
    omega
  have hfull : csum C 13 = univ := by
    have hle : (csum C 13).card ≤ p := by
      have := card_le_univ (csum C 13); rwa [ZMod.card] at this
    have hcard : (csum C 13).card = p := by
      rcases csum_card hp C hCne 13 with h | h
      · exact h
      · omega
    exact eq_univ_of_card _ (by rw [hcard, ZMod.card])
  -- recovery
  set R : ℕ → Finset ℝ := fun i => Ph G K ξ 0 (i * J) with hR
  have hR0 : (0 : ℝ) ∈ R 0 := mem_image.mpr ⟨0, by simpa using zero_mem_Lset G K 0 0, by simp⟩
  have hRstep : ∀ i, R i + Ph G K ξ (i * J) J ⊆ R (i + 1) := by
    intro i z hz
    obtain ⟨x, hx', w, hw, rfl⟩ := mem_add.mp hz
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hx'
    obtain ⟨F', hF', rfl⟩ := mem_image.mp hw
    have hF'' : F' ∈ Lset G K (0 + i * J) J := by rwa [zero_add]
    have hadd := Lset_add 0 (i * J) J F hF F' hF''
    rw [show i * J + J = (i + 1) * J by ring] at hadd
    exact mem_image.mpr ⟨F + F', hadd, by push_cast; ring⟩
  obtain ⟨s, hs, k, hk⟩ := cover_of_csum p (fun i => Ph G K ξ (i * J) J) R hR0 hRstep 13
    (by norm_num) hfull y
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hs
  obtain ⟨hFf, hFb⟩ := Lset_legal hKG (m := 0) (13 * J) F hF
  refine ⟨F, hFf, ?_, k, ?_⟩
  · rw [zero_add] at hFb
    have : 2 ^ (13 * J * G) ≤ 2 * 2 ^ (13 * J * G) := by omega
    omega
  · have e : (P : ℝ) * ((2 ^ (N + 1) * F : ℕ) / σ) = (F : ℝ) * ξ := by
      rw [hξ]; push_cast; ring
    rw [e]; push_cast at hk; exact hk

end NormalNumbers.SqrtTwoRoutes.CircleExpansion
