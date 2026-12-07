/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SUnitTree

/-!
# A `{2,3}`-grid lower bound along an encoded path of the two-block tree

Fix `p U U' Q j₀ : ℕ`, write `b = 2 ^ p`, and let `x g = SUnitTree.xpt p U U' Q j₀ g` be the point of
a path `g` of the two-block tree.  Let `E : (ℕ → Bool) → ℕ → Bool` be an encoding of free paths `f`
into tree paths whose prefix structure halves depth: `E f` and `E g` agree below `n` exactly when
`f` and `g` agree below `n / 2`.

**Scope.**  `exists_sunit_grid_lower_enc` proves: under the hypotheses of
`SUnitTree.exists_sunit_grid_lower` (`3 ≤ p`, `U < U'`, `U' + 2 ≤ 2 ^ p`, `0 < Q`,
`Q (b - 1) < 2 b (U' - U)`) and for every such encoding `E`, some free path `f` satisfies, for all
`a c : ℕ` and `P : ℤ`,
`1 / (8 · 64 ^ (2 p)) / (2^a 3^c (a + c + 2) ^ (8 p)) ≤ |x (E f) - P / (2^a 3^c)|`.
That is: a denominator-only lower bound on the grid `q = 2^a 3^c` for the point `x (E f)`, with
the explicit constant `C = 1 / (8 · 64 ^ (2 p))` and the explicit log-power `K = 8 p`.  It says
nothing about other denominators, about `p`-adic conditions on the numerator `P`, about
irrationality of `x (E f)`, or about membership in the set `Bad` of badly approximable numbers.

The proof is the counting argument of `SUnitTree`, run on the free paths.  Event `j` is the pair
`(a, c) = Nat.unpair j` with `q = 2^a 3^c` and `n = SUnitTree.nq p U U' Q q`; the radius is
`r = 1 / (8 q b^(2 l))` with `l = SUnitTree.ll a c`.  Two free paths within `r` of the grid and
agreeing below `n / 2` encode tree paths agreeing below `n`, hence (by `SUnitTree.sunit_sep` with
extra depth `2 l`) below `n + 2 l`, hence agree themselves below `n / 2 + l`.  So at most
`2 ^ (n / 2)` free prefixes of length `n / 2 + l` are spoiled, of weight at most `2 ^ (-l)`, and the
weights sum to at most `1 / 4` (`SUnitTree.sum_unpair_le`).

Weight: this is the counting core of a construction that combines a free-path condition (handled
elsewhere) with the `{2,3}` grid bound.  It says nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SUnitTreeEnc

open BlockTreeGeometry PathCounting SUnitTree Finset

/-- The exclusion radius `1 / (8 q b^(2 l))` for the event `(a, c)`. -/
noncomputable def rr2 (p a c : ℕ) : ℝ := 1 / (8 * qq a c * (2 ^ p) ^ (2 * ll a c))

/-- Free depth of the event `j` (pair `Nat.unpair j`). -/
noncomputable def dE (p U U' Q j : ℕ) : ℕ :=
  nq p U U' Q (qq (Nat.unpair j).1 (Nat.unpair j).2) / 2 + ll (Nat.unpair j).1 (Nat.unpair j).2

/-- Spoiled free prefixes of the event `j`. -/
noncomputable def SE (p U U' Q j₀ : ℕ) (E : (ℕ → Bool) → ℕ → Bool) (j : ℕ) :
    Finset (List Bool) :=
  spoil (dE p U U' Q j) fun f => ∃ P : ℤ,
    |xpt p U U' Q j₀ (E f) - P / qq (Nat.unpair j).1 (Nat.unpair j).2| <
      rr2 p (Nat.unpair j).1 (Nat.unpair j).2

variable {p U U' Q j₀ : ℕ}

lemma length_SE (E : (ℕ → Bool) → ℕ → Bool) (j : ℕ) :
    ∀ w ∈ SE p U U' Q j₀ E j, w.length = dE p U U' Q j :=
  fun _ hw => length_of_mem_spoil hw

lemma weight_SE (hp : 3 ≤ p) (hUU' : U < U') (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U))
    (E : (ℕ → Bool) → ℕ → Bool)
    (hE : ∀ f g n, (∀ k < n, E f k = E g k) ↔ ∀ k < n / 2, f k = g k) (j : ℕ) :
    ((SE p U U' Q j₀ E j).card : ℝ) / 2 ^ dE p U U' Q j ≤
      ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2) := by
  set a := (Nat.unpair j).1
  set c := (Nat.unpair j).2
  set n := nq p U U' Q (qq a c) with hn
  have hcard : (SE p U U' Q j₀ E j).card ≤ 2 ^ (n / 2) := by
    unfold SE dE
    refine card_spoil_le (Nat.le_add_right _ _) ?_
    rintro g₁ g₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ hpre
    have hEpre : ∀ k < n, E g₁ k = E g₂ k := (hE g₁ g₂ n).mpr hpre
    have hsep := sunit_sep hp hUU' hU' hQ hL0 (one_le_qq a c) (2 * ll a c) h₁ h₂ hEpre
    have hfree := (hE g₁ g₂ (n + 2 * ll a c)).mp hsep
    have e : (n + 2 * ll a c) / 2 = n / 2 + ll a c := by omega
    rw [e] at hfree
    exact hfree
  have hcardr : ((SE p U U' Q j₀ E j).card : ℝ) ≤ 2 ^ (n / 2) := by exact_mod_cast hcard
  have hd : dE p U U' Q j = n / 2 + ll a c := rfl
  rw [hd]
  calc ((SE p U U' Q j₀ E j).card : ℝ) / 2 ^ (n / 2 + ll a c)
      ≤ 2 ^ (n / 2) / 2 ^ (n / 2 + ll a c) := by gcongr
    _ = 1 / 2 ^ lam a * (1 / 2 ^ lam c) := by
        rw [ll, pow_add, pow_add]
        field_simp

lemma pow_two_ll_le (p a c : ℕ) :
    ((2 : ℝ) ^ p) ^ (2 * ll a c) ≤ 64 ^ (2 * p) * ((a + c + 2 : ℝ)) ^ (8 * p) := by
  have h := pow_ll_le p a c
  have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ p) ^ ll a c := by positivity
  calc ((2 : ℝ) ^ p) ^ (2 * ll a c) = (((2 : ℝ) ^ p) ^ ll a c) ^ 2 := by
        rw [mul_comm, pow_mul]
    _ ≤ (64 ^ p * ((a + c + 2 : ℝ)) ^ (4 * p)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 64 ^ (2 * p) * ((a + c + 2 : ℝ)) ^ (8 * p) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring_nf

/-- **A `{2,3}`-grid lower bound along an encoded path.**  For any encoding `E` whose prefix
structure halves depth, some free path `f` gives
`|x (E f) - P / (2^a 3^c)| ≥ (1 / (8 · 64^(2p))) / (2^a 3^c (a + c + 2)^(8p))` for all `a, c, P`. -/
theorem exists_sunit_grid_lower_enc {p U U' Q j₀ : ℕ} (hp : 3 ≤ p) (hUU' : U < U')
    (hU' : U' + 2 ≤ 2 ^ p) (hQ : 0 < Q)
    (hL0 : (Q : ℝ) * (2 ^ p - 1) < 2 * 2 ^ p * ((U' : ℝ) - U))
    (E : (ℕ → Bool) → ℕ → Bool)
    (hE : ∀ f g n, (∀ k < n, E f k = E g k) ↔ ∀ k < n / 2, f k = g k) :
    ∃ f : ℕ → Bool, ∀ a c : ℕ, ∀ P : ℤ,
      1 / (8 * 64 ^ (2 * p)) / (2 ^ a * 3 ^ c * ((a : ℝ) + c + 2) ^ (8 * p)) ≤
        |SUnitTree.xpt p U U' Q j₀ (E f) - P / (2 ^ a * 3 ^ c)| := by
  have hsum : ∀ I, ∑ i ∈ range I, ((SE p U U' Q j₀ E i).card : ℝ) / 2 ^ dE p U U' Q i < 1 := by
    intro I
    calc ∑ i ∈ range I, ((SE p U U' Q j₀ E i).card : ℝ) / 2 ^ dE p U U' Q i
        ≤ ∑ j ∈ range I,
            ((1 : ℝ) / 2 ^ lam (Nat.unpair j).1) * (1 / 2 ^ lam (Nat.unpair j).2) :=
          sum_le_sum fun j _ => weight_SE hp hUU' hU' hQ hL0 E hE j
      _ ≤ 1 / 4 := sum_unpair_le I
      _ < 1 := by norm_num
  obtain ⟨f, hf⟩ := exists_path_avoiding (dE p U U' Q) (SE p U U' Q j₀ E) (length_SE E) hsum
  refine ⟨f, fun a c P => ?_⟩
  by_contra hlt
  push Not at hlt
  have h := hf (Nat.pair a c)
  apply h
  unfold SE
  apply pre_mem_spoil
  refine ⟨P, ?_⟩
  simp only [Nat.unpair_pair]
  refine lt_of_lt_of_le hlt ?_
  have hq := one_le_qq a c
  have hbl := pow_two_ll_le p a c
  unfold rr2
  unfold qq at hq ⊢
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  have hq0 : (0 : ℝ) < 2 ^ a * 3 ^ c := by positivity
  calc 8 * (2 ^ a * 3 ^ c) * ((2 : ℝ) ^ p) ^ (2 * ll a c)
      ≤ 8 * (2 ^ a * 3 ^ c) * (64 ^ (2 * p) * ((a + c + 2 : ℝ)) ^ (8 * p)) := by gcongr
    _ = 8 * 64 ^ (2 * p) * (2 ^ a * 3 ^ c * ((a : ℝ) + c + 2) ^ (8 * p)) := by ring

end NormalNumbers.SqrtTwoRoutes.SUnitTreeEnc
