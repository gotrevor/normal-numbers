/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TriplePinCert

/-!
# The family floor of the E-program

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5, E7).

Let `x` be a member of the dyadic square-root family, `(x + 1)² = 2 + N/2^k`, `x` irrational.
Then `x² + c·x = 1 + (c − 2)·x + N/2^k`, so every affine image of `x²` is digit-linked to `x`
beyond position `k`:

* `family_plain`: digit `i` of `x² + (2 + 2^j)x` is digit `i + j` of `x`;
* `family_compl`: digit `i` of `x² + (2 − 2^j)x` is `1 −` digit `i + j` of `x`.

So an eventually `11`-free family member satisfies every pattern constraint the E-program derives
from `T = √2 − 1` (`family_floor`), and every E7 node implies the E5 endpoint
(`multiImageRigid_E5`, `twoImageRigid_E5`, `tripleRigid_E5`).  With `TriplePinCert.triple_family`
the optimal triple is *equivalent* to it on irrationals (`tripleRigid_irrational_iff_E5`).

Weight: structural.  The floor of every relaxation built from pattern classes of affine images of
`x²` is the statement "every `√D − 1`, `D ∈ 2 + ℤ[1/2]`, has `11` infinitely often", and the optimal
triple attains it.  No progress on `√2` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.FamilyFloor

open NormalNumbers MultiImageRigidity TriplePin

/-- Late digits of a fractional part ignore a dyadic shift. -/
theorem dg_add_dyadic (w : ℝ) (m : ℤ) {k i : ℕ} (hki : k ≤ i) :
    dg (w + m / 2 ^ k) i = dg w i := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  set m' : ℤ := m - 2 ^ k * (⌊w + m / 2 ^ k⌋ - ⌊w⌋)
  have he : Int.fract (w + m / 2 ^ k) = Int.fract w + m' / 2 ^ k := by
    simp only [m', Int.fract]
    push_cast
    field_simp
    ring
  unfold dg
  rw [he]
  exact CofiniteLink.digitOf_add_dyadic hki (Int.fract_nonneg w) (he ▸ Int.fract_nonneg _)

/-- Digits of `fract (2^j x)` are the digits of `x` shifted by `j`. -/
theorem dg_two_pow_mul (x : ℝ) (j i : ℕ) : dg (2 ^ j * x) i = dg x (i + j) := by
  have hf : Int.fract (2 ^ j * x) = Int.fract (Int.fract x * 2 ^ j) := by
    rw [show 2 ^ j * x = Int.fract x * 2 ^ j + ((⌊x⌋ * 2 ^ j : ℤ) : ℝ) by
      rw [Int.fract]; push_cast; ring, Int.fract_add_intCast]
  unfold dg
  rw [hf, CofiniteLink.digitOf_fract_shift (Int.fract_nonneg x) j i, add_comm]

theorem family_sq {x : ℝ} {N : ℤ} {k : ℕ} (hf : (x + 1) ^ 2 = 2 + N / 2 ^ k) (c : ℝ) :
    x ^ 2 + c * x = 1 + (c - 2) * x + N / 2 ^ k := by
  linarith [show (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 by ring]

/-- **Plain link** for a family member. -/
theorem family_plain {x : ℝ} {N : ℤ} {k : ℕ} (hf : (x + 1) ^ 2 = 2 + N / 2 ^ k) (j : ℕ)
    {i : ℕ} (hi : k ≤ i) : dg (x ^ 2 + (2 + 2 ^ j) * x) i = dg x (i + j) := by
  rw [family_sq hf, show 1 + (2 + 2 ^ j - 2) * x = 2 ^ j * x + ((1 : ℤ) : ℝ) by push_cast; ring,
    dg_add_dyadic _ _ hi]
  unfold dg
  rw [Int.fract_add_intCast]
  exact dg_two_pow_mul x j i

/-- **Complemented link** for an irrational family member. -/
theorem family_compl {x : ℝ} {N : ℤ} {k : ℕ} (hx : Irrational x)
    (hf : (x + 1) ^ 2 = 2 + N / 2 ^ k) (j : ℕ) {i : ℕ} (hi : k ≤ i) :
    dg (x ^ 2 + (2 - 2 ^ j) * x) i = 1 - dg x (i + j) := by
  set t := Int.fract (2 ^ j * x) with ht
  have hirr : Irrational t := by
    have : t = 2 ^ j * x - (⌊2 ^ j * x⌋ : ℤ) := rfl
    rw [this]
    apply Irrational.sub_intCast
    have := hx.intCast_mul (m := 2 ^ j) (by positivity)
    exact_mod_cast this
  have ht0 : 0 < t := by
    rcases (Int.fract_nonneg (2 ^ j * x)).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨0, by rw [ht, ← h]; simp⟩ hirr
  have ht1 : t < 1 := Int.fract_lt_one _
  rw [family_sq hf, dg_add_dyadic _ _ hi]
  have hfr : Int.fract (1 + (2 - 2 ^ j - 2) * x) = 1 - t := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, -⌊2 ^ j * x⌋, ?_⟩
    rw [ht, Int.fract]
    push_cast
    ring
  unfold dg
  rw [hfr, PlasticRigidity.digitOf_one_sub hirr ht0 ht1]
  exact congrArg (1 - ·) (dg_two_pow_mul x j i)

/-- An eventual plain link preserves eventual `11`-avoidance. -/
theorem avoids11_of_eventual_link {x y : ℝ} {j k : ℕ} (hl : ∀ i, k ≤ i → dg y i = dg x (i + j))
    (hx : Avoids11 x) : Avoids11 y := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨M + k, fun n hn h => hM (n + j) (by omega) ?_⟩
  rw [occursAt_pair_iff] at h ⊢
  rw [← hl n (by omega), show n + j + 1 = n + 1 + j by ring, ← hl (n + 1) (by omega)]
  exact h

/-- An eventual complemented link turns eventual `11`-avoidance into `00`-avoidance. -/
theorem avoids00_of_eventual_compl {x y : ℝ} {j k : ℕ}
    (hl : ∀ i, k ≤ i → dg y i = 1 - dg x (i + j)) (hx : Avoids11 x) : Avoids00 y := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨M + k, fun n hn h => hM (n + j) (by omega) ?_⟩
  rw [occursAt_pair_iff] at h ⊢
  have a := hl n (by omega)
  have b := hl (n + 1) (by omega)
  have := dg_le x (n + j)
  have := dg_le x (n + 1 + j)
  rw [show n + j + 1 = n + 1 + j by ring]
  omega

/-- **The family floor**: an irrational, eventually `11`-free member of the dyadic square-root
family satisfies all four E7 image constraints. -/
theorem family_floor {x : ℝ} {N : ℤ} {k : ℕ} (hx : Irrational x)
    (hf : (x + 1) ^ 2 = 2 + N / 2 ^ k) (h1 : Avoids11 x) :
    Avoids00 (x ^ 2) ∧ Avoids00 (x ^ 2 - 2 * x) ∧ Avoids11 (x ^ 2 + 4 * x) ∧
      Avoids11 (x ^ 2 + 6 * x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine avoids00_of_eventual_compl (j := 1) (k := k) (fun i hi => ?_) h1
    have := family_compl hx hf 1 hi
    rwa [show x ^ 2 + (2 - 2 ^ 1) * x = x ^ 2 by ring] at this
  · refine avoids00_of_eventual_compl (j := 2) (k := k) (fun i hi => ?_) h1
    have := family_compl hx hf 2 hi
    rwa [show x ^ 2 + (2 - 2 ^ 2) * x = x ^ 2 - 2 * x by ring] at this
  · refine avoids11_of_eventual_link (j := 1) (k := k) (fun i hi => ?_) h1
    have := family_plain hf 1 hi
    rwa [show x ^ 2 + (2 + 2 ^ 1) * x = x ^ 2 + 4 * x by ring] at this
  · refine avoids11_of_eventual_link (j := 2) (k := k) (fun i hi => ?_) h1
    have := family_plain hf 2 hi
    rwa [show x ^ 2 + (2 + 2 ^ 2) * x = x ^ 2 + 6 * x by ring] at this

/-- The E5 endpoint, unpacked: an irrational eventually `11`-free family member. -/
theorem e5_witness (h : IntermittentLink.IntermittentSibling (fun _ => False)) :
    ∃ x : ℝ, Irrational x ∧ (∃ (N : ℤ) (k : ℕ), (x + 1) ^ 2 = 2 + N / 2 ^ k) ∧ Avoids11 x := by
  obtain ⟨x, hx, hd, h1, -⟩ := CofiniteLink.intermittentSibling_none_iff.1 h
  exact ⟨x, hx, hd, h1⟩

theorem multiImageRigid_E5 (h : MultiImageRigid) :
    ¬ IntermittentLink.IntermittentSibling (fun _ => False) := fun hs => by
  obtain ⟨x, hx, ⟨N, k, hf⟩, h1⟩ := e5_witness hs
  obtain ⟨a, b, c, -⟩ := family_floor hx hf h1
  exact h x h1 a c b

theorem twoImageRigid_E5 (h : TwoImageRigid) :
    ¬ IntermittentLink.IntermittentSibling (fun _ => False) := fun hs => by
  obtain ⟨x, hx, ⟨N, k, hf⟩, h1⟩ := e5_witness hs
  obtain ⟨a, -, -, d⟩ := family_floor hx hf h1
  exact h x h1 a d

theorem tripleRigid_E5 (h : TripleRigid) :
    ¬ IntermittentLink.IntermittentSibling (fun _ => False) := fun hs => by
  obtain ⟨x, hx, ⟨N, k, hf⟩, h1⟩ := e5_witness hs
  obtain ⟨a, b, -, d⟩ := family_floor hx hf h1
  exact h x h1 a b d

/-- **The optimal triple is exactly the E5 endpoint** (on irrationals). -/
theorem tripleRigid_irrational_iff_E5 :
    (∀ x : ℝ, Irrational x → Avoids11 x → Avoids00 (x ^ 2) → Avoids00 (x ^ 2 - 2 * x) →
      ¬ Avoids11 (x ^ 2 + 6 * x)) ↔
      ¬ IntermittentLink.IntermittentSibling (fun _ => False) := by
  constructor
  · intro h hs
    obtain ⟨x, hx, ⟨N, k, hf⟩, h1⟩ := e5_witness hs
    obtain ⟨a, b, -, d⟩ := family_floor hx hf h1
    exact h x hx h1 a b d
  · exact fun h x hx => tripleRigid_irrational_of_E5 h x hx

end NormalNumbers.SqrtTwoRoutes.FamilyFloor
