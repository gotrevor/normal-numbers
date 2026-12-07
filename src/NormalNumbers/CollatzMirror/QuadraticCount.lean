/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DiskTaylor

/-!
# Root counts at a non-degenerate critical point (lane G, lap 31)

Expand an integer polynomial at an (approximate) critical point `s₀`:

    F(s) = V + λ x + 3^α u x² + 3^{α+1} x³ G(s),   x = s − s₀,   3 ∤ u,   3^L ∣ λ.

`V` is the critical value.  Modulo `3^L` the roots of `F` are controlled by the valuation of `V`
alone:

* `three_pow_dvd_of_root` (depth induction): if `3^N` divides `V`, `λ` and `F(s)`, then
  `3^{i+1} ∣ x` whenever `α + 2i + 1 ≤ N`.
* `card_roots_le_of_critical` (**visible critical value**): if `v_3(V) = K = α + 2m < L`, the roots
  `s < 3^M` of `F` mod `3^L` lie in two classes mod `3^{L−K+m}` (the two square roots), so there are
  at most `2·3^{M−(L−K+m)}`; per unit of disk measure, `3^L·P(root) ≤ 2·3^{(K+α)/2}`.
* `card_roots_le_of_critical_deep` (**invisible critical value**): if `3^L ∣ V`, all roots lie in
  one class mod `3^j` for `α + 2j ≥ L + 1`... precisely `j` with `α + 2j ≤ L + 1`, so
  `3^L·P(root) ≤ 3^{L−j}`.
* `no_root_of_critical`: if `v_3(V) = K < L` and `K − α` is not an even natural number, `F` has no
  root mod `3^L`.

These are the per-pair inputs of the quadratic stratum of the degenerate gaps: for `3 ∣ e` with
`v_3(e) = 1`, a word pair whose disk polynomial has Weierstrass degree `2` (Newton height `5`) has
exactly this shape at its critical point, with `α = 5`, and the probe
(`experiments/collatz_mirror/sibling_l2/crit.py`, 300 pairs) matches the contribution
`2·3^{(K+5)/2}` (zero when `K` is even or `−V` is a non-square) exactly.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

section Critical

variable {F G : ℤ[X]} {V lam u s₀ : ℤ} {α : ℕ}

/-- The local form of `F` at `s₀`. -/
def LocalQuad (F : ℤ[X]) (V lam u s₀ : ℤ) (α : ℕ) (G : ℤ[X]) : Prop :=
  ∀ s : ℤ, F.eval s = V + lam * (s - s₀) + 3 ^ α * u * (s - s₀) ^ 2 +
    3 ^ (α + 1) * ((s - s₀) ^ 3 * G.eval s)

theorem three_not_dvd_unit_add {u t : ℤ} (hu : ¬ (3 : ℤ) ∣ u) : ¬ (3 : ℤ) ∣ u + 3 * t := by
  intro h; exact hu ((dvd_add_left (dvd_mul_right 3 t)).1 h)

/-- One step of the depth induction. -/
theorem three_pow_succ_dvd_of_root (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u) {N : ℕ}
    (hV : (3 : ℤ) ^ N ∣ V) (hl : (3 : ℤ) ^ N ∣ lam) {s : ℤ} (hs : (3 : ℤ) ^ N ∣ F.eval s)
    (i : ℕ) (hi : α + 2 * i + 1 ≤ N) (hx : (3 : ℤ) ^ i ∣ s - s₀) : (3 : ℤ) ^ (i + 1) ∣ s - s₀ := by
  obtain ⟨y, hy⟩ := hx
  have hrest : (3 : ℤ) ^ N ∣ 3 ^ (α + 2 * i) * (y ^ 2 * (u + 3 * ((s - s₀) * G.eval s))) := by
    have : 3 ^ (α + 2 * i) * (y ^ 2 * (u + 3 * ((s - s₀) * G.eval s))) =
        F.eval s - V - lam * (s - s₀) := by
      rw [hF s]
      have hx2 : (s - s₀) ^ 2 = 3 ^ (2 * i) * y ^ 2 := by rw [hy]; ring
      calc _ = 3 ^ α * (3 ^ (2 * i) * y ^ 2) * (u + 3 * ((s - s₀) * G.eval s)) := by
            ring
        _ = 3 ^ α * (s - s₀) ^ 2 * (u + 3 * ((s - s₀) * G.eval s)) := by rw [hx2]
        _ = _ := by ring
    rw [this]; exact dvd_sub (dvd_sub hs hV) (dvd_mul_of_dvd_left hl _)
  have h1 : (3 : ℤ) ^ (α + 2 * i + 1) ∣
      3 ^ (α + 2 * i) * (y ^ 2 * (u + 3 * ((s - s₀) * G.eval s))) :=
    dvd_trans (pow_dvd_pow 3 hi) hrest
  rw [pow_succ (3 : ℤ) (α + 2 * i)] at h1
  have h2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (α + 2 * i) ≠ 0)).1 h1
  rcases (Int.prime_three.dvd_mul).1 h2 with h | h
  · obtain ⟨z, hz⟩ := Int.prime_three.dvd_of_dvd_pow h
    exact ⟨z, by rw [hy, hz]; ring⟩
  · exact absurd h (three_not_dvd_unit_add hu)

/-- **Depth induction.**  If `3^N` divides `V`, `λ` and `F(s)`, then `3^{i+1} ∣ s − s₀` whenever
`α + 2i + 1 ≤ N`. -/
theorem three_pow_dvd_of_root (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u) {N : ℕ}
    (hV : (3 : ℤ) ^ N ∣ V) (hl : (3 : ℤ) ^ N ∣ lam) {s : ℤ} (hs : (3 : ℤ) ^ N ∣ F.eval s) :
    ∀ i : ℕ, α + 2 * i + 1 ≤ N → (3 : ℤ) ^ (i + 1) ∣ s - s₀ := by
  intro i
  induction i with
  | zero => intro h0; exact three_pow_succ_dvd_of_root hF hu hV hl hs 0 h0 (by simp)
  | succ i ih =>
      intro hi
      exact three_pow_succ_dvd_of_root hF hu hV hl hs (i + 1) hi (ih (by omega))

/-- Two roots whose offsets `x₁, x₂` are divisible by `3^m` with `x₁ + x₂` not divisible by
`3^{m+1}` are congruent mod `3^{L−α−m}`. -/
theorem dvd_sub_of_critical_roots (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u)
    {L m : ℕ} (hαm : α + m < L) (hl : (3 : ℤ) ^ L ∣ lam) {s₁ s₂ : ℤ}
    (h1 : (3 : ℤ) ^ L ∣ F.eval s₁) (h2 : (3 : ℤ) ^ L ∣ F.eval s₂)
    (hx1 : (3 : ℤ) ^ m ∣ s₁ - s₀) (hx2 : (3 : ℤ) ^ m ∣ s₂ - s₀)
    (hsum : ¬ (3 : ℤ) ^ (m + 1) ∣ (s₁ - s₀) + (s₂ - s₀)) :
    (3 : ℤ) ^ (L - α - m) ∣ s₁ - s₂ := by
  obtain ⟨y₁, hy₁⟩ := hx1
  obtain ⟨y₂, hy₂⟩ := hx2
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub s₁ s₂ G
  obtain ⟨l', hl'⟩ : (3 : ℤ) ^ (α + m + 1) ∣ lam := dvd_trans (pow_dvd_pow 3 (by omega)) hl
  have hys : ¬ (3 : ℤ) ∣ y₁ + y₂ := by
    intro ⟨t, ht⟩; apply hsum
    exact ⟨t, by rw [hy₁, hy₂]; linear_combination (3 : ℤ) ^ m * ht⟩
  set W : ℤ := 3 * l' + u * (y₁ + y₂) + 3 * (3 ^ m * ((y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) * G.eval s₁) +
    3 ^ (2 * m) * (y₂ ^ 3 * q)) with hW
  have hW3 : ¬ (3 : ℤ) ∣ W := by
    intro hd
    have : (3 : ℤ) ∣ u * (y₁ + y₂) := by
      have e1 : u * (y₁ + y₂) = W - 3 * l' - 3 * (3 ^ m * ((y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) *
          G.eval s₁) + 3 ^ (2 * m) * (y₂ ^ 3 * q)) := by rw [hW]; ring
      rw [e1]
      exact dvd_sub (dvd_sub hd (dvd_mul_right _ _)) (dvd_mul_right _ _)
    rcases (Int.prime_three.dvd_mul).1 this with h | h
    · exact hu h
    · exact hys h
  have hs12 : s₁ - s₂ = 3 ^ m * (y₁ - y₂) := by linear_combination hy₁ - hy₂
  have hdiff : F.eval s₁ - F.eval s₂ = 3 ^ (α + m) * ((s₁ - s₂) * W) := by
    rw [hF s₁, hF s₂, hW, hl']
    have hq' : G.eval s₁ - G.eval s₂ = 3 ^ m * (y₁ - y₂) * q := by rw [hq, hs12]
    have hG2 : G.eval s₂ = G.eval s₁ - 3 ^ m * (y₁ - y₂) * q := by linear_combination -hq'
    rw [hG2, hy₁, hy₂, hs12]
    ring
  have hL : (3 : ℤ) ^ L = 3 ^ (α + m) * 3 ^ (L - α - m) := by
    rw [← pow_add]; congr 1; omega
  have hD : (3 : ℤ) ^ (α + m) * 3 ^ (L - α - m) ∣ 3 ^ (α + m) * ((s₁ - s₂) * W) := by
    rw [← hL, ← hdiff]; exact dvd_sub h1 h2
  have hD2 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (α + m) ≠ 0)).1 hD
  have hcop : IsCoprime ((3 : ℤ) ^ (L - α - m)) W :=
    ((Int.prime_three.coprime_iff_not_dvd).2 hW3).pow_left
  exact hcop.dvd_of_dvd_mul_right hD2

/-- A root forces the exact offset valuation `m` when `v_3(V) = α + 2m < L`. -/
theorem not_dvd_succ_of_critical_root (hF : LocalQuad F V lam u s₀ α G) {L m : ℕ}
    (hKL : α + 2 * m < L) (hV' : ¬ (3 : ℤ) ^ (α + 2 * m + 1) ∣ V) (hl : (3 : ℤ) ^ L ∣ lam) {s : ℤ}
    (hs : (3 : ℤ) ^ L ∣ F.eval s) : ¬ (3 : ℤ) ^ (m + 1) ∣ s - s₀ := by
  intro ⟨z, hz⟩
  apply hV'
  have hK1 : (3 : ℤ) ^ (α + 2 * m + 1) ∣ 3 ^ L := pow_dvd_pow 3 (by omega)
  have e : V = F.eval s - lam * (s - s₀) - 3 ^ (α + 2 * m + 1) *
      (3 * u * z ^ 2 + 3 ^ (m + 3) * (z ^ 3 * G.eval s)) := by
    rw [hF s, hz]; ring
  rw [e]
  exact dvd_sub (dvd_sub (dvd_trans hK1 hs) (dvd_mul_of_dvd_left (dvd_trans hK1 hl) _))
    (dvd_mul_right _ _)

/-- **Root count at a critical point with visible critical value.**  If `v_3(V) = K = α + 2m < L`
and `3^L ∣ λ`, then at most `2·3^{M−(L−K+m)}` parameters `s < 3^M` are roots of `F` mod `3^L`. -/
@[blueprint (title := "Root count at a non-degenerate critical point: critical value of valuation K = alpha + 2m < L gives at most 2·3^(M-(L-K+m)) roots mod 3^L")]
theorem card_roots_le_of_critical (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u)
    {L m : ℕ} (hKL : α + 2 * m < L) (hV : (3 : ℤ) ^ (α + 2 * m) ∣ V)
    (hV' : ¬ (3 : ℤ) ^ (α + 2 * m + 1) ∣ V) (hl : (3 : ℤ) ^ L ∣ lam) (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤
      2 * 3 ^ (M - (L - α - m)) := by
  set S := (range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ)) with hSdef
  -- every root has offset divisible by `3^m`, not by `3^{m+1}`
  have hroot : ∀ s ∈ S, (3 : ℤ) ^ m ∣ (s : ℤ) - s₀ ∧ ¬ (3 : ℤ) ^ (m + 1) ∣ (s : ℤ) - s₀ := by
    intro s hs
    have hs' := (mem_filter.1 hs).2
    refine ⟨?_, not_dvd_succ_of_critical_root hF hKL hV' hl hs'⟩
    rcases m with _ | m
    · simp
    · exact three_pow_dvd_of_root hF hu (N := α + 2 * (m + 1)) hV
        (dvd_trans (pow_dvd_pow 3 hKL.le) hl) (dvd_trans (pow_dvd_pow 3 hKL.le) hs') m (by omega)
  -- the two classes
  set S₁ := S.filter (fun s : ℕ => ((s : ℤ) - s₀) % 3 ^ (m + 1) = 3 ^ m)
  set S₂ := S.filter (fun s : ℕ => ¬ (((s : ℤ) - s₀) % 3 ^ (m + 1) = 3 ^ m))
  have hsplit : S.card = S₁.card + S₂.card := (card_filter_add_card_filter_not _).symm
  have hpos : (0 : ℤ) < 3 ^ (m + 1) := by positivity
  -- residue of a root offset
  have hres : ∀ s ∈ S, ((s : ℤ) - s₀) % 3 ^ (m + 1) = 3 ^ m ∨
      ((s : ℤ) - s₀) % 3 ^ (m + 1) = 2 * 3 ^ m := by
    intro s hs
    obtain ⟨⟨y, hy⟩, hn⟩ := hroot s hs
    have hy3 : ¬ (3 : ℤ) ∣ y := by
      intro ⟨t, ht⟩; exact hn ⟨t, by rw [hy, ht]; ring⟩
    have hm : ((s : ℤ) - s₀) % 3 ^ (m + 1) = 3 ^ m * (y % 3) := by
      rw [hy, pow_succ, Int.mul_emod_mul_of_pos (a := (3 : ℤ) ^ m) _ _ (by positivity)]
    have : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases this with h | h
    · left; rw [hm, h, mul_one]
    · right; rw [hm, h, mul_comm]
  have hclass : ∀ T ⊆ S, (∀ s ∈ T, ∀ s' ∈ T, ¬ (3 : ℤ) ^ (m + 1) ∣ ((s : ℤ) - s₀) + ((s' : ℤ) - s₀)) →
      T.card ≤ 3 ^ (M - (L - α - m)) := by
    intro T hT hsum
    refine card_le_of_modEq_pow (hT.trans (filter_subset _ _)) ?_
    intro s hs s' hs'
    have hd := dvd_sub_of_critical_roots hF hu (by omega) hl
      (mem_filter.1 (hT hs)).2 (mem_filter.1 (hT hs')).2
      (hroot s (hT hs)).1 (hroot s' (hT hs')).1 (hsum s hs s' hs')
    have : s ≡ s' [MOD 3 ^ (L - α - m)] := by
      rw [Nat.modEq_iff_dvd]; push_cast; rw [← neg_sub]; exact dvd_neg.2 hd
    exact this
  have hsum_of : ∀ a b : ℤ, a % 3 ^ (m + 1) = b % 3 ^ (m + 1) →
      (a % 3 ^ (m + 1) = 3 ^ m ∨ a % 3 ^ (m + 1) = 2 * 3 ^ m) → ¬ (3 : ℤ) ^ (m + 1) ∣ a + b := by
    intro a b hab ha hd
    have h0 : (a + b) % 3 ^ (m + 1) = 0 := Int.emod_eq_zero_of_dvd hd
    rw [Int.add_emod, ← hab] at h0
    have h3m : (0 : ℤ) < 3 ^ m := by positivity
    have hp : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by ring
    rcases ha with h | h <;> rw [h] at h0
    · rw [show (3 : ℤ) ^ m + 3 ^ m = 2 * 3 ^ m by ring, Int.emod_eq_of_lt (a := 2 * 3 ^ m)
        (b := 3 ^ (m + 1)) (by positivity) (by rw [hp]; linarith)] at h0
      linarith
    · rw [show (2 : ℤ) * 3 ^ m + 2 * 3 ^ m = 3 ^ m + 3 ^ (m + 1) * 1 by rw [hp]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (a := 3 ^ m) (b := 3 ^ (m + 1)) h3m.le
          (by rw [hp]; linarith)] at h0
      linarith
  have hc1 : S₁.card ≤ 3 ^ (M - (L - α - m)) := by
    refine hclass S₁ (filter_subset _ _) fun s hs s' hs' => ?_
    have e1 := (mem_filter.1 hs).2; have e2 := (mem_filter.1 hs').2
    exact hsum_of _ _ (e1.trans e2.symm) (Or.inl e1)
  have hc2 : S₂.card ≤ 3 ^ (M - (L - α - m)) := by
    refine hclass S₂ (filter_subset _ _) fun s hs s' hs' => ?_
    have e1 := (mem_filter.1 hs).2; have e2 := (mem_filter.1 hs').2
    have r1 := (hres s (filter_subset _ _ hs)).resolve_left e1
    have r2 := (hres s' (filter_subset _ _ hs')).resolve_left e2
    exact hsum_of _ _ (r1.trans r2.symm) (Or.inr r1)
  rw [hsplit, two_mul]; exact Nat.add_le_add hc1 hc2

/-- **Root count at a critical point with invisible critical value.**  If `3^L ∣ V` and `3^L ∣ λ`,
then for every `j ≥ 1` with `α + 2j ≤ L + 1` the roots mod `3^L` lie in one class mod `3^j`: at
most `3^{M−j}` of them. -/
theorem card_roots_le_of_critical_deep (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u)
    {L j : ℕ} (hj : 1 ≤ j) (hjL : α + 2 * j ≤ L + 1) (hV : (3 : ℤ) ^ L ∣ V)
    (hl : (3 : ℤ) ^ L ∣ lam) (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card ≤ 3 ^ (M - j) := by
  refine card_le_of_modEq_pow (filter_subset _ _) ?_
  intro s hs s' hs'
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := three_pow_dvd_of_root hF hu hV hl (mem_filter.1 hs).2 i (by omega)
  have h2 := three_pow_dvd_of_root hF hu hV hl (mem_filter.1 hs').2 i (by omega)
  have : s ≡ s' [MOD 3 ^ (i + 1)] := by
    rw [Nat.modEq_iff_dvd]; push_cast
    have := dvd_sub h2 h1
    rwa [show ((s' : ℤ) - s₀) - ((s : ℤ) - s₀) = (s' : ℤ) - s by ring] at this
  exact this

end Critical

end NormalNumbers.CollatzMirror.Sibling
