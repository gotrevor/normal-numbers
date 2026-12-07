/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpDyadic

/-!
# Dyadic roots of `e`: word frequencies on contiguous digit windows

Read `../../../MAZE.md` (row "Dyadic roots of e: word frequencies on contiguous digit windows").

**POSITIVE (family statement)** (`exp_words_window`): for every binary word `w` and `ε > 0` there
are `H`, a cycle length `M` and `c₀` such that for **every** `L` and `K ≥ 1` with `c₀ + K M ≤ L`,
`w` has frequency within `ε` of `2^-|w|` among the `K M` consecutive starting positions after
`3^H L + s`.  With `K = ⌊(L - c₀)/M⌋` the window covers all but `c₀ + M` digits of
`[3^H L, (3^H + 1) L)`.  Not normality of any fixed number, not a prefix frequency, and nothing
for `e` itself.

* `exp_words_count`: along one offset progression `3^H L + s + u + 2 nE t`, `t < G`, the count
  `k` satisfies `G ≤ 2^|w| (k + 3)` and `2^|w| k ≤ G + 4 · 2^|w|`.
* `exp_words_block`: `K E` such progressions (`E = 2 nE`, offsets `u + k E G`) tile the window
  `[3^H L + s, 3^H L + s + K E G)`; the error stays uniform when `2 G 2^(s + K E G) ≤ 2^L`.

Mechanism: `shadow_offset` reads the digits at offset `u` as `2^u 4^(nE t) P / F`, and `2^u P` is
still a `3`-adic unit, so `grid_exp` gives, for each grid index `i < G`, a sample `τ i < G` with
residue `r₀ + i d`.  Distinct `i` give distinct residues, so `τ` is a bijection of `range G`.  At
`τ i` the orbit point is `fract U` with `U ∈ [i/G, (i+2)/G)` (`orbit_window`).  Counting grid
indices in a cylinder (`window_lower`, `window_upper`) gives both bounds; the one extra index on
top is the wrap-around `U ≥ 1`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpDyadic

open Finset

/-! ## Counting grid points in a window -/

/-- Indices `i < N` whose cell `[i p, (i+2) p]` fits in `[A, B]`: at least `(B - A)/p - 3`. -/
theorem window_lower (N p A B : ℕ) (hp : 0 < p) (hBN : B ≤ N * p) :
    B ≤ A + p * (((range N).filter fun i => A ≤ i * p ∧ (i + 2) * p ≤ B).card + 3) := by
  set lo := (A + p - 1) / p
  set hi := B / p
  have hsub : Ico lo (hi - 1) ⊆ (range N).filter fun i => A ≤ i * p ∧ (i + 2) * p ≤ B := by
    intro i hi'
    rw [mem_Ico] at hi'
    have hhiN : hi ≤ N := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hBN)
    have hlo : A ≤ lo * p := by
      have := Nat.lt_div_mul_add (a := A + p - 1) hp
      change A + p - 1 < lo * p + p at this
      omega
    have hhi : hi * p ≤ B := Nat.div_mul_le_self B p
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_, ?_⟩
    · exact hlo.trans (Nat.mul_le_mul_right _ hi'.1)
    · exact (Nat.mul_le_mul_right p (by omega : i + 2 ≤ hi)).trans hhi
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  set k := ((range N).filter fun i => A ≤ i * p ∧ (i + 2) * p ≤ B).card
  have hB : B < p * (hi + 1) := Nat.lt_mul_div_succ B hp
  have hA : p * lo ≤ A + p - 1 := Nat.mul_div_le (A + p - 1) p
  have hk : p * (hi + 2) ≤ p * (k + 3) + p * lo := by
    rw [← mul_add]; exact Nat.mul_le_mul_left p (by omega)
  have e1 : p * (hi + 2) = p * (hi + 1) + p := by ring
  omega

/-- Indices `i < N` whose cell `[i p, (i+2) p)` meets `(A, B)`: at most `(B - A)/p + 3`. -/
theorem window_upper (N p A B : ℕ) (hp : 0 < p) (hAB : A ≤ B) :
    p * ((range N).filter fun i => i * p < B ∧ A < (i + 2) * p).card + A ≤ B + 3 * p := by
  set lo := A / p - 1
  set hi := (B - 1) / p
  have hsub : ((range N).filter fun i => i * p < B ∧ A < (i + 2) * p) ⊆ Ico lo (hi + 1) := by
    intro i hi'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hi'
    rw [mem_Ico]
    constructor
    · have : A / p < i + 2 := (Nat.div_lt_iff_lt_mul hp).2 h2
      omega
    · have : i ≤ hi := (Nat.le_div_iff_mul_le hp).2 (by omega)
      omega
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  set k := ((range N).filter fun i => i * p < B ∧ A < (i + 2) * p).card
  by_cases hB : B = 0
  · subst hB
    have : k = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro i _ h; omega
    rw [this]; omega
  have hhi : hi * p ≤ B - 1 := Nat.div_mul_le_self (B - 1) p
  have hA : A < p * (A / p + 1) := Nat.lt_mul_div_succ A hp
  have hlo : lo = A / p - 1 := rfl
  have hAp : A / p ≤ hi + 1 := Nat.div_le_of_le_mul (by
    have := Nat.lt_mul_div_succ (B - 1) hp
    change B - 1 < p * (hi + 1) at this
    omega)
  have hkk : k + A / p ≤ hi + 2 := by omega
  have hk : p * k + p * (A / p) ≤ p * (hi + 2) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left p hkk
  have e1 : p * (hi + 2) = hi * p + 2 * p := by ring
  have e2 : p * (A / p + 1) = p * (A / p) + p := by ring
  omega

/-! ## The orbit point at a grid sample -/

/-- The Taylor shadow at an offset position `jL + s + u + 2 nE t`: the digits read
`2^u 4^(nE t) P / F`, error `≤ 2^(s + u + 2 nE t + 1 - L)`. -/
theorem shadow_offset (H L u t : ℕ) :
    ∃ err : ℝ, 0 ≤ err ∧ err ≤ 2 * 2 ^ (sH H + u + 2 * nE H * t) / 2 ^ L ∧
      Real.exp (1 / 2 ^ L) * 2 ^ (3 ^ H * L + sH H + u + 2 * nE H * t)
        = (((4 ^ nE H) ^ t * (2 ^ u * PL H L) : ℕ) : ℝ) / F H + err := by
  obtain ⟨err, he0, he1, hsh⟩ := shadow H L t
  refine ⟨2 ^ u * err, by positivity, ?_, ?_⟩
  · calc (2 : ℝ) ^ u * err ≤ 2 ^ u * (2 * 2 ^ (sH H + 2 * nE H * t) / 2 ^ L) :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 2 * 2 ^ (sH H + u + 2 * nE H * t) / 2 ^ L := by
          rw [show sH H + u + 2 * nE H * t = u + (sH H + 2 * nE H * t) by ring, pow_add]; ring
  · have e : 3 ^ H * L + sH H + u + 2 * nE H * t = u + (3 ^ H * L + sH H + 2 * nE H * t) := by
      ring
    rw [e, pow_add, mul_left_comm, hsh]
    push_cast
    ring

/-- At an offset sample whose shadow residue is the grid point `r₀ + i d` (`r₀ = 2^u P mod d`),
the orbit point is `fract U` with `U ∈ [i/G, (i+2)/G)`: the offset `r₀/F < 1/G` plus the
shadow error `≤ 1/G`. -/
theorem orbit_window (H L u t i : ℕ) (hab : H + 1 ≤ aH H)
    (hL : 2 * 3 ^ (aH H - (H + 1)) * 2 ^ (sH H + u + 2 * nE H * t) ≤ 2 ^ L)
    (hres : (4 ^ nE H) ^ t * (2 ^ u * PL H L) % F H
      = 2 ^ u * PL H L % (3 ^ (H + 1) * m H) + i * (3 ^ (H + 1) * m H)) :
    ∃ U : ℝ, (i : ℝ) / ((3 ^ (aH H - (H + 1)) : ℕ) : ℝ) ≤ U ∧
      U < ((i : ℝ) + 2) / ((3 ^ (aH H - (H + 1)) : ℕ) : ℝ) ∧
      orbit 2 (Real.exp (1 / 2 ^ L)) (3 ^ H * L + sH H + u + 2 * nE H * t) = Int.fract U := by
  set G := 3 ^ (aH H - (H + 1)) with hGdef
  set d := 3 ^ (H + 1) * m H
  have hFnd : F H = G * d := by
    rw [F, show d = 3 ^ (H + 1) * m H from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  have hd0 : 0 < d := Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (m_ne H))
  have hG0 : (0 : ℝ) < G := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set r0 := 2 ^ u * PL H L % d
  have hr0 : r0 < d := Nat.mod_lt _ hd0
  obtain ⟨err, he0, he1, hsh⟩ := shadow_offset H L u t
  set A := (4 ^ nE H) ^ t * (2 ^ u * PL H L)
  have herr : err ≤ 1 / G := by
    have h1 : (2 : ℝ) * G * 2 ^ (sH H + u + 2 * nE H * t) ≤ 2 ^ L := by exact_mod_cast hL
    calc err ≤ 2 * 2 ^ (sH H + u + 2 * nE H * t) / 2 ^ L := he1
      _ ≤ 1 / G := by
        rw [div_le_div_iff₀ (by positivity) hG0]; linarith
  have hr : (r0 : ℝ) / (G * d) < 1 / G := by
    rw [div_lt_div_iff₀ (by positivity) hG0]
    have : (r0 : ℝ) < d := by exact_mod_cast hr0
    nlinarith
  refine ⟨r0 / (G * d) + i / G + err, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ r0 / (G * d) := by positivity
    linarith
  · have : ((i : ℝ) + 2) / G = 1 / G + i / G + 1 / G := by ring
    linarith
  · rw [orbit]; push_cast; rw [hsh]
    have hdm : A = F H * (A / F H) + (r0 + i * d) := by
      rw [← hres]; exact (Nat.div_add_mod A (F H)).symm
    have hcast : (A : ℝ) = (F H : ℝ) * ((A / F H : ℕ) : ℝ) + ((r0 + i * d : ℕ) : ℝ) := by
      exact_mod_cast hdm
    have hFR : ((F H : ℕ) : ℝ) = G * d := by exact_mod_cast hFnd
    have hFR' : ((F H : ℕ) : ℝ) ≠ 0 := by rw [hFR]; positivity
    have key : ((r0 + i * d : ℕ) : ℝ) / F H = r0 / (G * d) + i / G := by
      rw [hFR]; push_cast; field_simp
    rw [show ((((4 ^ nE H) ^ t * (2 ^ u * PL H L) : ℕ)) : ℝ) = (A : ℝ) by rfl, hcast, add_div,
      mul_div_cancel_left₀ _ hFR', key, add_assoc, add_assoc, Int.fract_natCast_add, ← add_assoc]

/-! ## The count along one offset progression -/

open Classical in
/-- **Count along one offset progression.**  With `G = 3^(a - H - 1)` samples
`n_t = 3^H L + s + u + 2 nE t`, `t < G`, and the shadow error below `1/G` at the last sample,
the number `k` of samples at which `w` occurs satisfies `G ≤ 2^|w| (k + 3)` and
`2^|w| k ≤ G + 4 · 2^|w|`. -/
theorem exp_words_count (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (H : ℕ) (hH : 1 ≤ H)
    (hab : H + 1 ≤ aH H) (L u : ℕ)
    (hL : 2 * 3 ^ (aH H - (H + 1)) * 2 ^ (sH H + u + 2 * nE H * (3 ^ (aH H - (H + 1)) - 1))
      ≤ 2 ^ L) :
    3 ^ (aH H - (H + 1)) ≤ 2 ^ w.length * (((range (3 ^ (aH H - (H + 1)))).filter fun t =>
        OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + u + 2 * nE H * t)).card + 3) ∧
    2 ^ w.length * ((range (3 ^ (aH H - (H + 1)))).filter fun t =>
        OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + u + 2 * nE H * t)).card
      ≤ 3 ^ (aH H - (H + 1)) + 4 * 2 ^ w.length := by
  set G := 3 ^ (aH H - (H + 1)) with hGdef
  set p := 2 ^ w.length with hpdef
  set c := blockNatVal 2 w
  have hc : c < p := blockNatVal_lt 2 w hw
  have hp : 0 < p := by positivity
  have hG : 0 < G := by positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  set d := 3 ^ (H + 1) * m H
  have hd0 : 0 < d := Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (m_ne H))
  set P := 2 ^ u * PL H L
  have hP3 : Nat.Coprime P 3 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num)) (PL_mod_three H L hH)
  set pos := fun t => 3 ^ H * L + sH H + u + 2 * nE H * t
  set occ := fun t => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (pos t)
  -- the grid index map `i ↦ τ i`
  let τ : ℕ → ℕ := fun i => if h : i < G then Classical.choose (grid_exp H hab P hP3 i h) else 0
  have hτ : ∀ i, i < G → τ i < G ∧ (4 ^ nE H) ^ τ i * P % F H = P % d + i * d := by
    intro i hi
    simp only [τ, dif_pos hi]
    exact Classical.choose_spec (grid_exp H hab P hP3 i hi)
  have hinj : Set.InjOn τ (range G) := by
    intro i hi j hj hij
    have hi' := (hτ i (mem_range.1 hi)).2
    have hj' := (hτ j (mem_range.1 hj)).2
    rw [hij] at hi'
    have : i * d = j * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd0 this
  have himg : (range G).image τ = range G :=
    eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (hτ i (mem_range.1 hi)).1)
      (by rw [card_image_of_injOn hinj])
  -- occurrence at `τ i` through the window `U ∈ [i/G, (i+2)/G)`
  have hocc : ∀ i, i < G → ∃ U : ℝ, (i : ℝ) / G ≤ U ∧ U < ((i : ℝ) + 2) / G ∧
      (occ (τ i) ↔ Int.fract U ∈ Set.Ico ((c : ℝ) / p) (((c : ℝ) + 1) / p)) := by
    intro i hi
    obtain ⟨ht, hres⟩ := hτ i hi
    have hLt : 2 * G * 2 ^ (sH H + u + 2 * nE H * τ i) ≤ 2 ^ L :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.mul_le_mul_left (2 * nE H) (show τ i ≤ G - 1 by omega); omega))) hL
    obtain ⟨U, hu1, hu2, horb⟩ := orbit_window H L u (τ i) i hab hLt hres
    refine ⟨U, by exact_mod_cast hu1, by exact_mod_cast hu2, ?_⟩
    simp only [occ, pos]
    rw [occursAt_iff_orbit_mem 2 le_rfl _ w hw, horb]
    simp only [p, c, Nat.cast_pow, Nat.cast_ofNat]
  have hcR : (c : ℝ) + 1 ≤ p := by exact_mod_cast hc
  constructor
  · -- lower bound
    set S := (range G).filter fun i => c * G ≤ i * p ∧ (i + 2) * p ≤ (c + 1) * G
    have hS : S.card ≤ ((range G).filter occ).card := by
      refine card_le_card_of_injOn τ (fun i hi => ?_) (hinj.mono (by
        intro i hi; exact (mem_filter.1 (mem_coe.1 hi)).1))
      obtain ⟨hiG, h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
      have hiG := mem_range.1 hiG
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (hτ i hiG).1, ?_⟩)
      obtain ⟨U, hu1, hu2, hiff⟩ := hocc i hiG
      have h1R : (c : ℝ) / p ≤ i / G := by
        rw [div_le_div_iff₀ hpR hGR]; exact_mod_cast h1
      have h2R : ((i : ℝ) + 2) / G ≤ ((c : ℝ) + 1) / p := by
        rw [div_le_div_iff₀ hGR hpR]; exact_mod_cast h2
      have hle1 : ((c : ℝ) + 1) / p ≤ 1 := by rw [div_le_one hpR]; exact hcR
      have hu0 : 0 ≤ U := le_trans (by positivity) hu1
      rw [hiff, Int.fract_eq_self.2 ⟨hu0, by linarith⟩]
      exact ⟨by linarith, by linarith⟩
    have hwin : (c + 1) * G ≤ c * G + p * (S.card + 3) :=
      window_lower G p (c * G) ((c + 1) * G) hp (by nlinarith)
    have e : (c + 1) * G = c * G + G := by ring
    have hm : p * (S.card + 3) ≤ p * (((range G).filter occ).card + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    show G ≤ p * (((range G).filter occ).card + 3)
    omega
  · -- upper bound
    set W := (range G).filter fun i => i * p < (c + 1) * G ∧ c * G < (i + 2) * p
    set Z := (range G).filter fun i => G ≤ i + 1
    have hZ : Z.card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have := mem_filter.1 ha; have := mem_filter.1 hb
      have := mem_range.1 (mem_filter.1 ha).1; have := mem_range.1 (mem_filter.1 hb).1
      omega
    have hk : ((range G).filter occ).card ≤ W.card + Z.card := by
      calc ((range G).filter occ).card = (((range G).image τ).filter occ).card := by rw [himg]
        _ = (((range G).filter fun i => occ (τ i)).image τ).card := by rw [filter_image]
        _ ≤ ((range G).filter fun i => occ (τ i)).card := card_image_le
        _ ≤ (W ∪ Z).card := card_le_card (fun i hi => by
            obtain ⟨hiG, hoc⟩ := mem_filter.1 hi
            have hiG' := mem_range.1 hiG
            obtain ⟨U, hu1, hu2, hiff⟩ := hocc i hiG'
            have hu0 : 0 ≤ U := le_trans (by positivity) hu1
            by_cases hu : U < 1
            · rw [hiff, Int.fract_eq_self.2 ⟨hu0, hu⟩] at hoc
              obtain ⟨hc1, hc2⟩ := hoc
              refine mem_union_left _ (mem_filter.2 ⟨hiG, ?_, ?_⟩)
              · have : (i : ℝ) / G < ((c : ℝ) + 1) / p := by linarith
                rw [div_lt_div_iff₀ hGR hpR] at this; exact_mod_cast this
              · have : (c : ℝ) / p < ((i : ℝ) + 2) / G := by linarith
                rw [div_lt_div_iff₀ hpR hGR] at this; exact_mod_cast this
            · refine mem_union_right _ (mem_filter.2 ⟨hiG, ?_⟩)
              have : (1 : ℝ) < ((i : ℝ) + 2) / G := by linarith
              rw [one_lt_div hGR] at this
              have : G < i + 2 := by exact_mod_cast this
              omega)
        _ ≤ W.card + Z.card := card_union_le _ _
    have hwin : p * W.card + c * G ≤ (c + 1) * G + 3 * p :=
      window_upper G p (c * G) ((c + 1) * G) hp (by nlinarith)
    have e : (c + 1) * G = c * G + G := by ring
    have hm : p * ((range G).filter occ).card ≤ p * W.card + p :=
      by nlinarith
    show p * ((range G).filter occ).card ≤ G + 4 * p
    omega

/-! ## Contiguous windows -/

/-- Split a range of length `m n` into `m` consecutive blocks of length `n`. -/
theorem sum_range_mul_blocks (f : ℕ → ℕ) (m n : ℕ) :
    ∑ v ∈ range (m * n), f v = ∑ k ∈ range m, ∑ r ∈ range n, f (k * n + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * n = m * n + n by ring, sum_range_add, ih, sum_range_succ]

open Classical in
/-- **POSITIVE (word frequency on a contiguous digit window of `exp (2^-L)`, family statement).**
Put `E = 2 nE` and `G = 3^(a - H - 1)`.  For every `K` and every `L` with
`2 G 2^(s + K E G) ≤ 2^L`, the number `k` of starting positions `v < K E G` at which `w` occurs
at `3^H L + s + v` satisfies `K E G ≤ 2^|w| (k + 3 K E)` and `2^|w| k ≤ K E (G + 4 · 2^|w|)`:
on the consecutive window `[3^H L + s, 3^H L + s + K E G)` every word of length `ℓ` has frequency
`2^-ℓ` up to `3 · 2^ℓ / G` below and `4 · 2^ℓ / G` above.  The window is tiled by `K E` complete
translated grids (offsets `u + k E G`, each `2^(u + k E G) P` still a `3`-adic unit).  Not
normality: the window sits at `3^H L`, and nothing is claimed for `e` itself. -/
theorem exp_words_block (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (H : ℕ) (hH : 1 ≤ H)
    (hab : H + 1 ≤ aH H) (L K : ℕ)
    (hL : 2 * 3 ^ (aH H - (H + 1)) * 2 ^ (sH H + K * (2 * nE H * 3 ^ (aH H - (H + 1))))
      ≤ 2 ^ L) :
    K * (2 * nE H * 3 ^ (aH H - (H + 1))) ≤ 2 ^ w.length *
        (((range (K * (2 * nE H * 3 ^ (aH H - (H + 1))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)).card + 3 * (K * (2 * nE H)))
      ∧
    2 ^ w.length * ((range (K * (2 * nE H * 3 ^ (aH H - (H + 1))))).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)).card
      ≤ K * (2 * nE H) * (3 ^ (aH H - (H + 1)) + 4 * 2 ^ w.length) := by
  set G := 3 ^ (aH H - (H + 1)) with hGdef
  set E := 2 * nE H with hEdef
  set p := 2 ^ w.length
  have hG : 0 < G := by positivity
  set occ := fun v => OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)
  set g := fun k u => ((range G).filter fun t =>
    OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + (u + k * (E * G)) + 2 * nE H * t)).card
  -- the window is tiled by `K E` offset progressions
  have htile : ((range (K * (E * G))).filter occ).card = ∑ k ∈ range K, ∑ u ∈ range E, g k u := by
    rw [card_filter, sum_range_mul_blocks]
    refine sum_congr rfl fun k _ => ?_
    rw [show E * G = G * E by ring, sum_range_mul_blocks, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [g, card_filter]
    refine sum_congr rfl fun t _ => ?_
    have e : 3 ^ H * L + sH H + (k * (G * E) + (t * E + u))
        = 3 ^ H * L + sH H + (u + k * (E * G)) + 2 * nE H * t := by rw [hEdef]; ring
    simp only [e]
  -- each progression obeys the single-grid count
  have hone : ∀ k ∈ range K, ∀ u ∈ range E, G ≤ p * (g k u + 3) ∧ p * g k u ≤ G + 4 * p := by
    intro k hk u hu
    have hk := mem_range.1 hk; have hu := mem_range.1 hu
    refine exp_words_count w hw H hH hab L (u + k * (E * G)) (le_trans ?_ hL)
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
    have h1 : E * (G - 1) + E = E * G := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hG]
    have h2 : (k + 1) * (E * G) ≤ K * (E * G) := Nat.mul_le_mul_right _ hk
    have h3 : (k + 1) * (E * G) = k * (E * G) + E * G := by ring
    show sH H + (u + k * (E * G)) + E * (G - 1) ≤ sH H + K * (E * G)
    omega
  rw [show 2 * nE H * G = E * G from rfl, htile]
  constructor
  · have := sum_le_sum fun k hk => sum_le_sum fun u hu => (hone k hk u hu).1
    simp only [sum_const, card_range, smul_eq_mul, mul_add, ← mul_sum, sum_add_distrib] at this
    calc K * (E * G) = K * (E * G) := rfl
      _ ≤ _ := by nlinarith [this]
  · have := sum_le_sum fun k hk => sum_le_sum fun u hu => (hone k hk u hu).2
    simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at this
    nlinarith [this]

open Classical in
/-- **POSITIVE (ε-frequency on windows of length `L - O(1)` in every large dyadic root of `e`,
family statement).**  For every binary word `w` and `ε > 0` there are a cutoff `3^H`, a cycle
length `M` and a constant `c₀` such that for **every** `L` and every `K ≥ 1` with
`c₀ + K M ≤ L`, the frequency of `w` among the `K M` consecutive starting positions after
`3^H L + s` lies within `ε` of `2^-|w|`.  Taking `K = ⌊(L - c₀)/M⌋` the window has length
`> L - c₀ - M`: all but a bounded number of the digits in `[3^H L, (3^H + 1) L)`.  Not normality
of any fixed number, and nothing for `e` itself. -/
theorem exp_words_window (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ H M c₀ : ℕ, 0 < M ∧ ∀ L K : ℕ, c₀ + K * M ≤ L → 0 < K →
      (1 / 2 ^ w.length - ε) * (K * M : ℕ) ≤ (((range (K * M)).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)).card : ℝ) ∧
      (((range (K * M)).filter fun v =>
          OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (K * M : ℕ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  set H := N + 4
  have ha : 3 ^ (N + 3) ≤ aH H := aH_ge H (by omega)
  have h3 : 2 * N + 9 ≤ 3 ^ (N + 3) := by
    have h1 : N < 3 ^ N := Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ (N + 3) = 27 * 3 ^ N := by rw [pow_add]; ring
    omega
  have hab : H + 1 ≤ aH H := by omega
  set n := aH H - (H + 1)
  set G := 3 ^ n with hGdef
  have hNG : N ≤ G := (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hG : 0 < G := by positivity
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hεG : 4 / (G : ℝ) ≤ ε := by
    rw [div_le_iff₀ hGR]
    have : 4 / ε < G := lt_of_lt_of_le hN (by exact_mod_cast hNG)
    rw [div_lt_iff₀ hε] at this; linarith
  set E := 2 * nE H
  have hE : 0 < E := by have := nE_ne H; omega
  refine ⟨H, E * G, sH H + 2 * n + 1, Nat.mul_pos hE hG, fun L K hL hK => ?_⟩
  have hLb : 2 * G * 2 ^ (sH H + K * (E * G)) ≤ 2 ^ L := by
    have hG4 : G ≤ 2 ^ (2 * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
    calc 2 * G * 2 ^ (sH H + K * (E * G)) ≤ 2 * 2 ^ (2 * n) * 2 ^ (sH H + K * (E * G)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG4)
      _ = 2 ^ (sH H + 2 * n + 1 + K * (E * G)) := by
          rw [← pow_succ', ← pow_add]; congr 1; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  obtain ⟨hlo, hhi⟩ := exp_words_block w hw H (by omega) hab L K hLb
  set k := ((range (K * (E * G))).filter fun v =>
    OccursAt 2 (Real.exp (1 / 2 ^ L)) w (3 ^ H * L + sH H + v)).card
  set p := 2 ^ w.length
  have hpR : (0 : ℝ) < p := by positivity
  have hloR : ((K : ℝ) * (E * G)) ≤ p * (k + 3 * (K * E)) := by exact_mod_cast hlo
  have hhiR : (p : ℝ) * k ≤ K * E * (G + 4 * p) := by exact_mod_cast hhi
  have hKE : (0 : ℝ) < K * E := by
    have : 0 < K * E := Nat.mul_pos hK hE
    exact_mod_cast this
  push_cast
  have hp' : ((2 : ℝ) ^ w.length) = p := by simp [p]
  rw [hp']
  have hεG' : (K : ℝ) * (E * G) * (4 / G) ≤ K * (E * G) * ε :=
    mul_le_mul_of_nonneg_left hεG (by positivity)
  have e4 : (K : ℝ) * (E * G) * (4 / G) = 4 * (K * E) := by field_simp
  have h1 : (K : ℝ) * (E * G) / p ≤ k + 3 * (K * E) := by
    rw [div_le_iff₀ hpR]; linarith [hloR]
  have h2 : (k : ℝ) - 4 * (K * E) ≤ K * (E * G) / p := by
    rw [le_div_iff₀ hpR]; nlinarith [hhiR]
  constructor
  · rw [sub_mul, div_mul_eq_mul_div, one_mul]
    nlinarith
  · rw [add_mul, div_mul_eq_mul_div, one_mul]
    nlinarith

end NormalNumbers.SqrtTwoRoutes.ExpDyadic
