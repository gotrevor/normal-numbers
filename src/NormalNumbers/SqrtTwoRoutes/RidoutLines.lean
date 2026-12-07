/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutCount

/-!
# Effective Ridout-rate escape schedules from the Bugeaud-Evertse line count

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts") and
`RidoutEscape`.  `RidoutEscape` used Ridout's theorem, whose
constant is ineffective.  Here the input is the QUANTITATIVE Ridout theorem of Bugeaud and
Evertse, which bounds the NUMBER of exceptional approximations (as rational lines) by an explicit
`N(ε)`, uniformly over all `ξ` of degree `2` once the denominator passes `2H(ξ)` and `2^(4/ε)`.

* `LinesAt ε N`: the line count at a fixed `N`; `bad_count`, `coef_lines`, `witness_lines`
  take it with `N` as a parameter (no existential), so any proved count can be substituted.
* `beCount ε = ⌈2^32 (1 + 1/ε)^3 log 12 · log((1 + 1/ε) log 12)⌉`, (5.13) at `d = 2`.
* `BugeaudEvertseLines` (literature `Prop`, `∀ ε > 0, LinesAt ε (beCount ε)`): Bugeaud-Evertse,
  *On two notions of complexity of algebraic numbers*, Acta Arith. 133 (2008) 221-250,
  Corollary 5.2, (5.10)-(5.13), with `S₁ = ∅`, `S₂ = {2}`, `f_∞ = 1 + ε`, `f_2 = 1`,
  `ξ = h/(P√2)` (degree `d = 2`) and
  `y = 2^u` (so `|y|_2 = y^(-1)`).  Lines through `(x, y)` are the values `x/y`.  The threshold
  `4(h + P) > 2H(ξ)` uses `H(ξ) ≤ √2 P + h` (absolute height, the paper's (4.1)
  normalisation; Mahler measure of `2P²X² - h²`), an elementary bound NOT proved here.
  `N(ε)` is an UPPER bound on the number of lines, not a count of actual bad blocks.
* `different_lines`: an escape between two near-hits separates their dyadic
  rationals.
* Per frequency, the first-escape schedule `sched`: `a₀ = B`, `a_(i+1) = 1 + (first escape
  ≥ a_i)`.  Every block holds an escape.  A block is `Bad` when its first `⌈ε a⌉` positions all
  fail; then `round(4^a θ)/4^a` is a `(1 + ε)`-approximation (`bad_approx`), distinct bad blocks
  give distinct rationals (`bad_distinct`), so at most `N` blocks are bad (`bad_count`).
* `sched_growth`: good blocks grow by `1 + ε`, bad ones (capped by `escape_block`) by `2`:
  `a_t + K ≤ 2^(#bad) (1 + ε)^t (B + K)`, `K = C + 1 + 1/ε`.
* `coef_lines`: for each `h`, `‖Σ_{S ⊆ [B, U)} e(h Σ_S 4^j/(P√2))‖ ≤ 2^(U - B) (15/16)^t`
  whenever `2^N (1 + ε)^t (B + K) ≤ U + K`.  The schedule is per-frequency; only `U` is shared.
* `witness_lines`: the `EffectiveWitness` conclusion with `F < 4^U`.
* `witness_lines_explicit`: closed form, `log₄ F < 2^N (1 + ε)^(11(11 + 2m + 2L)) (B + C + 1 +
  1/ε) + 1` for any `B ≥ m + 2L + 6 + ⌈2/ε⌉`; BIT LENGTH `2^N(ε) (2^m P)^(22 log₂(1 + ε)) O(B)`.

**Conditional on `BugeaudEvertseLines`** (a published theorem, entering as a hypothesis `Prop`
with the height bound folded in).  Unlike `RidoutEscape`, every constant is EXPLICIT: `N(ε)`
from (5.13), `C` from `escape_block`.  Scope: witness heights only; `F` is exponential in its
bit length; nothing here reaches an all-cut endpoint.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutLines

open Finset EscapeBlocks RidoutEscape RidoutCount

/-- The line count at a FIXED bound `N`: the dyadic `(1 + ε)`-approximations to `h/(P√2)` past
the thresholds lie on at most `N` rational lines, for every `h, P ≥ 1`. -/
def LinesAt (ε : ℝ) (N : ℕ) : Prop :=
  ∀ h P : ℕ, 0 < h → 0 < P → ∀ S : Finset (ℤ × ℕ),
    (∀ s ∈ S, 4 * ((h : ℝ) + P) < 2 ^ s.2 ∧ (2 : ℝ) ^ (4 / ε) < 2 ^ s.2 ∧
      |(h : ℝ) / (P * √2) - s.1 / 2 ^ s.2| * ((2 : ℝ) ^ s.2) ^ (1 + ε) ≤ 1) →
    (S.image fun s => (s.1 : ℝ) / 2 ^ s.2).card ≤ N

/-- **The published count** (5.13) at `d = 2`:
`⌈2^32 (1 + 1/ε)^3 log 12 · log((1 + 1/ε) log 12)⌉`. -/
noncomputable def beCount (ε : ℝ) : ℕ :=
  ⌈(2 : ℝ) ^ 32 * (1 + 1 / ε) ^ 3 * Real.log 12 * Real.log ((1 + 1 / ε) * Real.log 12)⌉₊

/-- **Quantitative Ridout, Bugeaud-Evertse Corollary 5.2**, specialised (see the module doc),
with the published count `beCount ε`.  A literature input, not proved here. -/
def BugeaudEvertseLines : Prop := ∀ ε : ℝ, 0 < ε → LinesAt ε (beCount ε)

/-- **An intervening escape separates the two dyadic approximants**.  Both
fractions may be unreduced. -/
theorem different_lines (x : ℝ) (a u v : ℕ) (p q : ℤ)
    (escape : 1 / 8 ≤ dn (4 ^ (a + u) * x))
    (nearby : |(4 : ℝ) ^ (a + u + v) * x - q| < 1 / 8) :
    (p : ℝ) / 4 ^ a ≠ (q : ℝ) / 4 ^ (a + u + v) := by
  intro same
  have cross := (div_eq_div_iff (by positivity) (by positivity)).mp same
  simp only [pow_add] at cross
  have hq : (q : ℝ) = 4 ^ v * (4 ^ u * p) := by
    apply mul_left_cancel₀ (show (4 : ℝ) ^ a ≠ 0 by positivity)
    linear_combination -cross
  rw [hq, pow_add (4 : ℝ) (a + u) v] at nearby
  rw [show (4 : ℝ) ^ (a + u) * 4 ^ v * x - 4 ^ v * (4 ^ u * p) =
       4 ^ v * (4 ^ (a + u) * x - 4 ^ u * p) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ v)] at nearby
  have hr := round_le ((4 : ℝ) ^ (a + u) * x) ((4 : ℤ) ^ u * p)
  push_cast at hr
  have h := le_mul_of_one_le_left (abs_nonneg ((4 : ℝ) ^ (a + u) * x - 4 ^ u * p))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := v))
  exact (not_lt_of_ge escape) (lt_of_le_of_lt (hr.trans h) nearby)

section Schedule

variable (θ : ℝ)

open Classical in
/-- The first escape at or after `a` (or `a` if there is none). -/
noncomputable def firstEsc (a : ℕ) : ℕ :=
  if hx : ∃ j, a ≤ j ∧ 1 / 8 ≤ dn (4 ^ j * θ) then Nat.find hx else a

theorem firstEsc_spec {a : ℕ} (hx : ∃ j, a ≤ j ∧ 1 / 8 ≤ dn (4 ^ j * θ)) :
    a ≤ firstEsc θ a ∧ 1 / 8 ≤ dn (4 ^ firstEsc θ a * θ) ∧
      ∀ j, a ≤ j → 1 / 8 ≤ dn (4 ^ j * θ) → firstEsc θ a ≤ j := by
  classical
  unfold firstEsc
  rw [dif_pos hx]
  exact ⟨(Nat.find_spec hx).1, (Nat.find_spec hx).2, fun j h1 h2 => Nat.find_min' hx ⟨h1, h2⟩⟩

/-- The per-frequency first-escape schedule. -/
noncomputable def sched (B : ℕ) : ℕ → ℕ
  | 0 => B
  | i + 1 => firstEsc θ (sched B i) + 1

/-- The first `⌈ε a⌉` positions from `a` all fail to escape. -/
def Bad (ε : ℝ) (a : ℕ) : Prop := ∀ j, a ≤ j → j < a + ⌈ε * a⌉₊ → dn (4 ^ j * θ) < 1 / 8

variable {θ}

theorem exists_esc {C : ℕ} (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ))
    (a : ℕ) : ∃ j, a ≤ j ∧ 1 / 8 ≤ dn (4 ^ j * θ) := by
  obtain ⟨j, h1, -, h3⟩ := hesc a; exact ⟨j, h1, h3⟩

theorem sched_mono {C : ℕ} (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ))
    (B : ℕ) : Monotone (sched θ B) := monotone_nat_of_le_succ fun i => by
  show sched θ B i ≤ firstEsc θ (sched θ B i) + 1
  have := (firstEsc_spec θ (exists_esc hesc (sched θ B i))).1; omega

/-- **A bad block is a `(1 + ε)`-approximation** `round(4^a θ)/4^a`, in the form
`BugeaudEvertseLines` consumes. -/
theorem bad_approx {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 0 < a) (hbad : Bad θ ε a) :
    |θ - (round ((4 : ℝ) ^ a * θ) : ℝ) / 2 ^ (2 * a)| * ((2 : ℝ) ^ (2 * a)) ^ (1 + ε) ≤ 1 := by
  set k := ⌈ε * a⌉₊ with hk
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk1 : 0 < k := Nat.ceil_pos.2 (by positivity)
  set x : ℝ := (4 : ℝ) ^ a * θ with hx
  have hshift : ∀ i, (4 : ℝ) ^ (a + i) * θ = 4 ^ i * x := fun i => by rw [hx, pow_add]; ring
  have hrun : ∀ i < k - 1, dn (4 ^ i * x) < 1 / 8 := fun i hi => by
    rw [← hshift]; exact hbad (a + i) (by omega) (by omega)
  have hlast : dn (4 ^ (k - 1) * x) < 1 / 8 := by
    rw [← hshift]; exact hbad (a + (k - 1)) (by omega) (by omega)
  rw [dn_run x (k - 1) hrun] at hlast
  have h4 : (2 : ℝ) ^ (2 * a) = 4 ^ a := by rw [pow_mul]; norm_num
  rw [h4]
  have h4a : (0 : ℝ) < 4 ^ a := by positivity
  have hid : |θ - (round x : ℝ) / 4 ^ a| = dn x / 4 ^ a := by
    unfold dn
    rw [show θ - (round x : ℝ) / 4 ^ a = (x - round x) / 4 ^ a by rw [hx]; field_simp,
      abs_div, abs_of_pos h4a]
  rw [hid]
  have hsplit : ((4 : ℝ) ^ a) ^ (1 + ε) = 4 ^ a * ((4 : ℝ) ^ a) ^ ε := by
    rw [Real.rpow_add h4a, Real.rpow_one]
  have hε4 : ((4 : ℝ) ^ a) ^ ε ≤ 4 ^ k := by
    rw [← Real.rpow_natCast 4 a, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 4 k]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_comm]; exact Nat.le_ceil _
  have h4k : (4 : ℝ) ^ k = 4 * 4 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hdn0 : 0 ≤ dn x := abs_nonneg _
  rw [hsplit]
  have e1 : dn x / 4 ^ a * (4 ^ a * ((4 : ℝ) ^ a) ^ ε) = dn x * ((4 : ℝ) ^ a) ^ ε := by
    field_simp
  rw [e1]
  calc dn x * ((4 : ℝ) ^ a) ^ ε ≤ dn x * 4 ^ k := mul_le_mul_of_nonneg_left hε4 hdn0
    _ ≤ 1 := by rw [h4k]; nlinarith

/-- **Distinct bad blocks give distinct rationals**: the first escape of block `i` lies between
the two near-hits (`different_lines`). -/
theorem bad_distinct {C : ℕ}
    (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ)) {ε : ℝ} (hε : 0 < ε)
    {B i i' : ℕ} (hii : i < i') (hbad' : Bad θ ε (sched θ B i')) :
    (round ((4 : ℝ) ^ sched θ B i * θ) : ℝ) / 2 ^ (2 * sched θ B i) ≠
      (round ((4 : ℝ) ^ sched θ B i' * θ) : ℝ) / 2 ^ (2 * sched θ B i') := by
  set a := sched θ B i with ha
  set a' := sched θ B i' with ha'
  obtain ⟨h1, h2, -⟩ := firstEsc_spec θ (exists_esc hesc a)
  have hja : firstEsc θ a + 1 ≤ a' := sched_mono hesc B (show i + 1 ≤ i' by omega)
  have hBa' : B ≤ a' := sched_mono hesc B (Nat.zero_le i')
  have hnear : dn (4 ^ a' * θ) < 1 / 8 := by
    have hpos : 0 < ⌈ε * a'⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < a' := by exact_mod_cast (show 0 < a' by omega)
      positivity)
    exact hbad' a' le_rfl (by omega)
  obtain ⟨u, hu⟩ : ∃ u, firstEsc θ a = a + u := ⟨firstEsc θ a - a, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, a' = a + u + v := ⟨a' - firstEsc θ a, by omega⟩
  have h4 : ∀ n : ℕ, (2 : ℝ) ^ (2 * n) = 4 ^ n := fun n => by rw [pow_mul]; norm_num
  rw [h4, h4]
  have esc' : 1 / 8 ≤ dn (4 ^ (a + u) * θ) := by rw [← hu]; exact h2
  have near' : |(4 : ℝ) ^ (a + u + v) * θ - round ((4 : ℝ) ^ a' * θ)| < 1 / 8 := by
    rw [← hv]; exact hnear
  have := different_lines θ a u v (round ((4 : ℝ) ^ a * θ)) (round ((4 : ℝ) ^ a' * θ)) esc'
    near'
  rwa [← hv] at this

open Classical in
/-- **Growth**: `a_t + K ≤ 2^(#bad) (1 + ε)^t (B + K)`, `K = C + 1 + 1/ε`. -/
theorem sched_growth {C : ℕ}
    (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ)) {ε : ℝ} (hε : 0 < ε)
    (B t : ℕ) :
    (sched θ B t : ℝ) + (C + 1 + 1 / ε) ≤
      2 ^ ((range t).filter fun i => Bad θ ε (sched θ B i)).card * (1 + ε) ^ t *
        (B + (C + 1 + 1 / ε)) := by
  set K : ℝ := C + 1 + 1 / ε with hK
  have hK1 : (C : ℝ) + 1 ≤ K := by rw [hK]; have : 0 < 1 / ε := by positivity
                                   linarith
  have hεK : 1 ≤ ε * K := by
    rw [hK, mul_add, mul_one_div_cancel hε.ne']
    have : 0 ≤ ε * (C + 1) := by positivity
    linarith
  induction t with
  | zero => simp [sched]
  | succ t ih =>
    set a := sched θ B t with ha
    set b := ((range t).filter fun i => Bad θ ε (sched θ B i)).card with hb
    have hst : sched θ B (t + 1) = firstEsc θ a + 1 := rfl
    have hR : 0 ≤ (2 : ℝ) ^ b * (1 + ε) ^ t * (B + K) := by positivity
    have hnot : t ∉ (range t).filter fun i => Bad θ ε (sched θ B i) := by simp
    rw [range_add_one, filter_insert, hst]
    by_cases hbad : Bad θ ε a
    · rw [if_pos hbad, card_insert_of_notMem hnot, ← hb]
      obtain ⟨j, hj1, hj2, hj3⟩ := hesc a
      have hfe := (firstEsc_spec θ ⟨j, hj1, hj3⟩).2.2 j hj1 hj3
      have hfe' : ((firstEsc θ a + 1 : ℕ) : ℝ) ≤ 2 * a + C + 1 := by
        have : firstEsc θ a + 1 ≤ 2 * a + C + 1 := by omega
        exact_mod_cast this
      rw [pow_succ, pow_succ]
      nlinarith
    · rw [if_neg hbad, ← hb]
      unfold Bad at hbad
      push Not at hbad
      obtain ⟨j, hj1, hj2, hj3⟩ := hbad
      have hfe := (firstEsc_spec θ ⟨j, hj1, hj3⟩).2.2 j hj1 hj3
      have hc : (⌈ε * a⌉₊ : ℝ) < ε * a + 1 := Nat.ceil_lt_add_one (by positivity)
      have hfe' : ((firstEsc θ a + 1 : ℕ) : ℝ) ≤ a + ⌈ε * a⌉₊ := by
        have : firstEsc θ a + 1 ≤ a + ⌈ε * a⌉₊ := by omega
        exact_mod_cast this
      rw [pow_succ]
      have h1e : (0 : ℝ) ≤ 1 + ε := by linarith
      have := mul_le_mul_of_nonneg_left ih h1e
      nlinarith

end Schedule

theorem cast_theta (P h j : ℕ) :
    ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) = 4 ^ j * ((h : ℝ) / (P * √2)) := by
  push_cast; ring

/-- `escape_block` in the schedule's form. -/
theorem hesc_of (P h C : ℕ) (hP : 0 < P) (hh : 0 < h) (hC : P * (h + P) ≤ 2 * 4 ^ C) :
    ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * ((h : ℝ) / (P * √2))) := fun a => by
  obtain ⟨j, h1, h2, h3⟩ := escape_block P h a C hP hh hC
  exact ⟨j, h1, h2, by rwa [cast_theta] at h3⟩

open Classical in
/-- **At most `N(ε)` bad blocks**, for every `h` and `P`, once `4^B` passes the thresholds. -/
theorem bad_count {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hLN : LinesAt ε N) :
    ∀ P h C B t : ℕ, 0 < P → 0 < h → P * (h + P) ≤ 2 * 4 ^ C → 0 < B →
      4 * ((h : ℝ) + P) < 4 ^ B → (2 : ℝ) ^ (4 / ε) < 4 ^ B →
      ((range t).filter fun i =>
        Bad ((h : ℝ) / (P * √2)) ε (sched ((h : ℝ) / (P * √2)) B i)).card ≤ N := by
  intro P h C B t hP hh hC hB hT1 hT2
  have hN := hLN
  set θ : ℝ := (h : ℝ) / (P * √2) with hθ
  have hesc := hesc_of P h C hP hh hC
  set bads := (range t).filter fun i => Bad θ ε (sched θ B i) with hbads
  let pair : ℕ → ℤ × ℕ := fun i => (round ((4 : ℝ) ^ sched θ B i * θ), 2 * sched θ B i)
  let val : ℤ × ℕ → ℝ := fun s => (s.1 : ℝ) / 2 ^ s.2
  have h4 : ∀ n : ℕ, (2 : ℝ) ^ (2 * n) = 4 ^ n := fun n => by rw [pow_mul]; norm_num
  have hS : ∀ s ∈ bads.image pair, 4 * ((h : ℝ) + P) < 2 ^ s.2 ∧ (2 : ℝ) ^ (4 / ε) < 2 ^ s.2 ∧
      |(h : ℝ) / (P * √2) - s.1 / 2 ^ s.2| * ((2 : ℝ) ^ s.2) ^ (1 + ε) ≤ 1 := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    have hbad := (mem_filter.1 hi).2
    have hBa : B ≤ sched θ B i := sched_mono hesc B (Nat.zero_le i)
    have h4B : (4 : ℝ) ^ B ≤ 4 ^ sched θ B i := pow_le_pow_right₀ (by norm_num) hBa
    refine ⟨?_, ?_, ?_⟩
    · show _ < (2 : ℝ) ^ (2 * sched θ B i); rw [h4]; linarith
    · show _ < (2 : ℝ) ^ (2 * sched θ B i); rw [h4]; linarith
    · exact bad_approx hε (by omega) hbad
  have hcard := hN h P hh hP _ hS
  rw [image_image] at hcard
  have hinj : Set.InjOn (val ∘ pair) bads := by
    intro i hi i' hi' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact bad_distinct hesc hε hlt (mem_filter.1 hi').2 heq
    · exact bad_distinct hesc hε hlt (mem_filter.1 hi).2 heq.symm
  rwa [card_image_of_injOn hinj] at hcard

/-- **Per-frequency Fourier bound on a shared window `[B, U)`.** -/
theorem coef_lines {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hLN : LinesAt ε N) :
    ∀ P h C B t U : ℕ, 0 < P → 0 < h → P * (h + P) ≤ 2 * 4 ^ C → 0 < B →
      4 * ((h : ℝ) + P) < 4 ^ B → (2 : ℝ) ^ (4 / ε) < 4 ^ B →
      2 ^ N * (1 + ε) ^ t * (B + (C + 1 + 1 / ε)) ≤ U + (C + 1 + 1 / ε) →
      ‖∑ S ∈ (Ico B U).powerset, ee (h * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ (Ico B U).card * (15 / 16) ^ t := by
  classical
  have hN := bad_count hε hLN
  intro P h C B t U hP hh hC hB hT1 hT2 hU
  set θ : ℝ := (h : ℝ) / (P * √2) with hθ
  have hesc := hesc_of P h C hP hh hC
  have hmono := sched_mono hesc B
  -- the schedule ends inside the window
  have hg := sched_growth hesc hε B t
  have hcnt := hN P h C B t hP hh hC hB hT1 hT2
  have hpow : (2 : ℝ) ^ ((range t).filter fun i => Bad θ ε (sched θ B i)).card ≤ 2 ^ N :=
    pow_le_pow_right₀ (by norm_num) hcnt
  have hpos : (0 : ℝ) ≤ (1 + ε) ^ t * (B + (C + 1 + 1 / ε)) := by positivity
  have hatU : sched θ B t ≤ U := by
    have : (sched θ B t : ℝ) ≤ U := by
      have := mul_le_mul_of_nonneg_right hpow hpos
      nlinarith
    exact_mod_cast this
  have hBat : B ≤ sched θ B t := hmono (Nat.zero_le t)
  have e0 : ∀ S : Finset ℕ, (h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e0]
  rw [prod_formula, norm_prod, Nat.card_Ico, ← prod_Ico_consecutive _ hBat hatU]
  -- every block of the schedule escapes
  have hall : (range t).filter (Esc P h (sched θ B)) = range t := by
    refine filter_true_of_mem fun i _ => ?_
    obtain ⟨h1, h2, -⟩ := firstEsc_spec θ (exists_esc hesc (sched θ B i))
    exact ⟨firstEsc θ (sched θ B i), h1, Nat.lt_succ_self _, by rwa [cast_theta]⟩
  have h1 := coef_bound_count P h (sched θ B) hmono t
  rw [hall, card_range] at h1
  have h2 := block_trivial P h (sched θ B t) U
  calc (∏ j ∈ Ico B (sched θ B t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
        ∏ j ∈ Ico (sched θ B t) U, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
      ≤ (2 ^ (sched θ B t - B) * (15 / 16) ^ t) * 2 ^ (U - sched θ B t) :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ (U - B) * (15 / 16) ^ t := by
        rw [show U - B = (sched θ B t - B) + (U - sched θ B t) by omega, pow_add]; ring

/-- **Effective-constant witness, conditional on `BugeaudEvertseLines`**: the conclusion of
`EffectiveWitness.witness_params` with `F < 4^U`, for any `U` with
`2^N (1 + ε)^t (B + K) ≤ U + K`, `K = C + 1 + 1/ε`. -/
theorem witness_lines {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hLN : LinesAt ε N) :
    ∀ P m B C H t U : ℕ, 0 < P → 0 < H → P * (H + P) ≤ 2 * 4 ^ C → 0 < B →
      4 * ((H : ℝ) + P) ≤ 4 ^ B → (2 : ℝ) ^ (4 / ε) < 4 ^ B →
      2 ^ N * (1 + ε) ^ t * (B + (C + 1 + 1 / ε)) ≤ U + (C + 1 + 1 / ε) →
      2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) < 1 →
      ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ U ∧ 0 < y ∧
        (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  have hN := coef_lines hε hLN
  intro P m B C H t U hP hH hC hB hT1 hT2 hU hbal
  obtain ⟨S, hS, hdn⟩ := fejerTransfer (Ico B U)
    (fun j => ((4 ^ j : ℕ) : ℝ) / (P * √2)) H ((15 / 16 : ℝ) ^ t)
    (1 / (8 * √2 * 2 ^ m * P)) ((1 - 1 / (4 * 2 ^ m * √2) / 2) / P) hH (by positivity)
    (by positivity) (fun h h1 hlt => by
      have hC' : P * (h + P) ≤ 2 * 4 ^ C :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hC
      have hhH : (h : ℝ) < H := by exact_mod_cast hlt
      exact hN P h C B t U hP (by omega) hC' hB (by linarith) hT2 hU) hbal
  exact EffectiveWitness.witness_of_hit P m B U hP S hS hdn

/-- **Closed form** (conditional on `BugeaudEvertseLines`).  With `L = log₂ P + 1`,
`C = m + 4 + 2L`, `t = 11(11 + 2m + 2L)`, any `B ≥ m + 2L + 6 + ⌈2/ε⌉`, there is a witness
`F ≥ 4^B` with `log₄ F < U ≤ 2^N (1 + ε)^t (B + C + 1 + 1/ε) + 1`, `N = beCount ε`, the
published (5.13) count, appearing literally in the statement.  Bit length
`2^(N(ε)) (2^m P)^(22 log₂(1 + ε)) O(B + 1/ε)`, against
`EffectiveWitness.witness_explicit`'s `(2^m P)^22`. -/
theorem witness_lines_explicit (hBE : BugeaudEvertseLines) {ε : ℝ} (hε : 0 < ε) :
    ∀ P m B : ℕ, 0 < P → m + 2 * (Nat.log 2 P + 1) + 6 + ⌈2 / ε⌉₊ ≤ B →
      ∃ F y U : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ U ∧
        (U : ℝ) ≤ 2 ^ beCount ε * (1 + ε) ^ (11 * (11 + 2 * m + 2 * (Nat.log 2 P + 1))) *
          (B + ((m + 4 + 2 * (Nat.log 2 P + 1) : ℕ) + 1 + 1 / ε)) + 1 ∧
        0 < y ∧ (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧
        (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  have hN := witness_lines hε (hBE ε hε)
  intro P m B hP hB
  set L := Nat.log 2 P + 1 with hL
  set H := 128 * 4 ^ m * P ^ 2 with hHdef
  set C := m + 4 + 2 * L with hCdef
  set t := 11 * (11 + 2 * m + 2 * L) with ht
  set K : ℝ := (C : ℝ) + 1 + 1 / ε with hK
  set X : ℝ := 2 ^ beCount ε * (1 + ε) ^ t * (B + K) with hX
  have hP3 := EffectiveWitness.pow_cube_le P
  have hP2 : P ^ 2 ≤ 4 ^ L := by
    have := EffectiveWitness.sq_le_four_pow P
    rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
  have hPH : P ≤ H := by
    rw [hHdef]
    have : P ≤ P ^ 2 := by nlinarith
    have : 1 ≤ 128 * 4 ^ m := by have := Nat.one_le_pow m 4 (by norm_num); omega
    nlinarith
  have hC : P * (H + P) ≤ 2 * 4 ^ C := by
    calc P * (H + P) ≤ P * (2 * H) := Nat.mul_le_mul_left _ (by omega)
      _ = 256 * 4 ^ m * P ^ 3 := by rw [hHdef]; ring
      _ ≤ 256 * 4 ^ m * 4 ^ (2 * L) := Nat.mul_le_mul_left _ hP3
      _ ≤ 2 * 4 ^ C := by
          rw [hCdef, pow_add, pow_add]
          nlinarith [Nat.zero_le (4 ^ m * 4 ^ (2 * L))]
  have hT1 : 4 * ((H : ℝ) + P) ≤ 4 ^ B := by
    have hn : 4 * (H + P) ≤ 4 ^ B := by
      calc 4 * (H + P) ≤ 8 * H := by omega
        _ ≤ 1024 * 4 ^ m * 4 ^ L := by rw [hHdef]; nlinarith [Nat.zero_le (4 ^ m)]
        _ = 4 ^ (m + L + 5) := by rw [pow_add, pow_add]; norm_num; ring
        _ ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hn
  have hT2 : (2 : ℝ) ^ (4 / ε) < 4 ^ B := by
    have e1 : (2 : ℝ) ^ (4 / ε) = (4 : ℝ) ^ (2 / ε) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [e1, ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have := Nat.le_ceil (2 / ε)
    have hB' : ((m + 2 * L + 6 + ⌈2 / ε⌉₊ : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
    push_cast at hB'
    linarith
  have hX0 : 0 ≤ X := by positivity
  set U := ⌈X⌉₊ with hU
  have hUX : X ≤ U := Nat.le_ceil X
  have hUle : (U : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨F, y, hfib, hBF, hFU, hy, hk, hlo, hhi⟩ :=
    hN P m B C H t U hP (by positivity) hC (by omega) hT1 hT2 (by linarith)
      (by simpa [hHdef] using RidoutEscape.hbal_explicit P m hP)
  exact ⟨F, y, U, hfib, hBF, hFU, by linarith, hy, hk, hlo, hhi⟩

end NormalNumbers.SqrtTwoRoutes.RidoutLines
