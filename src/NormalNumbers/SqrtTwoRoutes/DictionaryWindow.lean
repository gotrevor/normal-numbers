/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicBlocks

/-!
# Zero-entropy forbidden dictionaries appear in every multiplicative window

A generalization of `LocalDisjunction.algebraic_disj`, consuming an
actual dictionary `F : List (List ℕ)` and a checkable graph certificate.

**De Bruijn presentation** (order `k ≥ 1`).  A state is a code `u < 2^k` of `k` consecutive digits,
least significant bit = earliest digit (`code d i k = Σ_{t<k} d(i+t) 2^t`).  An edge is a code
`c < 2^(k+1)` of `k+1` digits, from `c % 2^k` to `c / 2`.  `Allowed F k c`: no word of `F` that fits
occurs inside the `k+1` digits of `c` (longer words are not checked, which only weakens the
certificate, never soundness).

**Certificate** `Cert F k R ρ` (decidable): `ρ u < R` for every state; `ρ` does not decrease along
allowed edges; and no state has two allowed successors of its own rank.  Such `ρ` exists iff every
strongly connected component of the allowed graph is a single cycle or trivial (zero entropy);
only the soundness direction is used and proved.

* `code` API: `code_bit`, `code_succ_top`, `code_mod`, `code_div`, `code_lt`.
* `PerSeq d p s s'` and the tiling predicate `Tiling d P M a b` (`[a, b)` split into `≤ M` blocks,
  each `p`-periodic with `1 ≤ p ≤ P`); `Tiling.weaken`, `Tiling.append`.
* `stretch_tiling`: a deterministic state stretch is a short prefix plus one periodic block.
* `decomp`: monotone ranks with `< R` levels and determinism at equal rank give `Tiling (2R)`.
* **`dictionary_tiling`**: `Cert F k R ρ`, `1 ≤ k`, no word of `F` STARTING in `[n, E)`,
  `n + k ≤ E` ⟹ the digits of `x` on `[n, E)` tile into `2R + 1` blocks with periods `≤ 2^k`
  (the `+1` is the boundary tail `[E - k + 1, E)`).
* `tiling_bound`: `Tiling M a b` ⟹ `b + K ≤ (e+1)^M (a + K)` under `Sep x C e`.
* **`dictionary_window`**: `Cert F k R ρ`, `1 ≤ k`, `x` algebraic irrational ⟹ `∃ A B, ∀ n, ∃ i`,
  `n ≤ i < A n + B`, some `w ∈ F` STARTS at `i` (it may extend past `A n + B`).
* `hundred_cert` (by `decide`), **`hundred_window`**: `{11, 100}` re-derived.
* **`no_cert_eleven`**: control - the singleton `{11}` (positive entropy) has NO certificate at any
  order `k` and any `ρ` (cycle `0 → 2^(k-1) → … → 1 → 0` plus the loop at `0`).

Scope.  Elementary: Liouville per periodic block plus chaining, and finite-graph combinatorics; no
novelty claimed.  The window is multiplicative with `A = (e+1)^(2R+1)`; `DisjunctiveWindowGuard`
shows no uniform `O(1)` gap is possible for disjunctive `x`.  Nothing about positive-entropy
dictionaries, in particular nothing about `11` alone.
-/

namespace NormalNumbers.SqrtTwoRoutes.DictionaryWindow

open NormalNumbers NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence
  NormalNumbers.SqrtTwoRoutes.PeriodicBlocks

/-! ## Codes of digit windows -/

/-- `code d i m = Σ_{t<m} d(i+t) 2^t`. -/
def code (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, m + 1 => d i + 2 * code d (i + 1) m

section code
variable {d : ℕ → ℕ} (hd : ∀ j, d j < 2)
include hd

lemma code_lt : ∀ i m, code d i m < 2 ^ m
  | _, 0 => by simp [code]
  | i, m + 1 => by
    have := code_lt (i + 1) m; have := hd i
    simp only [code, pow_succ]; omega

lemma code_bit : ∀ i m t, t < m → code d i m / 2 ^ t % 2 = d (i + t)
  | _, 0, _, h => absurd h (by omega)
  | i, m + 1, 0, _ => by have := hd i; simp only [code, pow_zero, Nat.div_one, add_zero]; omega
  | i, m + 1, t + 1, h => by
    have ih := code_bit (i + 1) m t (by omega)
    have := hd i
    have hdiv : (d i + 2 * code d (i + 1) m) / 2 ^ (t + 1) = code d (i + 1) m / 2 ^ t := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        show (d i + 2 * code d (i + 1) m) / 2 = code d (i + 1) m by omega]
    simp only [code]; rw [hdiv, ih, show i + (t + 1) = i + 1 + t by ring]

omit hd in
lemma code_succ_top : ∀ i m, code d i (m + 1) = code d i m + 2 ^ m * d (i + m)
  | i, 0 => by simp [code]
  | i, m + 1 => by
    have ih := code_succ_top (i + 1) m
    simp only [code] at ih ⊢
    rw [ih, show i + 1 + m = i + (m + 1) by ring, pow_succ]; ring

lemma code_mod (i k : ℕ) : code d i (k + 1) % 2 ^ k = code d i k := by
  rw [code_succ_top, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (code_lt hd i k)]

lemma code_div (i k : ℕ) : code d i (k + 1) / 2 = code d (i + 1) k := by
  have := hd i; simp only [code]; omega

lemma code_mod_two (i k : ℕ) (hk : 1 ≤ k) : code d i k % 2 = d i := by
  have := code_bit hd i k 0 (by omega); simpa using this

end code

/-! ## The certificate -/

/-- No word of `F` that fits occurs inside the `k+1` digits of the edge code `c`. -/
def Allowed (F : List (List ℕ)) (k c : ℕ) : Prop :=
  ∀ w ∈ F, ∀ t < k + 2, t + w.length ≤ k + 1 →
    ¬ ∀ j (hj : j < w.length), c / 2 ^ (t + j) % 2 = w[j]

instance (F : List (List ℕ)) (k c : ℕ) : Decidable (Allowed F k c) := by
  unfold Allowed; infer_instance

/-- **The zero-entropy certificate**: ranks below `R`, monotone along allowed edges, and at most
one allowed successor of equal rank per state. -/
def Cert (F : List (List ℕ)) (k R : ℕ) (ρ : ℕ → ℕ) : Prop :=
  (∀ u < 2 ^ k, ρ u < R) ∧
  (∀ c < 2 ^ (k + 1), Allowed F k c → ρ (c % 2 ^ k) ≤ ρ (c / 2)) ∧
  (∀ u < 2 ^ k, ¬ (Allowed F k u ∧ ρ (u / 2) = ρ u ∧
      Allowed F k (u + 2 ^ k) ∧ ρ ((u + 2 ^ k) / 2) = ρ u))

instance (F : List (List ℕ)) (k R : ℕ) (ρ : ℕ → ℕ) : Decidable (Cert F k R ρ) := by
  unfold Cert; infer_instance

/-- The deterministic equal-rank successor. -/
def succF (F : List (List ℕ)) (k : ℕ) (ρ : ℕ → ℕ) (u : ℕ) : ℕ :=
  if Allowed F k u ∧ ρ (u / 2) = ρ u then u / 2 else (u + 2 ^ k) / 2

/-! ## Tilings by periodic blocks -/

/-- `d j = d (j + p)` whenever `s ≤ j`, `j + p < s'`. -/
def PerSeq (d : ℕ → ℕ) (p s s' : ℕ) : Prop := ∀ j, s ≤ j → j + p < s' → d j = d (j + p)

/-- `[a, b)` splits into at most `M` blocks, each `p`-periodic for some `1 ≤ p ≤ P`. -/
inductive Tiling (d : ℕ → ℕ) (P : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (M a : ℕ) : Tiling d P M a a
  | cons {M a c b p : ℕ} : 1 ≤ p → p ≤ P → PerSeq d p a c → Tiling d P M c b →
      Tiling d P (M + 1) a b

lemma Tiling.weaken {d : ℕ → ℕ} {P M a b : ℕ} (h : Tiling d P M a b) (m : ℕ) :
    Tiling d P (M + m) a b := by
  induction h with
  | nil M a => exact Tiling.nil _ _
  | cons h1 h2 h3 _ ih => rw [show _ + 1 + m = (_ + m) + 1 by ring]; exact Tiling.cons h1 h2 h3 ih

lemma Tiling.append {d : ℕ → ℕ} {P M M' a c b : ℕ} (h : Tiling d P M a c)
    (h' : Tiling d P M' c b) : Tiling d P (M + M') a b := by
  induction h with
  | nil M a => rw [add_comm]; exact h'.weaken M
  | cons h1 h2 h3 _ ih =>
    rw [show _ + 1 + M' = (_ + M') + 1 by ring]; exact Tiling.cons h1 h2 h3 (ih h')

/-- A short block is periodic (vacuously). -/
lemma Tiling.short {d : ℕ → ℕ} {P a b : ℕ} (hP : b - a ≤ P) (hP1 : 1 ≤ P) (hab : a ≤ b) :
    Tiling d P 1 a b := by
  have h1 := le_max_left (b - a) 1
  have h2 : max (b - a) 1 ≤ P := max_le hP hP1
  refine Tiling.cons (p := max (b - a) 1) (c := b) (le_max_right _ _) h2
    (fun j hj1 hj2 => absurd hj2 (by omega)) (Tiling.nil _ _)

/-! ## Deterministic stretches -/

/-- Pigeonhole: a deterministic stretch of states below `N` is periodic after `≤ N` steps. -/
lemma stretch_periodic (s f : ℕ → ℕ) {N a b : ℕ} (hN : 1 ≤ N)
    (hs : ∀ i, a ≤ i → i ≤ b → s i < N) (hf : ∀ i, a ≤ i → i < b → s (i + 1) = f (s i)) :
    ∃ u p, u ≤ N ∧ 1 ≤ p ∧ p ≤ N ∧ ∀ i, a + u ≤ i → i + p ≤ b → s (i + p) = s i := by
  by_cases hab : b < a + N
  · exact ⟨N, 1, le_rfl, le_rfl, hN, fun i hi1 hi2 => by omega⟩
  push Not at hab
  have hmaps : ∀ j ∈ Finset.range (N + 1), s (a + j) ∈ Finset.range N := by
    intro j hj; rw [Finset.mem_range] at hj ⊢; exact hs _ (by omega) (by omega)
  obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  rw [Finset.mem_range] at hj1 hj2
  wlog hlt : j1 < j2 generalizing j1 j2
  · exact this j2 hj2 j1 hj1 hne.symm heq.symm (by omega)
  refine ⟨j1, j2 - j1, by omega, by omega, by omega, ?_⟩
  intro i hi1 hi2
  obtain ⟨t, rfl⟩ : ∃ t, i = a + j1 + t := ⟨i - (a + j1), by omega⟩
  induction t with
  | zero => rw [show a + j1 + 0 + (j2 - j1) = a + j2 by omega, add_zero]; exact heq.symm
  | succ t ih =>
    have ih' := ih (by omega) (by omega)
    rw [show a + j1 + (t + 1) + (j2 - j1) = (a + j1 + t + (j2 - j1)) + 1 by omega,
      show a + j1 + (t + 1) = (a + j1 + t) + 1 by omega,
      hf _ (by omega) (by omega), hf _ (by omega) (by omega), ih']

/-- A deterministic stretch `[a, b]` of states gives a 2-block tiling of the digits on `[a, b+1)`. -/
lemma stretch_tiling (s f g d : ℕ → ℕ) {N a b : ℕ} (hN : 1 ≤ N)
    (hs : ∀ i, a ≤ i → i ≤ b → s i < N ∧ d i = g (s i))
    (hf : ∀ i, a ≤ i → i < b → s (i + 1) = f (s i)) :
    Tiling d N 2 a (b + 1) := by
  obtain ⟨u, p, hu, hp1, hpN, hper⟩ :=
    stretch_periodic s f hN (fun i h1 h2 => (hs i h1 h2).1) hf
  have hm1 := le_max_left u 1
  refine Tiling.cons (p := max u 1) (c := a + u) (le_max_right _ _) (max_le hu hN)
    (fun j hj1 hj2 => absurd hj2 (by omega)) ?_
  refine Tiling.cons (p := p) (c := b + 1) hp1 hpN (fun j hj1 hj2 => ?_) (Tiling.nil _ _)
  rw [(hs j (by omega) (by omega)).2, (hs (j + p) (by omega) (by omega)).2,
    hper j hj1 (by omega)]

/-- Ranks never drop along the path. -/
lemma rank_ge (s ρ : ℕ → ℕ) {a b : ℕ}
    (hm : ∀ i, a ≤ i → i < b → ρ (s i) ≤ ρ (s (i + 1))) :
    ∀ i, a ≤ i → i ≤ b → ρ (s a) ≤ ρ (s i) := by
  intro i hi1 hi2
  obtain ⟨t, rfl⟩ : ∃ t, i = a + t := ⟨i - a, by omega⟩
  induction t with
  | zero => simp
  | succ t ih => exact (ih (by omega) (by omega)).trans (hm _ (by omega) (by omega))

/-- **Rank decomposition**: `< R` levels above `ρ (s a)`, monotone, deterministic at equal
rank ⟹ `Tiling (2R)` of the digits on `[a, b+1)`. -/
theorem decomp (s f g d ρ : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ R a b, a ≤ b → (∀ i, a ≤ i → i ≤ b → ρ (s i) < ρ (s a) + R) →
      (∀ i, a ≤ i → i < b → ρ (s i) ≤ ρ (s (i + 1)) ∧
        (ρ (s (i + 1)) = ρ (s i) → s (i + 1) = f (s i))) →
      (∀ i, a ≤ i → i ≤ b → s i < N ∧ d i = g (s i)) →
      Tiling d N (2 * R) a (b + 1)
  | 0, a, b, _, hR, _, _ => absurd (hR a le_rfl (by omega)) (by omega)
  | R + 1, a, b, hab, hR, hstep, hs => by
    have hge := rank_ge s ρ (fun i h1 h2 => (hstep i h1 h2).1)
    classical
    by_cases hex : ∃ i, a < i ∧ i ≤ b ∧ ρ (s i) ≠ ρ (s a)
    · set c := Nat.find hex
      obtain ⟨hc1, hc2, hc3⟩ := Nat.find_spec hex
      have hbefore : ∀ i, a ≤ i → i < c → ρ (s i) = ρ (s a) := by
        intro i hi1 hi2
        by_contra hne
        rcases Nat.eq_or_lt_of_le hi1 with h | h
        · exact hne (by rw [h])
        · exact Nat.find_min hex hi2 ⟨h, by omega, hne⟩
      have h1 : Tiling d N 2 a (c - 1 + 1) := by
        refine stretch_tiling s f g d hN (fun i h1 h2 => hs i h1 (by omega)) fun i h1 h2 => ?_
        have hr1 := hbefore i h1 (by omega)
        have hr2 := hbefore (i + 1) (by omega) (by omega)
        exact (hstep i h1 (by omega)).2 (by rw [hr1, hr2])
      have hgt : ρ (s a) < ρ (s c) := lt_of_le_of_ne (hge c (by omega) hc2) (Ne.symm hc3)
      have h2 := decomp s f g d ρ hN R c b hc2
        (fun i h1 h2 => by have := hR i (by omega) h2; have := hge c (by omega) hc2; omega)
        (fun i h1 h2 => hstep i (by omega) h2) (fun i h1 h2 => hs i (by omega) h2)
      rw [show c - 1 + 1 = c by omega] at h1
      have := h1.append h2
      rwa [show 2 + 2 * R = 2 * (R + 1) by ring] at this
    · push Not at hex
      have h1 := stretch_tiling s f g d hN (b := b) (fun i h1 h2 => hs i h1 h2) fun i h1 h2 => by
        refine (hstep i h1 h2).2 ?_
        rw [hex (i + 1) (by omega) (by omega)]
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · rw [h]
        · rw [hex i h (by omega)]
      have := h1.weaken (2 * R)
      rwa [show 2 + 2 * R = 2 * (R + 1) by ring] at this

/-! ## Dictionaries -/

/-- The digit sequence of `x`. -/
noncomputable def dig (x : ℝ) (j : ℕ) : ℕ := digitOf 2 (Int.fract x) j

lemma dig_lt (x : ℝ) (j : ℕ) : dig x j < 2 := Nat.mod_lt _ (by norm_num)

/-- An edge with no `F`-start among its `k + 1` positions is allowed. -/
lemma allowed_of_avoid {F : List (List ℕ)} {x : ℝ} {k i : ℕ}
    (h : ∀ w ∈ F, ∀ t ≤ k, ¬ OccursAt 2 x w (i + t)) :
    Allowed F k (code (dig x) i (k + 1)) := by
  intro w hw t ht htw hall
  by_cases hlen : w.length = 0
  · exact h w hw 0 (by omega) fun j hj => absurd hj (by omega)
  refine h w hw t (by omega) fun j hj => ?_
  have := hall j hj
  rw [code_bit (dig_lt x) i (k + 1) (t + j) (by omega)] at this
  rw [← this, add_assoc]; rfl

/-- **Dictionary tiling**: the digits on `[n, E)` with no start of an `F`-word tile into
`2R + 1` blocks with periods `≤ 2^k`. -/
theorem dictionary_tiling {F : List (List ℕ)} {k R : ℕ} {ρ : ℕ → ℕ} (hc : Cert F k R ρ)
    (hk : 1 ≤ k) (x : ℝ) {n E : ℕ} (hE : n + k ≤ E)
    (hav : ∀ w ∈ F, ∀ i, n ≤ i → i < E → ¬ OccursAt 2 x w i) :
    Tiling (dig x) (2 ^ k) (2 * R + 1) n E := by
  obtain ⟨hR, hmono, hdet⟩ := hc
  have hd := dig_lt x
  set s := fun i => code (dig x) i k
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hstep : ∀ i, n ≤ i → i < E - k → ρ (s i) ≤ ρ (s (i + 1)) ∧
      (ρ (s (i + 1)) = ρ (s i) → s (i + 1) = succF F k ρ (s i)) := by
    intro i hi1 hi2
    have hal := allowed_of_avoid (F := F) (x := x) (k := k) (i := i)
      fun w hw t ht => hav w hw (i + t) (by omega) (by omega)
    have hlt := code_lt hd i (k + 1)
    have hm := hmono _ hlt hal
    rw [code_mod hd, code_div hd] at hm
    refine ⟨hm, fun heq => ?_⟩
    have htop := code_succ_top (d := dig x) i k
    have hdiv := code_div hd i k
    have hdi := hd (i + k)
    show code (dig x) (i + 1) k = succF F k ρ (code (dig x) i k)
    unfold succF
    rcases (by omega : dig x (i + k) = 0 ∨ dig x (i + k) = 1) with h0 | h1
    · rw [h0, mul_zero, add_zero] at htop
      rw [htop] at hal hdiv
      rw [if_pos ⟨hal, by rw [hdiv]; exact heq⟩, hdiv]
    · rw [h1, mul_one] at htop
      rw [htop] at hal hdiv
      have hu : code (dig x) i k < 2 ^ k := code_lt hd i k
      have hnot := hdet _ hu
      rw [if_neg (fun hc => hnot ⟨hc.1, hc.2, hal, by rw [hdiv]; exact heq⟩), hdiv]
  have h1 : Tiling (dig x) (2 ^ k) (2 * R) n (E - k + 1) :=
    decomp s (succF F k ρ) (· % 2) (dig x) ρ hN R n (E - k) (by omega)
      (fun i _ _ => by
        show ρ (code (dig x) i k) < ρ (code (dig x) n k) + R
        have := hR _ (code_lt hd i k); omega) hstep
      (fun i _ _ => ⟨code_lt hd i k, (code_mod_two hd i k hk).symm⟩)
  have h2 : Tiling (dig x) (2 ^ k) 1 (E - k + 1) E :=
    Tiling.short (by have := Nat.lt_two_pow_self (n := k); omega) hN (by omega)
  exact h1.append h2

/-- **Chaining over a tiling** (digits of `x`, `Sep x C e`, `e ≥ 1`). -/
theorem tiling_bound {x C : ℝ} {e L P : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C) (he : 1 ≤ e)
    (hsep : Sep x C e) {M a b : ℕ} (h : Tiling (dig x) P M a b) :
    b + ((e + 1) * P + L) ≤ (e + 1) ^ M * (a + ((e + 1) * P + L)) := by
  induction h with
  | nil M a => exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  | @cons M a c b p h1 h2 h3 _ ih =>
    have hb := block_bound hC hL hsep h1 (s := a) (s' := c) h3
    set K := (e + 1) * P + L
    have hstep : c + K ≤ (e + 1) * (a + K) := by
      have e1 : (a + p) * e ≤ a * e + P * e := by
        rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right e h2) _
      have e2 : (e + 1) * (a + K) = a * e + a + (e * K + K) := by ring
      have e3 : K ≤ e * K := Nat.le_mul_of_pos_left K (by omega)
      have e4 : P + P * e + L ≤ K := by simp only [K]; nlinarith
      omega
    calc b + K ≤ (e + 1) ^ M * (c + K) := ih
      _ ≤ (e + 1) ^ M * ((e + 1) * (a + K)) := Nat.mul_le_mul_left _ hstep
      _ = (e + 1) ^ (M + 1) * (a + K) := by ring

/-- **The separation-only form** of `dictionary_window`: the only arithmetic input is
`Sep x C e` (`|q x - p| ≥ C / q^e`), for any `e ≥ 1`.  In particular every badly approximable `x`
(`e = 1`) qualifies; algebraicity enters only through Liouville's `sep_of_algebraic`. -/
theorem dictionary_window_sep {F : List (List ℕ)} {k R : ℕ} {ρ : ℕ → ℕ} (hc : Cert F k R ρ)
    (hk : 1 ≤ k) {x C : ℝ} {e : ℕ} (hC : 0 < C) (he : 1 ≤ e) (hsep : Sep x C e) :
    ∃ A B : ℕ, ∀ n : ℕ, ∃ i, n ≤ i ∧ i < A * n + B ∧ ∃ w ∈ F, OccursAt 2 x w i := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / C) (by norm_num : (1 : ℝ) < 2)
  have hl : 1 ≤ (2 : ℝ) ^ L * C := ((div_lt_iff₀ hC).mp hL).le
  refine ⟨(e + 1) ^ (2 * R + 1), (e + 1) ^ (2 * R + 1) * ((e + 1) * 2 ^ k + L) + k + 1,
    fun n => ?_⟩
  by_contra hno
  push Not at hno
  have hA : 1 ≤ (e + 1) ^ (2 * R + 1) := Nat.one_le_pow _ _ (by omega)
  have hE : n + k ≤ (e + 1) ^ (2 * R + 1) * n +
      ((e + 1) ^ (2 * R + 1) * ((e + 1) * 2 ^ k + L) + k + 1) := by
    have := Nat.le_mul_of_pos_left n hA; omega
  have ht := dictionary_tiling hc hk x hE fun w hw i hi1 hi2 hocc => hno i hi1 hi2 w hw hocc
  have := tiling_bound hC hl he hsep ht
  have e1 : (e + 1) ^ (2 * R + 1) * (n + ((e + 1) * 2 ^ k + L)) =
      (e + 1) ^ (2 * R + 1) * n + (e + 1) ^ (2 * R + 1) * ((e + 1) * 2 ^ k + L) := by ring
  omega

/-- **Zero-entropy dictionaries in every multiplicative window.**  If `F` has a certificate at
order `k ≥ 1`, every algebraic irrational `x` has `A B` such that some word of `F` STARTS in every
`[n, A n + B)`. -/
theorem dictionary_window {F : List (List ℕ)} {k R : ℕ} {ρ : ℕ → ℕ} (hc : Cert F k R ρ)
    (hk : 1 ≤ k) {x : ℝ} (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ A B : ℕ, ∀ n : ℕ, ∃ i, n ≤ i ∧ i < A * n + B ∧ ∃ w ∈ F, OccursAt 2 x w i := by
  obtain ⟨C, hC, e, he, hsep⟩ := sep_of_algebraic hx ha
  exact dictionary_window_sep hc hk hC he hsep

/-! ## `{11, 100}` and the positive-entropy control `{11}` -/

/-- Ranks for `{11, 100}` at order `2`: `00 ↦ 0`, the 2-cycle `{10, 01} ↦ 1` (`11` unused). -/
def rankHundred : ℕ → ℕ := fun u => if u = 1 ∨ u = 2 then 1 else 0

theorem hundred_cert : Cert [[1, 1], [1, 0, 0]] 2 2 rankHundred := by decide

/-- `LocalDisjunction.algebraic_disj` re-derived from the dictionary theorem. -/
theorem hundred_window {x : ℝ} (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ A B : ℕ, ∀ n : ℕ, ∃ i, n ≤ i ∧ i < A * n + B ∧
      (OccursAt 2 x [1, 1] i ∨ OccursAt 2 x [1, 0, 0] i) := by
  obtain ⟨A, B, h⟩ := dictionary_window hundred_cert (by norm_num) hx ha
  refine ⟨A, B, fun n => ?_⟩
  obtain ⟨i, h1, h2, w, hw, hocc⟩ := h n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨i, h1, h2, Or.inl hocc⟩
  · exact ⟨i, h1, h2, Or.inr hocc⟩

lemma bit_two_pow (j t : ℕ) : 2 ^ j / 2 ^ t % 2 = 1 ↔ j = t := by
  have h := @Nat.testBit_eq_decide_div_mod_eq t (2 ^ j)
  rw [Nat.testBit_two_pow] at h
  exact (decide_eq_decide.1 h).symm

/-- A code with no two adjacent set bits is allowed for `{11}`. -/
lemma allowed_eleven {k c : ℕ} (h : ∀ t, ¬ (c / 2 ^ t % 2 = 1 ∧ c / 2 ^ (t + 1) % 2 = 1)) :
    Allowed [[1, 1]] k c := by
  intro w hw t _ _ hall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  have h0 := hall 0 (by simp)
  have h1 := hall 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at h0 h1
  exact h t ⟨h0, h1⟩

lemma allowed_eleven_pow (k j : ℕ) : Allowed [[1, 1]] k (2 ^ j) :=
  allowed_eleven fun t ⟨h0, h1⟩ => by
    rw [bit_two_pow] at h0 h1; omega

lemma allowed_eleven_zero (k : ℕ) : Allowed [[1, 1]] k 0 :=
  allowed_eleven fun t ⟨h0, _⟩ => by simp at h0

/-- **Control**: the singleton `{11}` (positive entropy) has no certificate, at any order `k` and
for any ranks `ρ`: the loop at `0` and the cycle `0 → 2^(k-1) → … → 1 → 0` share the rank of `0`. -/
theorem no_cert_eleven (k R : ℕ) (ρ : ℕ → ℕ) : ¬ Cert [[1, 1]] k R ρ := by
  rintro ⟨-, hmono, hdet⟩
  rcases k with _ | K
  · refine hdet 0 (by norm_num) ⟨allowed_eleven_zero 0, rfl, ?_, rfl⟩
    simpa using allowed_eleven_pow 0 0
  · have hpow : ∀ j, j < K + 1 → 2 ^ j % 2 ^ (K + 1) = 2 ^ j := fun j hj =>
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hj)
    have hlt : ∀ j, j ≤ K + 1 → 2 ^ j < 2 ^ (K + 1 + 1) := fun j hj =>
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hdown : ∀ j, j ≤ K → ρ (2 ^ j) ≤ ρ 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        have := hmono (2 ^ 0) (hlt 0 (by omega)) (allowed_eleven_pow _ 0)
        rwa [hpow 0 (by omega), show (2 : ℕ) ^ 0 / 2 = 0 by norm_num] at this
      | succ j ih =>
        intro hj
        have := hmono (2 ^ (j + 1)) (hlt (j + 1) (by omega)) (allowed_eleven_pow _ (j + 1))
        rw [hpow (j + 1) (by omega), pow_succ, Nat.mul_div_cancel _ (by norm_num)] at this
        exact this.trans (ih (by omega))
    have hup := hmono (2 ^ (K + 1)) (hlt (K + 1) le_rfl) (allowed_eleven_pow _ (K + 1))
    rw [Nat.mod_self, pow_succ, Nat.mul_div_cancel _ (by norm_num)] at hup
    have heq : ρ (2 ^ K) = ρ 0 := le_antisymm (hdown K le_rfl) hup
    refine hdet 0 (by positivity) ⟨allowed_eleven_zero _, rfl, ?_, ?_⟩
    · rw [zero_add]; exact allowed_eleven_pow _ (K + 1)
    · rw [zero_add, pow_succ, Nat.mul_div_cancel _ (by norm_num), heq]

end NormalNumbers.SqrtTwoRoutes.DictionaryWindow
