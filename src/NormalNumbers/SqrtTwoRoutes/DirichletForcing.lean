/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord

/-!
# An explicit odd-multiplier ceiling from Dirichlet's theorem

**`dirichlet_forcing`**: for every binary word `W` of length `k`, put `L = 2^k`.  Every irrational
`x` has one odd `o ≤ L (2L + 1)` such that `W` occurs in the binary expansion of `o x` at
arbitrarily late positions.  The ceiling depends only on the length of `W`, and it is explicit,
unlike the ineffective bound `FurstenbergWord.exists_bound` for the powers-of-three menu.

**`all_triples_forced`**: applied to the linear de Bruijn word `deBruijn3 = 0001011100` (length
10, every three-bit word a factor), one odd `o ≤ 2^10 (2 · 2^10 + 1) = 2098176` carries all eight
three-bit words at arbitrarily late positions in `o x`.  This answers "all eight triples in one
member" for the odd-multiplier menu with an explicit size.

Proof of one hit (`dirichlet_hit`).  Let `y = 2^N x` and let `I` be the `W` cylinder
`[a/L, (a+1)/L)`.  Dirichlet gives `0 < d ≤ L` and an integer `j` with `e = d y - j`,
`0 < |e| ≤ 1/(L+1)` (nonzero because `y` is irrational).  Doubling `e` the least number of times
`s` with `|2^s e| ≥ 1/(2L)` gives `σ = 2^s e` with `1/(2L) ≤ |σ| < 1/L`.  The multiples `t σ`
walk in steps shorter than `|I|`, so some `t ≤ 2L` lands `t σ` in `I` modulo one (directly if
`σ > 0`, after adding one if `σ < 0`).  Then the fractional part of `t d 2^s y` lies in `I`.  Write
`t d = 2^v o` with `o` odd: the orbit point of `o x` at position `N + s + v` lies in `I`.  A
pigeonhole over the finitely many odd `o ≤ L (2L + 1)` then fixes one `o` arbitrarily late.

Scope.  The theorem is about general irrationals; nothing here is specific to `√2`.  The ceiling
is far from the known lower bound for the triple question: `TripleFloor.odd_triple_floor` gives an
irrational for which every odd `m ≤ 27` misses some three-bit word, so an odd menu forcing all
eight triples must reach at least `29`.
-/

namespace NormalNumbers.SqrtTwoRoutes.DirichletForcing

open NormalNumbers Set Filter

/-- A walk with step `τ ∈ [1/(2L), 1/L)` started at `0` lands in `(c, c + 1/L)` within
`2 L c + 1` steps. -/
theorem window_step (c τ L : ℝ) (hL : 0 < L) (hc : 0 ≤ c) (hτ1 : 1 / (2 * L) ≤ τ)
    (hτ2 : τ < 1 / L) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ 2 * L * c + 1 ∧ c < t * τ ∧ t * τ < c + 1 / L := by
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hq : 0 ≤ c / τ := div_nonneg hc hτ.le
  refine ⟨⌊c / τ⌋₊ + 1, by omega, ?_, ?_, ?_⟩
  · have hfl := Nat.floor_le hq
    have h2 : c / τ ≤ 2 * L * c := by
      rw [div_le_iff₀ hτ]
      have : 1 ≤ 2 * L * τ := by
        rw [div_le_iff₀ (by positivity)] at hτ1; linarith
      nlinarith
    push_cast; linarith
  · have hlt := Nat.lt_floor_add_one (c / τ)
    rw [div_lt_iff₀ hτ] at hlt
    push_cast; linarith
  · have hfl := Nat.floor_le hq
    have : (⌊c / τ⌋₊ : ℝ) * τ ≤ c := by
      have := mul_le_mul_of_nonneg_right hfl hτ.le
      rwa [div_mul_cancel₀ _ hτ.ne'] at this
    push_cast; linarith

/-- Doubling a small nonzero error the least number of times brings it into `[1/(2L), 1/L)`. -/
theorem scale_step (e L : ℝ) (hL : 0 < L) (he0 : 0 < |e|) (he : |e| < 1 / L) :
    ∃ s : ℕ, 1 / (2 * L) ≤ 2 ^ s * |e| ∧ 2 ^ s * |e| < 1 / L := by
  classical
  have hex : ∃ s : ℕ, 1 / (2 * L) ≤ 2 ^ s * |e| := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / (2 * L) / |e|) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ he0] at hs
    exact ⟨s, hs.le⟩
  obtain ⟨s, hs1, hmin⟩ : ∃ s : ℕ, 1 / (2 * L) ≤ 2 ^ s * |e| ∧
      ∀ s' < s, ¬ 1 / (2 * L) ≤ 2 ^ s' * |e| :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  refine ⟨s, hs1, ?_⟩
  cases s with
  | zero => simpa using he
  | succ s' =>
    have h := hmin s' (by omega)
    push Not at h
    have e2 : (1 : ℝ) / L = 2 * (1 / (2 * L)) := by field_simp
    rw [pow_succ, e2]
    nlinarith

/-- **One hit past any start**: an odd multiplier at most `L (2L + 1)`, `L = 2^|W|`, puts `W`
at some position `≥ N`. -/
theorem dirichlet_hit (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2 ^ W.length * (2 * 2 ^ W.length + 1) ∧
      ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n := by
  set k := W.length with hk
  set A : ℕ := blockNatVal 2 W with hA
  have hAlt : A < 2 ^ k := blockNatVal_lt 2 W hW
  set L : ℝ := (2 : ℝ) ^ k with hLdef
  have hL : 0 < L := by positivity
  have hAL : (A : ℝ) + 1 ≤ L := by
    have : A + 1 ≤ 2 ^ k := hAlt
    simp only [L]; exact_mod_cast this
  have hAL' : (A : ℝ) / L + 1 / L ≤ 1 := by
    rw [← add_div, div_le_one hL]; exact hAL
  have hA0 : 0 ≤ (A : ℝ) / L := by positivity
  -- Dirichlet at `y = 2^N x`
  obtain ⟨j, d, hd0, hdL, happ⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((2 : ℝ) ^ N * x) (n := 2 ^ k) (by positivity)
  set e : ℝ := (d : ℝ) * ((2 : ℝ) ^ N * x) - j with he
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have he0 : e ≠ 0 := by
    intro h
    apply hx
    refine ⟨(j : ℚ) / ((d : ℚ) * 2 ^ N), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linear_combination -h
  have hel : |e| < 1 / L := by
    have : (1 : ℝ) / (((2 ^ k : ℕ) : ℝ) + 1) < 1 / L := by
      push_cast; apply one_div_lt_one_div_of_lt hL; linarith
    linarith
  obtain ⟨s, hs1, hs2⟩ := scale_step e L hL (abs_pos.2 he0) hel
  set σ : ℝ := 2 ^ s * e with hσ
  have hσabs : |σ| = 2 ^ s * |e| := by
    simp only [σ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
  have hσ0 : σ ≠ 0 := mul_ne_zero (pow_ne_zero s two_ne_zero) he0
  -- a multiple of `σ` lands in the cylinder modulo one
  obtain ⟨t, r, ht1, htL, hmem⟩ : ∃ t : ℕ, ∃ r : ℤ, 1 ≤ t ∧ t ≤ 2 * 2 ^ k ∧
      (t : ℝ) * σ - r ∈ Ico ((A : ℝ) / L) (((A : ℝ) + 1) / L) := by
    have hsplit : ((A : ℝ) + 1) / L = A / L + 1 / L := add_div _ _ _
    have h2L : ((2 * 2 ^ k : ℕ) : ℝ) = 2 * L := by push_cast; rfl
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · rw [abs_of_neg hneg] at hσabs
      obtain ⟨t, ht1, htc, hlo, hhi⟩ := window_step (1 - ((A : ℝ) + 1) / L) (-σ) L hL
        (by rw [hsplit]; linarith) (by linarith) (by linarith)
      refine ⟨t, -1, ht1, ?_, ?_⟩
      · have hc : 2 * L * (1 - ((A : ℝ) + 1) / L) + 1 = 2 * L - 2 * A - 1 := by
          field_simp; ring
        have : (t : ℝ) ≤ 2 * L := by
          rw [hc] at htc; have : (0 : ℝ) ≤ A := by positivity
          linarith
        rw [← h2L] at this; exact_mod_cast this
      · rw [hsplit] at hlo hhi ⊢
        push_cast
        constructor <;> nlinarith
    · rw [abs_of_pos hpos] at hσabs
      obtain ⟨t, ht1, htc, hlo, hhi⟩ := window_step ((A : ℝ) / L) σ L hL hA0
        (by linarith) (by linarith)
      refine ⟨t, 0, ht1, ?_, ?_⟩
      · have hc : 2 * L * ((A : ℝ) / L) + 1 = 2 * A + 1 := by field_simp
        have : (t : ℝ) ≤ 2 * L := by rw [hc] at htc; linarith
        rw [← h2L] at this; exact_mod_cast this
      · rw [hsplit]
        push_cast
        constructor <;> linarith
  -- odd part of `t d`
  have hdn : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd0.le
  have hdk : d.toNat ≤ 2 ^ k := by omega
  have hn0 : t * d.toNat ≠ 0 := by
    apply Nat.mul_ne_zero (by omega); omega
  obtain ⟨v, o, hodd, hto⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcast : (t : ℝ) * d = 2 ^ v * o := by
    have := congrArg (Nat.cast : ℕ → ℝ) hto
    push_cast at this; rwa [hdn] at this
  refine ⟨o, hodd, ?_, N + s + v, by omega, ?_⟩
  · have h1 : o ≤ t * d.toNat := by
      rw [hto]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : t * d.toNat ≤ 2 * 2 ^ k * 2 ^ k := Nat.mul_le_mul htL hdk
    have h3 : 2 * 2 ^ k * 2 ^ k ≤ 2 ^ k * (2 * 2 ^ k + 1) := by nlinarith
    omega
  · apply (occursAt_iff_orbit_mem 2 le_rfl _ W hW (N + s + v)).2
    simp only [orbit, Nat.cast_ofNat]
    rw [← hA, ← hk, ← hLdef]
    have hfr : Int.fract ((o : ℝ) * x * 2 ^ (N + s + v)) = (t : ℝ) * σ - r := by
      rw [Int.fract_eq_iff]
      refine ⟨le_trans hA0 hmem.1, lt_of_lt_of_le hmem.2 (by rw [add_div]; linarith), ?_⟩
      refine ⟨t * 2 ^ s * j + r, ?_⟩
      push_cast
      simp only [σ, e, pow_add]
      linear_combination (x * 2 ^ N * 2 ^ s) * hcast.symm
    rw [hfr]; exact hmem

/-- **Explicit ceiling depending only on the word length**: one fixed odd `o ≤ L (2L + 1)`,
`L = 2^|W|`, carries `W` arbitrarily late in `o x`, for every irrational `x`. -/
theorem dirichlet_forcing (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2 ^ W.length * (2 * 2 ^ W.length + 1) ∧
      ∀ N, ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) W n := by
  classical
  set C := 2 ^ W.length * (2 * 2 ^ W.length + 1)
  -- pigeonhole over the finite menu, along arbitrarily late hits
  have hpig : ∃ o ∈ (Finset.range (C + 1)).filter Odd,
      ∃ᶠ n in atTop, OccursAt 2 ((o : ℝ) * x) W n := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ o ∈ (Finset.range (C + 1)).filter Odd,
        ¬ OccursAt 2 ((o : ℝ) * x) W n :=
      (eventually_all_finset _).2 fun o ho => hno o ho
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨o, hodd, hoC, n, hn, hocc⟩ := dirichlet_hit W hW hx N
    exact hN n hn o (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hodd⟩) hocc
  obtain ⟨o, ho, hfreq⟩ := hpig
  obtain ⟨hoC, hodd⟩ := Finset.mem_filter.1 ho
  exact ⟨o, hodd, by have := Finset.mem_range.1 hoC; omega, fun N => (frequently_atTop.1 hfreq) N⟩

/-- A linear binary de Bruijn word of order three: `0001011100`. -/
def deBruijn3 : List ℕ := [0, 0, 0, 1, 0, 1, 1, 1, 0, 0]

/-- Every three-bit word is a factor of `deBruijn3` (a finite check). -/
theorem deBruijn3_factor : ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
    ∃ i, i + 3 ≤ deBruijn3.length ∧ ∀ j (hj : j < T.length), deBruijn3[i + j]? = some T[j] := by
  intro T hT hd
  match T, hT with
  | [a, b, c], _ =>
    have ha : a < 2 := hd a (by simp)
    have hb : b < 2 := hd b (by simp)
    have hc : c < 2 := hd c (by simp)
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩

/-- An occurrence of a word carries every factor of it, shifted by the factor's offset. -/
theorem occursAt_of_factor {b : ℕ} {z : ℝ} {w T : List ℕ} {i n : ℕ} (h : OccursAt b z w n)
    (hf : ∀ j (hj : j < T.length), w[i + j]? = some T[j]) : OccursAt b z T (n + i) := by
  intro j hj
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 (hf j hj)
  rw [← heq, ← h (i + j) hlt, add_assoc]

/-- **All eight triples in one member**: for every irrational `x` there is one odd
`o ≤ 2^10 (2 · 2^10 + 1) = 2098176` such that every three-bit word occurs in `o x` arbitrarily
late. -/
theorem all_triples_forced {x : ℝ} (hx : Irrational x) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2098176 ∧ ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∀ N, ∃ n ≥ N, OccursAt 2 ((o : ℝ) * x) T n := by
  obtain ⟨o, hodd, hoC, hfreq⟩ := dirichlet_forcing deBruijn3 (by decide) hx
  have hlen : deBruijn3.length = 10 := rfl
  rw [hlen] at hoC
  refine ⟨o, hodd, by norm_num at hoC; exact hoC, fun T hT hd N => ?_⟩
  obtain ⟨i, -, hf⟩ := deBruijn3_factor T hT hd
  obtain ⟨n, hn, hocc⟩ := hfreq N
  exact ⟨n + i, by omega, occursAt_of_factor hocc hf⟩

end NormalNumbers.SqrtTwoRoutes.DirichletForcing
