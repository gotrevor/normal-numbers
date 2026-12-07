/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixTriplesData
import NormalNumbers.SqrtTwoRoutes.SixEndpoint

/-!
# Near the endpoint, a trapped orbit makes `5x` show constant triples `1241/1552` of the time

The observable: on maximal set 19, the critical set of
`SixPhase.member_of_six_endpoint`, every endpoint-balanced limiting circulation has exactly
`1241/1552` of its mass on cells where the triple of `5x` is `000` or `111` (normal benchmark
`1/4`).  Here that is ONE integer certificate on every trapped edge of set 19 (`mq`;
weights `12 w19 - W`, gain `157`, `SixTriplesData`), so no component or rank bookkeeping: the
stage-1 slack of `u19` pays for loose edges and seams.

* `triples_bound`: for any `x`, phase `p₀`, and prefix `N`, if the orbit stays in set 19 on
  `[M, N]` and the nine streams satisfy `A |pre| ≤ K N + B`, then
  `A (157 N - 140 C5) ≤ 11654 (K N + B) + A (Q M + 2^14)`, where `C5 x N` counts the `n < N` at
  which `5x` shows a constant triple (`c5_iff`).
* `triples_endpoint` (`A = 776`, `K = 3`): `86870 N ≤ 108640 C5 + 11654 B + O(M)`, and
  `86870 / 108640 = 1241/1552` exactly.
* `member_of_triples`: if at arbitrarily large `N` the nine streams are within
  `(3/1552 + 1/4000) N` of `N/2` AND at most `3/4` of the triples of `5x` before `N` are
  constant, then some trio member is fully recurrent.  Strict sets escape by `tele_loose` (every
  strict margin exceeds `847/194000`, `es_loose`); set 19 by `triples_bound`.

Neither premise is claimed for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixPhase

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence

/-! ## The observable -/

/-- The number of `n < N` at which `5x` shows a constant triple. -/
noncomputable def C5 (x : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => code 5 (cell x n) = 0 ∨ code 5 (cell x n) = 7).card

/-- The cell condition is the digit condition: `5x` shows `000` or `111` at `n`. -/
theorem c5_iff (x : ℝ) (n : ℕ) : (code 5 (cell x n) = 0 ∨ code 5 (cell x n) = 7) ↔
    (OccursAt 2 (5 * x) [0, 0, 0] n ∨ OccursAt 2 (5 * x) [1, 1, 1] n) := by
  have o := occurs_code (m := 5) (Or.inr (Or.inr rfl)) x n
  push_cast at o
  constructor
  · rintro (h | h) <;> rw [h] at o
    · exact Or.inl o
    · exact Or.inr o
  · rintro (h | h)
    · exact Or.inl (word3_unique (code_lt 5 _) (by decide) o (t' := 0) h)
    · exact Or.inr (word3_unique (code_lt 5 _) (by decide) o (t' := 7) h)

theorem cst_fine (x : ℝ) (n : ℕ) :
    cst (fine x n) = if code 5 (cell x n) = 0 ∨ code 5 (cell x n) = 7 then 1 else 0 := by
  unfold cst; rw [coarse]

theorem sum_cst (x : ℝ) (N : ℕ) : ∑ n ∈ Finset.range N, cst (fine x n) = (C5 x N : ℤ) := by
  unfold C5
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun n _ => by rw [cst_fine]

theorem cst_nonneg (v : ℕ) : 0 ≤ cst v := by unfold cst; split_ifs <;> norm_num

/-! ## Generic balance and telescope -/

private theorem boundedA (A w s b : ℤ) (hA : 0 ≤ A) (h : A * |s| ≤ b) : A * (w * s) ≤ |w| * b := by
  calc
    _ ≤ A * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) hA
    _ = |w| * (A * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Stream balance at any scale bounds the weighted score sum. -/
theorem score_bal_gen (q : E) (p₀ : ℕ) (x : ℝ) (N : ℕ) {A K B : ℤ} (hA : 0 ≤ A)
    (hf : ∀ s ∈ streams9, A * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ K * N + B) :
    A * ∑ n ∈ Finset.range N, score q.toC6 (fine x n) ((n + p₀) % 4) ≤
      q.norm * (K * N + B) := by
  rw [decompose6]
  have h0 (m : ℕ) (hm : (m, 0) ∈ streams9) : A * |pre m 0 x N| ≤ K * N + B := by
    simpa using hf (m, 0) hm
  have h1 (m j : ℕ) (hm : (m, j) ∈ streams9) : A * |P6 p₀ m j x N| ≤ K * N + B :=
    hf (m, j) hm
  simp only [E.toC6, E.norm]
  linarith only [boundedA A q.a _ _ hA (h0 1 (by decide)),
    boundedA A q.b _ _ hA (h0 3 (by decide)), boundedA A q.c _ _ hA (h0 5 (by decide)),
    boundedA A q.e1 _ _ hA (h1 1 1 (by decide)), boundedA A q.e2 _ _ hA (h1 1 2 (by decide)),
    boundedA A q.e4 _ _ hA (h1 1 4 (by decide)), boundedA A q.f1 _ _ hA (h1 3 1 (by decide)),
    boundedA A q.f2 _ _ hA (h1 3 2 (by decide)), boundedA A q.f8 _ _ hA (h1 3 8 (by decide))]

/-- **Strict telescope at any scale**: margin `A g > K` contradicts cofinal balance. -/
theorem tele_loose {σ η : ℕ → ℤ} {g A K C : ℤ} {M : ℕ}
    (hedge : ∀ n, M ≤ n → η (n + 1) - η n ≤ σ n - g) (hη : ∀ n, 0 ≤ η n) (hA : 0 ≤ A)
    (hbal : ∀ L : ℕ, ∃ N ≥ L, A * ∑ n ∈ Finset.range N, σ n ≤ K * N + C)
    (hm : K < A * g) : False := by
  set G := gap σ η g M
  obtain ⟨N, hN, hb⟩ := hbal (M + A.natAbs * G.natAbs + C.natAbs + 1)
  have h1 : G ≤ gap σ η g N := gap_mono hedge (le_refl M) (show M ≤ N by omega)
  have hG : gap σ η g N = ∑ n ∈ Finset.range N, σ n - g * N - η N := rfl
  have h2 := hη N
  have hN' : ((M + A.natAbs * G.natAbs + C.natAbs + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
  push_cast at hN'
  rw [abs_of_nonneg hA] at hN'
  have hc : (1 : ℤ) ≤ A * g - K := by omega
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have key : (N : ℤ) ≤ (A * g - K) * N := by nlinarith
  have hAG : A * G ≤ A * (∑ n ∈ Finset.range N, σ n - g * N) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have hAG' : -(A * |G|) ≤ A * G := by
    have := neg_abs_le G
    nlinarith
  have hCa := le_abs_self C
  nlinarith

/-- The loose balance at tolerance `3/1552 + 1/4000`, in integer form. -/
def BalL (p₀ : ℕ) (x : ℝ) : Prop :=
  ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9, 194000 * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ 847 * N

theorem escape_loose {q : E} (hq : q.check = true) (hm : 847 * q.norm < 194000 * q.gain)
    (p₀ : ℕ) {x : ℝ} (hb : BalL p₀ x) : Escapes q.mask x := by
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  have hn : 0 ≤ q.norm := by unfold E.norm; positivity
  exact tele_loose (σ := fun n => score q.toC6 (fine x n) ((n + p₀) % 4))
    (η := fun n => height q.toC6 (fine x n) ((n + p₀) % 4)) (A := 194000) (K := 847 * q.norm)
    (C := 0) (orbit_pays hq (fun _ _ _ h => h) p₀ ht) (fun n => height_nonneg _ _ _)
    (by decide)
    (fun L => by
      obtain ⟨N, hN, hf⟩ := hb L
      refine ⟨N, hN, ?_⟩
      have := score_bal_gen q p₀ x N (A := 194000) (K := 847) (B := 0) (by decide)
        (by simpa using hf)
      linarith)
    (by linarith)

/-! ## The constant-triple bound on set 19 -/

theorem height_lt (q : C6) (v p : ℕ) : height q v p < 2 ^ q.width := by
  unfold height
  have := Nat.mod_lt (q.packed >>> (q.width * (4 * v + p))) (Nat.two_pow_pos q.width)
  exact_mod_cast this

/-- The score of `mq` is at least `-11654` in every state. -/
def scoreCheck : Bool :=
  (List.range 360).all fun v => (List.range 4).all fun p => decide (-11654 ≤ score mq.toC6 v p)

theorem score_checked : scoreCheck = true := by decide +kernel

theorem score_ge (x : ℝ) (n p : ℕ) (hp : p < 4) : -11654 ≤ score mq.toC6 (fine x n) p := by
  have := List.all_eq_true.mp score_checked (fine x n) (List.mem_range.mpr (fine_bounds x n).2.2)
  simpa using List.all_eq_true.mp this p (List.mem_range.mpr hp)

/-- The certificate along the orbit, while it stays in set 19. -/
theorem mq_step (p₀ : ℕ) {x : ℝ} (n : ℕ) (ha : u19.mask.testBit (cell x n) = true)
    (hb : u19.mask.testBit (cell x (n + 1)) = true) :
    height mq.toC6 (fine x (n + 1)) ((n + 1 + p₀) % 4) - height mq.toC6 (fine x n) ((n + p₀) % 4)
      ≤ 140 * cst (fine x n) + score mq.toC6 (fine x n) ((n + p₀) % 4) - 157 := by
  have e := orbit_edge mq_checked x n ((n + p₀) % 4) (Nat.mod_lt _ (by decide))
    (by rw [coarse]; exact ha) (by rw [coarse]; exact hb)
  simp only [decide_eq_true_eq, phase_succ] at e
  rw [mq_gain] at e
  exact e

/-- A sum whose terms are `≤ 0` from `M` on and `≤ Q` before. -/
theorem sum_le_prefix {f : ℕ → ℤ} {M N : ℕ} {Q : ℤ} (hQ : 0 ≤ Q) (hb : ∀ n, f n ≤ Q)
    (ht : ∀ n, M ≤ n → n < N → f n ≤ 0) : ∑ n ∈ Finset.range N, f n ≤ Q * M := by
  suffices h : ∀ K, K ≤ N → ∑ n ∈ Finset.range K, f n ≤ Q * (min K M : ℕ) by
    refine le_trans (h N le_rfl) (mul_le_mul_of_nonneg_left ?_ hQ)
    exact_mod_cast min_le_right N M
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    rw [Finset.sum_range_succ]
    have := ih (by omega)
    by_cases hKM : K < M
    · rw [show min (K + 1) M = min K M + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith [hb K]
    · rw [show min (K + 1) M = min K M by omega]
      linarith [ht K (by omega) (by omega)]

/-- **The finite-prefix constant-triple bound**, at any balance scale `A |pre| ≤ K N + B`. -/
theorem triples_bound (p₀ M N : ℕ) {A K B : ℤ} (hA : 0 ≤ A) {x : ℝ}
    (ht : ∀ n, M ≤ n → n ≤ N → u19.mask.testBit (cell x n) = true)
    (hf : ∀ s ∈ streams9, A * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ K * N + B) :
    A * (157 * N - 140 * C5 x N) ≤ 11654 * (K * N + B) + A * ((2 ^ 14 + 11811) * M + 2 ^ 14) := by
  let η (n : ℕ) := height mq.toC6 (fine x n) ((n + p₀) % 4)
  let σ (n : ℕ) := score mq.toC6 (fine x n) ((n + p₀) % 4)
  let f (n : ℕ) := η (n + 1) - η n - 140 * cst (fine x n) - σ n + 157
  have hw : (2 : ℤ) ^ mq.toC6.width = 2 ^ 14 := by rw [show mq.toC6.width = 14 by decide]
  have hη (n : ℕ) : 0 ≤ η n ∧ η n < 2 ^ 14 := by
    refine ⟨height_nonneg _ _ _, ?_⟩
    have := height_lt mq.toC6 (fine x n) ((n + p₀) % 4)
    rw [hw] at this
    exact this
  have hsum := sum_le_prefix (f := f) (M := M) (N := N) (Q := 2 ^ 14 + 11811) (by norm_num)
    (fun n => by
      have := hη (n + 1); have := (hη n).1; have := cst_nonneg (fine x n)
      have := score_ge x n ((n + p₀) % 4) (Nat.mod_lt _ (by decide))
      simp only [f, σ]; linarith)
    (fun n hn hnN => by
      have := mq_step p₀ n (ht n hn (by omega)) (ht (n + 1) (by omega) (by omega))
      simp only [f, η, σ]; linarith)
  have hsplit (K : ℕ) : ∑ n ∈ Finset.range K, f n = η K - η 0 - 140 * ∑ n ∈ Finset.range K,
      cst (fine x n) - ∑ n ∈ Finset.range K, σ n + 157 * K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [f]
      push_cast
      ring
  rw [hsplit, sum_cst] at hsum
  have hbal := score_bal_gen mq p₀ x N hA hf
  rw [mq_norm] at hbal
  have h0 := hη 0
  have hN := (hη N).1
  have key : 157 * (N : ℤ) - 140 * C5 x N ≤ ∑ n ∈ Finset.range N, σ n +
      ((2 ^ 14 + 11811) * M + 2 ^ 14) := by linarith
  calc
    _ ≤ A * (∑ n ∈ Finset.range N, σ n + ((2 ^ 14 + 11811) * M + 2 ^ 14)) :=
      mul_le_mul_of_nonneg_left key hA
    _ ≤ _ := by simp only [σ] at hbal ⊢; linarith

/-- **At the endpoint scale**: `86870 N ≤ 108640 C5 + 11654 B + O(M)`, and
`86870/108640 = 1241/1552`. -/
theorem triples_endpoint (p₀ M N : ℕ) {B : ℤ} {x : ℝ}
    (ht : ∀ n, M ≤ n → n ≤ N → u19.mask.testBit (cell x n) = true)
    (hf : ∀ s ∈ streams9, 776 * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ 3 * N + B) :
    86870 * (N : ℤ) ≤ 108640 * C5 x N + 11654 * B + 776 * ((2 ^ 14 + 11811) * M + 2 ^ 14) := by
  have := triples_bound p₀ M N (A := 776) (K := 3) (by decide) ht hf
  linarith

example : (86870 : ℚ) / 108640 = 1241 / 1552 := by norm_num

/-! ## The headline -/

theorem balL_of (p₀ : ℕ) {x : ℝ} (s : ℕ × ℕ) (N : ℕ)
    (h : |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤
      (3 / 1552 + 1 / 4000) * N) :
    194000 * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ 847 * N := by
  rw [pre_count]
  have b := abs_le.mp h
  have br : (194000 : ℝ) * |2 * (onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N| ≤
      847 * N := by
    rw [← abs_of_pos (show (0 : ℝ) < 194000 by norm_num), ← abs_mul, abs_le]
    constructor <;> linarith [b.1, b.2]
  exact_mod_cast br

/-- **Constant triples decide the endpoint.**  If at arbitrarily large `N` the trio and the six
`S0` streams (phase `p₀`) are within `(3/1552 + 1/4000) N` of `N/2`, and on those same prefixes
at most `3/4` of the triples of `5x` are constant (`000`, `111`), then some trio member has all
eight triples recurrent. -/
theorem member_of_triples (p₀ : ℕ) {x : ℝ}
    (h : ∀ L : ℕ, ∃ N ≥ L, (∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤
        (3 / 1552 + 1 / 4000) * N) ∧ 4 * C5 x N ≤ 3 * N) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  have hb : BalL p₀ x := fun L => by
    obtain ⟨N, hN, hf, -⟩ := h L
    exact ⟨N, hN, fun s hs => balL_of p₀ s N (hf s hs)⟩
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp es_coverage p hp)
  rw [← beq_iff_eq.mp eq]
  have hc := List.all_eq_true.mp es_checked q hq
  have hl := List.all_eq_true.mp es_loose q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc hl
  rcases hl with hs | h19
  · exact escape_loose hc.1 hs p₀ hb
  rw [h19]
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  obtain ⟨N, hN, hf, hc5⟩ := h (194000 * ((2 ^ 14 + 11811) * M + 2 ^ 14) + 1)
  have := triples_bound p₀ M N (A := 194000) (K := 847) (B := 0) (by decide)
    (fun n hn _ => ht n hn) (fun s hs => by simpa using balL_of p₀ s N (hf s hs))
  have hc5' : 4 * (C5 x N : ℤ) ≤ 3 * N := by exact_mod_cast hc5
  have hN' : ((194000 * ((2 ^ 14 + 11811) * M + 2 ^ 14) + 1 : ℕ) : ℤ) ≤ N := by
    exact_mod_cast hN
  push_cast at hN'
  nlinarith

end NormalNumbers.SqrtTwoRoutes.SixPhase
