/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TriplePinAutomaton
import NormalNumbers.SqrtTwoRoutes.MultiImageRigidity
import NormalNumbers.AdderCarry

/-!
# E7 pinning, kernel-checked: the optimal triple collapses to the link

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E7).

`triple_pin` (theorem): if `x` eventually avoids `11`, `x²` and `x² − 2x` eventually avoid `00`,
and `x² + 6x` eventually avoids `11`, then from some `M` on, every position `k` where digit `k`
of `x² − 2x` differs from the link value `1 − xₖ₊₂` forces the digits of `x` from `k + 3` on to
be all `0` or alternating.  So for `x` whose digits are not eventually `0^∞` or `(10)^∞`, the
link holds eventually (`triple_link_of_not_periodic`).

Proof: the true carries of `u + 2x` and `u + 8x` (`Adder.carryT`, column identity
`Adder.carry_column`) make the real digit sequence a legal path of `TriplePinAutomaton`; every
state is forward-reachable (`fwd 5`), the state above a disagreement lies in `layer 1`, deeper
states climb the layers, and `layer_stable` / `layer_three_windows` finish.

This replaces the evidence-only node `MultiImageRigidity.TriplePinning`, whose run exception was
mis-shaped: the forced run lies just *deeper* than `k`, it does not cover `k`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TriplePin

open NormalNumbers NormalNumbers.Adder MultiImageRigidity

/-- Binary digit `i` of `fract w`. -/
noncomputable def dg (w : ℝ) (i : ℕ) : ℕ := digitOf 2 (Int.fract w) i

theorem dg_eq (w : ℝ) (i : ℕ) : (dg w i : ℤ) = rdigit w i := rdigit_eq_digitOf w i

theorem dg_le (w : ℝ) (i : ℕ) : dg w i ≤ 1 := by
  have h1 := rdigit_le_one w i
  have h2 := dg_eq w i
  omega

theorem rdigit_two_mul (w : ℝ) (i : ℕ) : rdigit (2 * w) i = rdigit w (i + 1) := by
  unfold rdigit
  rw [show 2 * w * 2 ^ (i + 1) = w * 2 ^ (i + 1 + 1) by ring,
    show 2 * w * 2 ^ i = w * 2 ^ (i + 1) by ring]

theorem rdigit_eight_mul (w : ℝ) (i : ℕ) : rdigit (8 * w) i = rdigit w (i + 3) := by
  unfold rdigit
  rw [show 8 * w * 2 ^ (i + 1) = w * 2 ^ (i + 3 + 1) by ring,
    show 8 * w * 2 ^ i = w * 2 ^ (i + 3) by ring]

/-- Carry of `u + 2x` (`u = x² − 2x`). -/
noncomputable def cr2 (x : ℝ) (i : ℕ) : ℤ := carryT 1 1 (x ^ 2 - 2 * x) (2 * x) i

/-- Carry of `u + 8x`. -/
noncomputable def cr3 (x : ℝ) (i : ℕ) : ℤ := carryT 1 1 (x ^ 2 - 2 * x) (8 * x) i

theorem cr2_bounds (x : ℝ) (i : ℕ) : 0 ≤ cr2 x i ∧ cr2 x i ≤ 1 := by
  have h := carryT_le 1 1 (x ^ 2 - 2 * x) (2 * x) i (by norm_num)
  exact ⟨carryT_nonneg _ _ _ _ _, by unfold cr2; simpa using h⟩

theorem cr3_bounds (x : ℝ) (i : ℕ) : 0 ≤ cr3 x i ∧ cr3 x i ≤ 1 := by
  have h := carryT_le 1 1 (x ^ 2 - 2 * x) (8 * x) i (by norm_num)
  exact ⟨carryT_nonneg _ _ _ _ _, by unfold cr3; simpa using h⟩

theorem col2 (x : ℝ) (i : ℕ) :
    (dg (x ^ 2 - 2 * x) i : ℤ) + dg x (i + 1) + cr2 x (i + 1) = dg (x ^ 2) i + 2 * cr2 x i := by
  have h := carry_column 1 1 (x ^ 2 - 2 * x) (2 * x) i
  simp only [Nat.cast_one, one_mul] at h
  rw [rdigit_two_mul, show x ^ 2 - 2 * x + 2 * x = x ^ 2 by ring] at h
  rw [dg_eq, dg_eq, dg_eq]
  exact h

theorem col3 (x : ℝ) (i : ℕ) :
    (dg (x ^ 2 - 2 * x) i : ℤ) + dg x (i + 3) + cr3 x (i + 1)
      = dg (x ^ 2 + 6 * x) i + 2 * cr3 x i := by
  have h := carry_column 1 1 (x ^ 2 - 2 * x) (8 * x) i
  simp only [Nat.cast_one, one_mul] at h
  rw [rdigit_eight_mul, show x ^ 2 - 2 * x + 8 * x = x ^ 2 + 6 * x by ring] at h
  rw [dg_eq, dg_eq, dg_eq]
  exact h

/-- The true automaton state at digit index `i`. -/
noncomputable def realSt (x : ℝ) (i : ℕ) : St :=
  ⟨(cr2 x i).toNat, (cr3 x i).toNat, dg (x ^ 2 - 2 * x) i, dg (x ^ 2) i, dg (x ^ 2 + 6 * x) i,
    dg x i, dg x (i + 1), dg x (i + 2)⟩

/-- The four pattern constraints at index `i`. -/
def Legal (x : ℝ) (i : ℕ) : Prop :=
  dg x i * dg x (i + 1) = 0 ∧ dg (x ^ 2 - 2 * x) i + dg (x ^ 2 - 2 * x) (i + 1) ≠ 0 ∧
    dg (x ^ 2) i + dg (x ^ 2) (i + 1) ≠ 0 ∧ dg (x ^ 2 + 6 * x) i * dg (x ^ 2 + 6 * x) (i + 1) = 0

theorem mem_cands {a b c d e f : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) : (a, b, c, d, e, f) ∈ cands := by
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, e, by omega, f, by omega, rfl⟩

/-- **Soundness of one step**: the real digits make a legal automaton step. -/
theorem realSt_step (x : ℝ) (i : ℕ) (h : Legal x i) : realSt x i ∈ succs (realSt x (i + 1)) := by
  obtain ⟨hx, hu, hv2, hv3⟩ := h
  obtain ⟨a0, a1⟩ := cr2_bounds x i
  obtain ⟨b0, b1⟩ := cr3_bounds x i
  obtain ⟨a0', a1'⟩ := cr2_bounds x (i + 1)
  obtain ⟨b0', b1'⟩ := cr3_bounds x (i + 1)
  have e2 := col2 x i
  have e3 := col3 x i
  have t1 := Int.toNat_of_nonneg a0
  have t2 := Int.toNat_of_nonneg b0
  have t1' := Int.toNat_of_nonneg a0'
  have t2' := Int.toNat_of_nonneg b0'
  have := dg_le x i; have := dg_le x (i + 1); have := dg_le x (i + 3)
  have := dg_le (x ^ 2 - 2 * x) i; have := dg_le (x ^ 2) i; have := dg_le (x ^ 2 + 6 * x) i
  unfold succs
  refine List.mem_map.2 ⟨(dg x i, dg (x ^ 2 - 2 * x) i, (cr2 x i).toNat, (cr3 x i).toNat,
    dg (x ^ 2) i, dg (x ^ 2 + 6 * x) i), List.mem_filter.2 ⟨mem_cands ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [ok, realSt, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩, by omega⟩
    have e3' : (dg (x ^ 2 - 2 * x) i : ℤ) + dg x (i + 1 + 2) + cr3 x (i + 1)
        = dg (x ^ 2 + 6 * x) i + 2 * cr3 x i := e3
    omega

theorem mem_allSt (s : St) (h1 : s.c2 ≤ 1) (h2 : s.c3 ≤ 1) (h3 : s.pu ≤ 1) (h4 : s.pv2 ≤ 1)
    (h5 : s.pv3 ≤ 1) (h6 : s.x1 ≤ 1) (h7 : s.x2 ≤ 1) (h8 : s.x3 ≤ 1) (hw1 : s.x1 * s.x2 = 0)
    (hw2 : s.x2 * s.x3 = 0) : s ∈ allSt := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := s
  simp only at *
  refine List.mem_filter.2 ⟨?_, by simp [hw1, hw2]⟩
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, e, by omega, f, by omega, g,
    by omega, k, by omega, rfl⟩

theorem realSt_mem_allSt (x : ℝ) (i : ℕ) (h0 : Legal x i) (h1 : Legal x (i + 1)) :
    realSt x i ∈ allSt := by
  obtain ⟨a0, a1⟩ := cr2_bounds x i
  obtain ⟨b0, b1⟩ := cr3_bounds x i
  apply mem_allSt <;> simp only [realSt]
  all_goals first
    | omega
    | exact dg_le _ _
    | exact h0.1
    | exact h1.1

/-- Every real state is forward-reachable, given legality on the next `n + 1` indices. -/
theorem realSt_mem_fwd (x : ℝ) : ∀ n i, (∀ j, i ≤ j → j ≤ i + n + 1 → Legal x j) →
    realSt x i ∈ fwd n := by
  intro n
  induction n with
  | zero =>
    intro i h
    exact realSt_mem_allSt x i (h i le_rfl (by omega)) (h (i + 1) (by omega) (by omega))
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realSt x (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realSt_step x i (h i le_rfl (by omega))

theorem layer_succ_eq (n : ℕ) :
    layer (n + 2) = F5.filter fun s => (succs s).any fun t => t ∈ layer (n + 1) := rfl

theorem layer_eq_three : ∀ n, layer (n + 3) = layer 3
  | 0 => rfl
  | n + 1 => by
    rw [show n + 1 + 3 = (n + 2) + 2 from rfl, layer_succ_eq, show n + 2 + 1 = n + 3 from rfl,
      layer_eq_three n, ← layer_succ_eq]
    exact layer_stable

/-- Pure tail lemma: windows in `{000, 010, 101}` force a `0`-run or an alternating run. -/
theorem tail_of_windows (d : ℕ → ℕ) (n : ℕ)
    (hw : ∀ j, n ≤ j → (d j = 0 ∧ d (j + 1) = 0 ∧ d (j + 2) = 0) ∨
      (d j = 0 ∧ d (j + 1) = 1 ∧ d (j + 2) = 0) ∨ (d j = 1 ∧ d (j + 1) = 0 ∧ d (j + 2) = 1)) :
    (∀ j, n ≤ j → d j = 0) ∨ (∀ j, n ≤ j → d j + d (j + 1) = 1) := by
  by_cases h0 : d n = 0 ∧ d (n + 1) = 0
  · left
    have key : ∀ m, d (n + m) = 0 ∧ d (n + m + 1) = 0 := by
      intro m
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have := hw (n + m) (by omega)
        rw [show n + (m + 1) = n + m + 1 by ring]
        refine ⟨ih.2, ?_⟩
        rw [show n + m + 1 + 1 = n + m + 2 by ring]
        omega
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (key m).1
  · right
    have key : ∀ m, d (n + m) + d (n + m + 1) = 1 := by
      intro m
      induction m with
      | zero =>
        have := hw n le_rfl
        simp only [add_zero]
        omega
      | succ m ih =>
        have := hw (n + m) (by omega)
        have := hw (n + m + 1) (by omega)
        rw [show n + (m + 1) = n + m + 1 by ring, show n + m + 1 + 1 = n + m + 2 by ring] at *
        omega
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact key m

theorem occursAt_pair_iff (y : ℝ) (a b n : ℕ) :
    OccursAt 2 y [a, b] n ↔ dg y n = a ∧ dg y (n + 1) = b := by
  unfold OccursAt dg
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩
  · rintro ⟨ha, hb⟩ j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa using ha
    · simpa using hb

theorem bits_mul_eq_zero {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (h : ¬(a = 1 ∧ b = 1)) :
    a * b = 0 := by
  interval_cases a <;> interval_cases b <;> simp_all

/-- The four eventual avoidances give eventual legality. -/
theorem eventually_legal (x : ℝ) (h1 : Avoids11 x) (h2 : Avoids00 (x ^ 2))
    (h3 : Avoids00 (x ^ 2 - 2 * x)) (h4 : Avoids11 (x ^ 2 + 6 * x)) :
    ∃ M, ∀ i, M ≤ i → Legal x i := by
  obtain ⟨M1, H1⟩ := h1
  obtain ⟨M2, H2⟩ := h2
  obtain ⟨M3, H3⟩ := h3
  obtain ⟨M4, H4⟩ := h4
  refine ⟨M1 + M2 + M3 + M4, fun i hi => ?_⟩
  have g1 := H1 i (by omega); have g2 := H2 i (by omega)
  have g3 := H3 i (by omega); have g4 := H4 i (by omega)
  rw [occursAt_pair_iff] at g1 g2 g3 g4
  have := dg_le x i; have := dg_le x (i + 1)
  have := dg_le (x ^ 2) i; have := dg_le (x ^ 2) (i + 1)
  have := dg_le (x ^ 2 - 2 * x) i; have := dg_le (x ^ 2 - 2 * x) (i + 1)
  have := dg_le (x ^ 2 + 6 * x) i; have := dg_le (x ^ 2 + 6 * x) (i + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1
  · omega
  · omega
  · exact bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g4

/-- **E7 pinning (theorem).**  Under the optimal-triple avoidances, a disagreement with the link
value at a late position `k` forces the digits of `x` from `k + 3` on to be all `0` or
alternating. -/
theorem triple_pin (x : ℝ) (h1 : Avoids11 x) (h2 : Avoids00 (x ^ 2))
    (h3 : Avoids00 (x ^ 2 - 2 * x)) (h4 : Avoids11 (x ^ 2 + 6 * x)) :
    ∃ M, ∀ k, M ≤ k → dg (x ^ 2 - 2 * x) k ≠ 1 - dg x (k + 2) →
      (∀ j, k + 3 ≤ j → dg x j = 0) ∨ (∀ j, k + 3 ≤ j → dg x j + dg x (j + 1) = 1) := by
  obtain ⟨M, hM⟩ := eventually_legal x h1 h2 h3 h4
  refine ⟨M + 1, fun k hk hdiff => ?_⟩
  have hF : ∀ i, k ≤ i → realSt x i ∈ F5 := fun i hi =>
    realSt_mem_fwd x 5 i fun j hj _ => hM j (by omega)
  -- the state above the disagreement is in `layer 1`
  have hL1 : realSt x (k + 1) ∈ layer 1 := by
    refine List.mem_filter.2 ⟨hF _ (by omega), ?_⟩
    rw [List.any_eq_true]
    refine ⟨realSt x k, ?_, ?_⟩
    · obtain ⟨hx, hu, hv2, hv3⟩ := hM k (by omega)
      have hs := realSt_step x k (hM k (by omega))
      unfold succs at hs
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hs
      refine List.mem_map.2 ⟨q, List.mem_filter.2 ⟨(List.mem_filter.1 hq).1, ?_⟩, hqe⟩
      have hok := (List.mem_filter.1 hq).2
      rw [hok, Bool.true_and]
      have hu' : q.2.1 = dg (x ^ 2 - 2 * x) k := by
        have hp : (nxt (realSt x (k + 1)) q).pu = (realSt x k).pu := by rw [hqe]
        obtain ⟨q0, q1, q2, q3, q4, q5⟩ := q
        exact hp
      have hx2 : (realSt x (k + 1)).x2 = dg x (k + 2) := rfl
      simp only [hu', hx2, bne_iff_ne, ne_eq]
      exact hdiff
    · have hs := realSt_step x (k - 1) (hM (k - 1) (by omega))
      rw [show k - 1 + 1 = k by omega] at hs
      cases h : succs (realSt x k) with
      | nil => rw [h] at hs; simp at hs
      | cons _ _ => simp
  -- deeper states climb the layers
  have hLn : ∀ n, realSt x (k + 1 + n) ∈ layer (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hL1
    | succ n ih =>
      rw [layer_succ_eq]
      refine List.mem_filter.2 ⟨hF _ (by omega), ?_⟩
      rw [List.any_eq_true]
      refine ⟨realSt x (k + 1 + n), ?_, by simpa using ih⟩
      have := realSt_step x (k + 1 + n) (hM _ (by omega))
      rwa [show k + 1 + n + 1 = k + 1 + (n + 1) by ring] at this
  have hwin : ∀ j, k + 3 ≤ j → (dg x j = 0 ∧ dg x (j + 1) = 0 ∧ dg x (j + 2) = 0) ∨
      (dg x j = 0 ∧ dg x (j + 1) = 1 ∧ dg x (j + 2) = 0) ∨
      (dg x j = 1 ∧ dg x (j + 1) = 0 ∧ dg x (j + 2) = 1) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hm := hLn (m + 2)
    rw [show m + 2 + 1 = m + 3 from rfl, layer_eq_three,
      show k + 1 + (m + 2) = k + 3 + m by ring] at hm
    exact layer_three_windows _ hm
  exact tail_of_windows (dg x) (k + 3) hwin

/-- **Corollary.**  If the digits of `x` are not eventually `0^∞` or `(10)^∞`, the optimal triple
forces the link `uₖ = 1 − xₖ₊₂` for all late `k`. -/
theorem triple_link_of_not_periodic (x : ℝ) (h1 : Avoids11 x) (h2 : Avoids00 (x ^ 2))
    (h3 : Avoids00 (x ^ 2 - 2 * x)) (h4 : Avoids11 (x ^ 2 + 6 * x))
    (hz : ∀ n, ∃ j, n ≤ j ∧ dg x j ≠ 0) (ha : ∀ n, ∃ j, n ≤ j ∧ dg x j + dg x (j + 1) ≠ 1) :
    ∃ M, ∀ k, M ≤ k → dg (x ^ 2 - 2 * x) k = 1 - dg x (k + 2) := by
  obtain ⟨M, hM⟩ := triple_pin x h1 h2 h3 h4
  refine ⟨M, fun k hk => ?_⟩
  by_contra hne
  rcases hM k hk hne with h | h
  · obtain ⟨j, hj, hj'⟩ := hz (k + 3)
    exact hj' (h j hj)
  · obtain ⟨j, hj, hj'⟩ := ha (k + 3)
    exact hj' (h j hj)

/-! ## The triple collapses to the E5 endpoint -/

/-- An irrational number has no period-2 binary tail. -/
theorem irrational_no_period_two {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ j, n ≤ j ∧ dg x (j + 2) ≠ dg x j := by
  by_contra hno
  push Not at hno
  have hf0 := Int.fract_nonneg x
  obtain ⟨m, hm⟩ := CofiniteLink.dyadic_of_tail_eq (Int.fract_nonneg (Int.fract x * 2 ^ 2)) hf0
    (M := n) fun i hi => by
      rw [CofiniteLink.digitOf_fract_shift hf0 2 i, show 2 + i = i + 2 by ring]
      exact hno i hi
  -- `fract (4 fract x) − fract x = 3 fract x − ⌊4 fract x⌋`, so `3x` would be dyadic
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have e : Int.fract (Int.fract x * 2 ^ 2) - Int.fract x = m / 2 ^ n := by
    rw [eq_div_iff hpos.ne']; linarith
  have h4 : Int.fract (Int.fract x * 2 ^ 2) = 4 * Int.fract x - ⌊Int.fract x * 2 ^ 2⌋ := by
    rw [Int.fract]; ring
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  apply hx
  refine ⟨((m : ℚ) / 2 ^ n + ⌊Int.fract x * 2 ^ 2⌋) / 3 + ⌊x⌋, ?_⟩
  push_cast
  set A : ℝ := (m : ℝ) / 2 ^ n
  set F : ℝ := (⌊Int.fract x * 2 ^ 2⌋ : ℝ)
  linarith

/-- For irrational `x`, the optimal triple forces the link `uₖ = 1 − xₖ₊₂` eventually. -/
theorem triple_link_of_irrational {x : ℝ} (hx : Irrational x) (h1 : Avoids11 x)
    (h2 : Avoids00 (x ^ 2)) (h3 : Avoids00 (x ^ 2 - 2 * x)) (h4 : Avoids11 (x ^ 2 + 6 * x)) :
    ∃ M, ∀ k, M ≤ k → dg (x ^ 2 - 2 * x) k = 1 - dg x (k + 2) := by
  obtain ⟨M, hM⟩ := triple_pin x h1 h2 h3 h4
  refine ⟨M, fun k hk => ?_⟩
  by_contra hne
  obtain ⟨j, hj, hj'⟩ := irrational_no_period_two hx (k + 3)
  apply hj'
  rcases hM k hk hne with h | h
  · rw [h j hj, h (j + 2) (by omega)]
  · have a := h j hj
    have b : dg x (j + 1) + dg x (j + 2) = 1 := h (j + 1) (by omega)
    omega

/-- **The optimal E7 triple is the E5 endpoint**: an irrational `x` meeting the four triple
avoidances lies in the dyadic square-root family `(x + 1)² ∈ 2 + ℤ[1/2]`. -/
theorem triple_family {x : ℝ} (hx : Irrational x) (h1 : Avoids11 x) (h2 : Avoids00 (x ^ 2))
    (h3 : Avoids00 (x ^ 2 - 2 * x)) (h4 : Avoids11 (x ^ 2 + 6 * x)) :
    ∃ (N : ℤ) (k : ℕ), (x + 1) ^ 2 = 2 + N / 2 ^ k := by
  obtain ⟨M, hM⟩ := triple_link_of_irrational hx h1 h2 h3 h4
  set t := Int.fract (Int.fract x * 2 ^ 2) with ht
  have ht_irr : Irrational t := by
    have : t = 4 * x - (4 * ⌊x⌋ + ⌊Int.fract x * 2 ^ 2⌋ : ℤ) := by
      rw [ht, Int.fract, Int.fract]; push_cast; ring
    rw [this]
    apply Irrational.sub_intCast
    exact_mod_cast hx.intCast_mul (m := 4) (by norm_num)
  have ht0 : 0 < t := by
    rcases (Int.fract_nonneg (Int.fract x * 2 ^ 2)).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨0, by rw [ht, ← h]; simp⟩ ht_irr
  have ht1 : t < 1 := Int.fract_lt_one _
  have hw0 : 0 ≤ 1 - t := by linarith
  obtain ⟨n, hn⟩ := CofiniteLink.dyadic_of_tail_eq (Int.fract_nonneg (x ^ 2 - 2 * x)) hw0
    (M := M) fun i hi => by
      rw [PlasticRigidity.digitOf_one_sub ht_irr ht0 ht1, ht,
        CofiniteLink.digitOf_fract_shift (Int.fract_nonneg x) 2 i, show 2 + i = i + 2 by ring]
      exact hM i hi
  have hpos : (0 : ℝ) < 2 ^ M := by positivity
  have e : Int.fract (x ^ 2 - 2 * x) - (1 - t) = n / 2 ^ M := by
    rw [eq_div_iff hpos.ne']; linarith
  have h4 : t = 4 * Int.fract x - ⌊Int.fract x * 2 ^ 2⌋ := by rw [ht, Int.fract]; ring
  have hsq : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  have hfu : Int.fract (x ^ 2 - 2 * x) = x ^ 2 - 2 * x - ⌊x ^ 2 - 2 * x⌋ := rfl
  refine ⟨n + (⌊x ^ 2 - 2 * x⌋ + 4 * ⌊x⌋ + ⌊Int.fract x * 2 ^ 2⌋) * 2 ^ M, M, ?_⟩
  push_cast
  rw [add_div, mul_div_assoc, div_self hpos.ne', mul_one]
  set A : ℝ := (n : ℝ) / 2 ^ M
  set F : ℝ := (⌊Int.fract x * 2 ^ 2⌋ : ℝ)
  linarith

/-- **The evidence node `TriplePinning` is a theorem.**  After a disagreement the tail of `x` is a
run, so every later position is covered by a length-2 run; with no disagreement the link holds. -/
theorem triplePinning_holds : TriplePinning := by
  intro x h1 h2 h3 h4
  obtain ⟨M, hM⟩ := triple_pin x h1 h2 h3 h4
  by_cases hd : ∃ k0, M ≤ k0 ∧ dg (x ^ 2 - 2 * x) k0 ≠ 1 - dg x (k0 + 2)
  · obtain ⟨k0, hk0, hne⟩ := hd
    have ht := hM k0 hk0 hne
    refine ⟨1, k0 + 3, fun k hk hnr => absurd ⟨k, le_rfl, by omega, ?_⟩ hnr⟩
    rcases ht with h | h
    · left
      rw [show List.replicate (2 * 1) 0 = [0, 0] from rfl, occursAt_pair_iff]
      exact ⟨h k hk, h (k + 1) (by omega)⟩
    · have hs := h k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (dg_le x k) with h0 | h0
      · right; right
        rw [show (List.replicate 1 [0, 1]).flatten = [0, 1] from rfl, occursAt_pair_iff]
        omega
      · right; left
        rw [show (List.replicate 1 [1, 0]).flatten = [1, 0] from rfl, occursAt_pair_iff]
        omega
  · push Not at hd
    exact ⟨0, M, fun k hk _ => hd k hk⟩

/-- **Reduction to the E5 endpoint**: if no number of the dyadic square-root family is an E5
endpoint witness, then the optimal triple is rigid for every irrational `x`.  The irrational case
is all `sqrtTwo_eleven_of_tripleRigid` uses. -/
theorem tripleRigid_irrational_of_E5
    (h : ¬ IntermittentLink.IntermittentSibling (fun _ => False)) (x : ℝ) (hx : Irrational x)
    (h1 : Avoids11 x) (h2 : Avoids00 (x ^ 2)) (h3 : Avoids00 (x ^ 2 - 2 * x)) :
    ¬ Avoids11 (x ^ 2 + 6 * x) := fun h4 =>
  h (CofiniteLink.intermittentSibling_none_iff.2 ⟨x, hx, triple_family hx h1 h2 h3 h4, h1, h2⟩)

end NormalNumbers.SqrtTwoRoutes.TriplePin
