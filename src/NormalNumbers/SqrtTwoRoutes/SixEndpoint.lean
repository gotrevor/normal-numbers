/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixEndpointData
import NormalNumbers.SqrtTwoRoutes.SixPhase

/-!
# Six translate streams suffice at the exact endpoint `3/1552`

The endpoint argument.  Balance of the
nine streams of `SixPhase.member_of_six` within `3N/1552` (inclusive, ones-proportion units;
`776 |Σ (2 digit - 1)| ≤ 3N`) at arbitrarily large `N` already forces a fully recurrent trio
member.  This is the sharp tolerance of the phase-potential method: the margin LP's optimum on
maximal set 19 is exactly `3/776` in centered units (`experiments/hexcount/six_phase_margin.py`,
`six_phase_circulation.py`).

* `tele_strict`: an integer potential telescope with margin `776 g > 3 k` contradicts cofinal
  balance.
* `tele_critical`: at equality `776 g = 3 k`, the nonnegative integer slacks have bounded
  partial sums, so eventually every step is tight.
* `eventually_const`: a monotone bounded rank is eventually constant.
* `crit_escape`: on set 19 (margin exactly `3/776`) the orbit eventually follows tight edges, the
  kernel-checked topological rank of the tight graph (`critCheck`) is eventually constant, so
  the orbit stays in one cyclic tight component, where a second-stage certificate with strict
  margin applies.
* `member_of_six_endpoint p₀`: the endpoint theorem, for each initial phase `p₀`; it implies
  `member_of_six`.

Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixPhase

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence

/-! ## Abstract telescopes -/

/-- The prefix gap `Σ σ - g N - η N`. -/
def gap (σ η : ℕ → ℤ) (g : ℤ) (N : ℕ) : ℤ := ∑ n ∈ Finset.range N, σ n - g * N - η N

theorem gap_mono {σ η : ℕ → ℤ} {g : ℤ} {M : ℕ}
    (hedge : ∀ n, M ≤ n → η (n + 1) - η n ≤ σ n - g) {a b : ℕ} (ha : M ≤ a) (hab : a ≤ b) :
    gap σ η g a ≤ gap σ η g b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have e := hedge n (by omega)
    apply le_trans ih
    simp only [gap, Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- **Strict telescope.** -/
theorem tele_strict {σ η : ℕ → ℤ} {g k C : ℤ} {M : ℕ}
    (hedge : ∀ n, M ≤ n → η (n + 1) - η n ≤ σ n - g) (hη : ∀ n, 0 ≤ η n)
    (hbal : ∀ L : ℕ, ∃ N ≥ L, 776 * ∑ n ∈ Finset.range N, σ n ≤ 3 * k * N + C)
    (hm : 3 * k < 776 * g) : False := by
  set A := gap σ η g M
  obtain ⟨N, hN, hb⟩ := hbal (M + 776 * A.natAbs + C.natAbs + 1)
  have h1 : A ≤ gap σ η g N := gap_mono hedge (le_refl M) (show M ≤ N by omega)
  have hG : gap σ η g N = ∑ n ∈ Finset.range N, σ n - g * N - η N := rfl
  have h2 := hη N
  have habs := neg_abs_le A
  have hN' : ((M + 776 * A.natAbs + C.natAbs + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
  push_cast at hN'
  have hC := le_abs_self C
  have hc : (1 : ℤ) ≤ 776 * g - 3 * k := by omega
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have key : (N : ℤ) ≤ (776 * g - 3 * k) * N := by nlinarith
  nlinarith

/-- **Critical telescope**: at equality the steps are eventually tight. -/
theorem tele_critical {σ η : ℕ → ℤ} {g k C : ℤ} {M : ℕ}
    (hedge : ∀ n, M ≤ n → η (n + 1) - η n ≤ σ n - g) (hη : ∀ n, 0 ≤ η n)
    (hbal : ∀ L : ℕ, ∃ N ≥ L, 776 * ∑ n ∈ Finset.range N, σ n ≤ 3 * k * N + C)
    (hm : 3 * k = 776 * g) : ∃ M', ∀ n, M' ≤ n → η (n + 1) - η n = σ n - g := by
  have bound (N : ℕ) (hN : M ≤ N) : 776 * gap σ η g N ≤ C := by
    obtain ⟨N', hN', hb⟩ := hbal N
    have := gap_mono hedge hN hN'
    have h2 := hη N'
    simp only [gap] at this ⊢
    rw [hm] at hb
    linarith
  by_contra hne
  push Not at hne
  have grow (j : ℕ) : ∃ N, M ≤ N ∧ gap σ η g M + j ≤ gap σ η g N := by
    induction j with
    | zero => exact ⟨M, le_refl M, by simp⟩
    | succ j ih =>
      obtain ⟨N, hMN, hj⟩ := ih
      obtain ⟨n, hn, hneq⟩ := hne N
      have hle := hedge n (by omega)
      have hmono := gap_mono hedge hMN hn
      refine ⟨n + 1, by omega, ?_⟩
      have hs : gap σ η g (n + 1) = gap σ η g n + (σ n - g - (η (n + 1) - η n)) := by
        simp only [gap, Finset.sum_range_succ, Nat.cast_succ]; ring
      have : 1 ≤ σ n - g - (η (n + 1) - η n) := by omega
      push_cast
      linarith
  obtain ⟨N, hMN, hj⟩ := grow ((gap σ η g M).natAbs + C.natAbs + 1)
  have := bound N hMN
  have habs := neg_abs_le (gap σ η g M)
  have hC := le_abs_self C
  have hC0 := abs_nonneg C
  push_cast at hj
  linarith

/-- A monotone bounded sequence of naturals is eventually constant. -/
theorem eventually_const {f : ℕ → ℕ} {M R : ℕ} (hmono : ∀ n, M ≤ n → f n ≤ f (n + 1))
    (hR : ∀ n, f n ≤ R) : ∃ M' c, ∀ n, M' ≤ n → f n = c := by
  suffices key : ∀ k M, R - f M ≤ k → (∀ n, M ≤ n → f n ≤ f (n + 1)) →
      ∃ M' c, ∀ n, M' ≤ n → f n = c from key _ M le_rfl hmono
  intro k
  induction k with
  | zero =>
    intro M hk hm
    refine ⟨M, f M, fun n hn => ?_⟩
    have ge : f M ≤ f n := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact le_trans ih (hm n hn)
    have := hR n
    omega
  | succ k ih =>
    intro M hk hm
    have ge : ∀ n, M ≤ n → f M ≤ f n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact le_trans ih (hm n hn)
    by_cases h : ∀ n, M ≤ n → f n = f M
    · exact ⟨M, f M, h⟩
    · push Not at h
      obtain ⟨n, hn, hne⟩ := h
      have hlt : f M < f n := lt_of_le_of_ne (ge n hn) (Ne.symm hne)
      exact ih n (by have := hR n; omega) fun i hi => hm i (by omega)

/-! ## Orbit edges and balance -/

theorem orbit_edge {mask : ℕ} {ok : ℕ → ℕ → ℕ → Bool} (h : allEdges mask ok = true) (x : ℝ)
    (n p : ℕ) (hp : p < 4) (ha : mask.testBit (fine x n / 3) = true)
    (hb : mask.testBit (fine x (n + 1) / 3) = true) : ok (fine x n) p (fine x (n + 1)) = true := by
  unfold allEdges at h
  have one := List.all_eq_true.mp h (fine x n) (List.mem_range.mpr (fine_bounds x n).2.2)
  simp only [ha, Bool.not_true, Bool.false_or, List.all_eq_true] at one
  have mem : fine x (n + 1) ∈ [2 * fine x n % 360, (2 * fine x n + 1) % 360] := by
    simpa using fine_succ x n
  have := one p (List.mem_range.mpr hp) _ mem
  simpa only [hb, Bool.not_true, Bool.false_or] using this

theorem phase_succ (n p₀ : ℕ) : ((n + p₀) % 4 + 1) % 4 = (n + 1 + p₀) % 4 := by omega

private theorem bounded776 (w s b : ℤ) (h : 776 * |s| ≤ b) : 776 * (w * s) ≤ |w| * b := by
  calc
    _ ≤ 776 * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (776 * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Stream balance bounds the weighted score sum of any certificate. -/
theorem score_bal (q : E) (p₀ : ℕ) (x : ℝ) (N : ℕ) (B : ℤ)
    (hf : ∀ s ∈ streams9, 776 * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ 3 * N + B) :
    776 * ∑ n ∈ Finset.range N, score q.toC6 (fine x n) ((n + p₀) % 4) ≤
      3 * q.norm * N + q.norm * B := by
  rw [decompose6]
  have h0 (m : ℕ) (hm : (m, 0) ∈ streams9) : 776 * |pre m 0 x N| ≤ 3 * N + B := by
    simpa using hf (m, 0) hm
  have h1 (m j : ℕ) (hm : (m, j) ∈ streams9) : 776 * |P6 p₀ m j x N| ≤ 3 * N + B :=
    hf (m, j) hm
  simp only [E.toC6, E.norm]
  linarith only [bounded776 q.a _ _ (h0 1 (by decide)), bounded776 q.b _ _ (h0 3 (by decide)),
    bounded776 q.c _ _ (h0 5 (by decide)), bounded776 q.e1 _ _ (h1 1 1 (by decide)),
    bounded776 q.e2 _ _ (h1 1 2 (by decide)), bounded776 q.e4 _ _ (h1 1 4 (by decide)),
    bounded776 q.f1 _ _ (h1 3 1 (by decide)), bounded776 q.f2 _ _ (h1 3 2 (by decide)),
    bounded776 q.f8 _ _ (h1 3 8 (by decide))]

/-- The cofinal balance hypothesis in centered units, with an additive error `B`. -/
def Bal (p₀ : ℕ) (x : ℝ) (B : ℤ) : Prop :=
  ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9, 776 * |pre s.1 (2 ^ p₀ * s.2 % 15) x N| ≤ 3 * N + B

theorem height_nonneg (q : C6) (v p : ℕ) : 0 ≤ height q v p := by unfold height; positivity

/-- The certificate's inequality along the orbit, from a trapped time on. -/
theorem orbit_pays {q : E} {mask : ℕ} {ok : ℕ → ℕ → ℕ → Bool} (h : allEdges mask ok = true)
    (hok : ∀ v p t, ok v p t = true → q.pays v p t = true) (p₀ : ℕ) {x : ℝ} {M : ℕ}
    (ht : ∀ n, M ≤ n → mask.testBit (cell x n) = true) (n : ℕ) (hn : M ≤ n) :
    height q.toC6 (fine x (n + 1)) ((n + 1 + p₀) % 4) - height q.toC6 (fine x n) ((n + p₀) % 4) ≤
      score q.toC6 (fine x n) ((n + p₀) % 4) - q.gain := by
  have e := hok (fine x n) ((n + p₀) % 4) (fine x (n + 1))
    (orbit_edge h x n ((n + p₀) % 4) (Nat.mod_lt _ (by decide))
    (by rw [coarse]; exact ht n hn) (by rw [coarse]; exact ht (n + 1) (by omega)))
  simp only [E.pays, decide_eq_true_eq, phase_succ] at e
  exact e

/-- A strict stage-1 certificate forces escape. -/
theorem escape_strict {q : E} (hq : q.check = true) (hm : 3 * q.norm < 776 * q.gain) (p₀ : ℕ)
    {x : ℝ} {B : ℤ} (hb : Bal p₀ x B) : Escapes q.mask x := by
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  exact tele_strict (σ := fun n => score q.toC6 (fine x n) ((n + p₀) % 4))
    (η := fun n => height q.toC6 (fine x n) ((n + p₀) % 4))
    (orbit_pays hq (fun _ _ _ h => h) p₀ ht) (fun n => height_nonneg _ _ _)
    (fun L => by obtain ⟨N, hN, hf⟩ := hb L; exact ⟨N, hN, score_bal q p₀ x N B hf⟩) hm

/-! ## The critical set -/

theorem rank_lt (v p : ℕ) : rank v p < 2 ^ rankW := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **Set 19 at its exact margin.** -/
theorem crit_escape (p₀ : ℕ) {x : ℝ} {B : ℤ} (hb : Bal p₀ x B) : Escapes u19.mask x := by
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  have hc : allEdges u19.mask u19.pays = true := by
    have hmem : u19 ∈ es := List.getElem_mem (l := es) (n := 19) (by unfold es; simp)
    have := List.all_eq_true.mp es_checked u19 hmem
    simp only [Bool.and_eq_true] at this
    exact this.1
  let σ (n : ℕ) := score u19.toC6 (fine x n) ((n + p₀) % 4)
  let η (n : ℕ) := height u19.toC6 (fine x n) ((n + p₀) % 4)
  have hbal (q : E) : ∀ L : ℕ, ∃ N ≥ L,
      776 * ∑ n ∈ Finset.range N, score q.toC6 (fine x n) ((n + p₀) % 4) ≤
        3 * q.norm * N + q.norm * B :=
    fun L => by obtain ⟨N, hN, hf⟩ := hb L; exact ⟨N, hN, score_bal q p₀ x N B hf⟩
  obtain ⟨M1, htight⟩ := tele_critical (σ := σ) (η := η) (orbit_pays hc (fun _ _ _ h => h) p₀ ht)
    (fun n => height_nonneg _ _ _) (hbal u19) u19_exact
  -- the rank along the orbit
  let r (n : ℕ) := rank (fine x n) ((n + p₀) % 4)
  have step (n : ℕ) (hn : max M M1 ≤ n) :
      r n < r (n + 1) ∨ (r n = r (n + 1) ∧ stage2.any (fun c => c.2 == r n) = true ∧
        ∀ c ∈ stage2, c.2 = r n → c.1.pays (fine x n) ((n + p₀) % 4) (fine x (n + 1)) = true) := by
    have e := orbit_edge crit_checked x n ((n + p₀) % 4) (Nat.mod_lt _ (by decide))
      (by rw [coarse]; exact ht n (by omega)) (by rw [coarse]; exact ht (n + 1) (by omega))
    have ti : u19.tight (fine x n) ((n + p₀) % 4) (fine x (n + 1)) = true := by
      have := htight n (by omega)
      simp only [E.tight, phase_succ, beq_iff_eq]
      exact this
    simp only [ti, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq, phase_succ] at e
    rcases e with e | ⟨⟨e1, e2⟩, e3⟩
    · exact Or.inl e
    · refine Or.inr ⟨e1, e2, fun c hc hr => ?_⟩
      rcases e3 c hc with h | h
      · exact absurd hr h
      · exact h
  obtain ⟨M2, c, hconst⟩ := eventually_const (f := r) (M := max M M1) (R := 2 ^ rankW)
    (fun n hn => by rcases step n hn with h | ⟨h, -⟩ <;> omega) (fun n => (rank_lt _ _).le)
  set M3 := max M2 (max M M1)
  have same (n : ℕ) (hn : M3 ≤ n) := step n (by omega)
  have hr (n : ℕ) (hn : M3 ≤ n) : r n = c := hconst n (by omega)
  have eqs (n : ℕ) (hn : M3 ≤ n) : r n = r (n + 1) := by
    rw [hr n hn, hr (n + 1) (by omega)]
  obtain ⟨c0, hc0, hc0r⟩ : ∃ c0 ∈ stage2, c0.2 = c := by
    rcases same M3 le_rfl with h | ⟨-, h, -⟩
    · exact absurd (eqs M3 le_rfl) (by omega)
    · obtain ⟨c0, hc0, e⟩ := List.any_eq_true.mp h
      exact ⟨c0, hc0, by rw [beq_iff_eq.mp e, hr M3 le_rfl]⟩
  have hpay (n : ℕ) (hn : M3 ≤ n) :
      height c0.1.toC6 (fine x (n + 1)) ((n + 1 + p₀) % 4) -
        height c0.1.toC6 (fine x n) ((n + p₀) % 4) ≤
          score c0.1.toC6 (fine x n) ((n + p₀) % 4) - c0.1.gain := by
    rcases same n hn with h | ⟨-, -, h⟩
    · exact absurd (eqs n hn) (by omega)
    · have e := h c0 hc0 (by rw [hc0r, hr n hn])
      simpa only [E.pays, decide_eq_true_eq, phase_succ] using e
  have hm := List.all_eq_true.mp stage2_checked c0 hc0
  simp only [decide_eq_true_eq] at hm
  exact tele_strict (σ := fun n => score c0.1.toC6 (fine x n) ((n + p₀) % 4))
    (η := fun n => height c0.1.toC6 (fine x n) ((n + p₀) % 4)) hpay
    (fun n => height_nonneg _ _ _) (hbal c0.1) hm

/-! ## The endpoint theorem -/

theorem bal_of_freq {p₀ : ℕ} {x : ℝ} {B : ℕ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤ 3 * N / 1552 + B) :
    Bal p₀ x (1552 * B) := by
  intro L
  obtain ⟨N, hN, hf⟩ := freq L
  refine ⟨N, hN, fun s hs => ?_⟩
  have b := abs_le.mp (hf s hs)
  rw [pre_count]
  have br : (776 : ℝ) * |2 * (onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N| ≤
      3 * N + 1552 * B := by
    rw [← abs_of_pos (show (0 : ℝ) < 776 by norm_num), ← abs_mul, abs_le]
    constructor <;> linarith [b.1, b.2]
  exact_mod_cast br

/-- **The endpoint with a bounded additive error**: `3N/1552 + B` for any fixed `B` (so a finite
prefix, or boundedly many extra digits, cannot spoil the criterion). -/
theorem member_of_six_endpoint_add (p₀ B : ℕ) {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤ 3 * N / 1552 + B) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  have hb := bal_of_freq freq
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp es_coverage p hp)
  rw [← beq_iff_eq.mp eq]
  have hc := List.all_eq_true.mp es_checked q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨hchk, hs | h19⟩
  · exact escape_strict hchk hs p₀ hb
  · rw [h19]; exact crit_escape p₀ hb

/-- **Six translate streams suffice at the exact endpoint `3/1552`**, for each initial phase. -/
theorem member_of_six_endpoint (p₀ : ℕ) {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤ 3 * N / 1552) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t :=
  member_of_six_endpoint_add p₀ 0 fun L => by
    obtain ⟨N, hN, hf⟩ := freq L
    exact ⟨N, hN, fun s hs => by simpa using hf s hs⟩

/-- The endpoint theorem implies the `1/518` theorem. -/
example (p₀ : ℕ) {x : ℝ}
    (freq : ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 (2 ^ p₀ * s.2 % 15) x) N : ℝ) - N / 2| ≤ N / 518) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  refine member_of_six_endpoint p₀ fun L => ?_
  obtain ⟨N, hN, hf⟩ := freq L
  refine ⟨N, hN, fun s hs => le_trans (hf s hs) ?_⟩
  have : (0 : ℝ) ≤ N := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

end NormalNumbers.SqrtTwoRoutes.SixPhase
