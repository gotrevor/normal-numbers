/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourEndpointData
import NormalNumbers.SqrtTwoRoutes.FourCounts

/-!
# Four counts at the inclusive endpoint `1/26`

`FourCounts.member_of_four` works at tolerance `N/27`; the first-stage certificates have margin
exactly `1/13` on six critical sets, so `1/26` is the candidate endpoint.  Here the inclusive
endpoint is proved, even with a bounded additive error `B` (`member_of_four_endpoint`), by
critical telescoping (secondary certificates):

* `Kills B ok`: no orbit that eventually follows `ok`-edges of the 120-cell graph is balanced
  (`13 |column sum| ≤ N + B` for all four columns, cofinally).
* `kill_strict`: a certificate paying on `ok`-edges with margin above `1/13`.
* `kill_crit`: margin exactly `1/13`.  Then the steps are eventually tight (`tele_crit_gen`),
  the rank of the tight graph is eventually constant, so the orbit eventually follows the
  child edges of one cyclic component (`childOk`), which a child certificate kills.
* `critOK`: one kernel Boolean per critical set for the whole tree; set 23 needs a second
  critical level (component of cell 7, grandchildren at cells 11 and 56).

Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourCounts

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord

/-! ## Edges, balance, kills -/

/-- Every `ok`-edge of the 120-cell graph satisfies `pay`. -/
def allPairs (ok pay : ℕ → ℕ → Bool) : Bool :=
  (List.range 120).all fun v => [2 * v % 120, (2 * v + 1) % 120].all fun w => !ok v w || pay v w

/-- The edge pays `score - gain`. -/
def F4.pays (q : F4) (v w : ℕ) : Bool := decide (q.ht w - q.ht v ≤ q.score v - q.gain)

/-- The edge is tight. -/
def F4.tight (q : F4) (v w : ℕ) : Bool := q.ht w - q.ht v == q.score v - q.gain

theorem orbit_pair {ok pay : ℕ → ℕ → Bool} (h : allPairs ok pay = true) (x : ℝ) (n : ℕ)
    (ho : ok (cell x n) (cell x (n + 1)) = true) : pay (cell x n) (cell x (n + 1)) = true := by
  unfold allPairs at h
  have one := List.all_eq_true.mp h (cell x n) (List.mem_range.mpr (cell_bounds x n).2.2)
  have mem : cell x (n + 1) ∈ [2 * cell x n % 120, (2 * cell x n + 1) % 120] := by
    simpa using cell_succ x n
  have := List.all_eq_true.mp one _ mem
  simpa only [ho, Bool.not_true, Bool.false_or] using this

/-- Cofinal balance of the four column sums at scale `13`, additive error `B`. -/
def Bal4 (x : ℝ) (B : ℤ) : Prop :=
  ∀ L : ℕ, ∃ N ≥ L, 13 * |∑ n ∈ Finset.range N, c1 (cell x n)| ≤ N + B ∧
    13 * |∑ n ∈ Finset.range N, c2 (cell x n)| ≤ N + B ∧
    13 * |∑ n ∈ Finset.range N, c3 (cell x n)| ≤ N + B ∧
    13 * |∑ n ∈ Finset.range N, c4 (cell x n)| ≤ N + B

/-- No orbit eventually following `ok`-edges is balanced. -/
def Kills (B : ℤ) (ok : ℕ → ℕ → Bool) : Prop :=
  ∀ x : ℝ, ∀ M : ℕ, (∀ n, M ≤ n → ok (cell x n) (cell x (n + 1)) = true) → ¬ Bal4 x B

private theorem bounded13 (w s b : ℤ) (h : 13 * |s| ≤ b) : 13 * (w * s) ≤ |w| * b := by
  calc
    _ ≤ 13 * |w * s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by decide)
    _ = |w| * (13 * |s|) := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem score_bal4 (q : F4) (x : ℝ) (N : ℕ) (B : ℤ)
    (h1 : 13 * |∑ n ∈ Finset.range N, c1 (cell x n)| ≤ N + B)
    (h2 : 13 * |∑ n ∈ Finset.range N, c2 (cell x n)| ≤ N + B)
    (h3 : 13 * |∑ n ∈ Finset.range N, c3 (cell x n)| ≤ N + B)
    (h4 : 13 * |∑ n ∈ Finset.range N, c4 (cell x n)| ≤ N + B) :
    13 * ∑ n ∈ Finset.range N, q.score (cell x n) ≤ q.norm * (N + B) := by
  simp only [F4.score, F4.norm, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [bounded13 q.s1 _ _ h1, bounded13 q.s2 _ _ h2, bounded13 q.s3 _ _ h3,
    bounded13 q.s4 _ _ h4]

theorem ht_nonneg (q : F4) (v : ℕ) : 0 ≤ q.ht v := by unfold F4.ht; positivity

theorem edge_of_pays {q : F4} {v w : ℕ} (h : q.pays v w = true) :
    q.ht w - q.ht v ≤ q.score v - q.gain := by
  simpa [F4.pays] using h

/-- **A strict certificate kills.** -/
theorem kill_strict {B : ℤ} (_hB : 0 ≤ B) {ok : ℕ → ℕ → Bool} {q : F4}
    (hp : allPairs ok q.pays = true) (hm : q.norm < 13 * q.gain) : Kills B ok := by
  intro x M hok hbal
  have hn : 0 ≤ q.norm := by unfold F4.norm; positivity
  exact SixPhase.tele_loose (σ := fun n => q.score (cell x n)) (η := fun n => q.ht (cell x n))
    (g := q.gain) (A := 13) (K := q.norm) (C := q.norm * B) (M := M)
    (fun n hn => edge_of_pays (orbit_pair hp x n (hok n hn))) (fun n => ht_nonneg q _)
    (by decide)
    (fun L => by
      obtain ⟨N, hN, h1, h2, h3, h4⟩ := hbal L
      exact ⟨N, hN, by have := score_bal4 q x N B h1 h2 h3 h4; linarith⟩)
    hm

/-- **Critical telescope at any scale**: at `K = A g` the steps are eventually tight. -/
theorem tele_crit_gen {σ η : ℕ → ℤ} {g A K C : ℤ} {M : ℕ}
    (hedge : ∀ n, M ≤ n → η (n + 1) - η n ≤ σ n - g) (hη : ∀ n, 0 ≤ η n) (hA : 1 ≤ A)
    (hbal : ∀ L : ℕ, ∃ N ≥ L, A * ∑ n ∈ Finset.range N, σ n ≤ K * N + C)
    (hm : K = A * g) : ∃ M', ∀ n, M' ≤ n → η (n + 1) - η n = σ n - g := by
  have bound (N : ℕ) (hN : M ≤ N) : A * SixPhase.gap σ η g N ≤ C := by
    obtain ⟨N', hN', hb⟩ := hbal N
    have hmono := SixPhase.gap_mono hedge hN hN'
    have h2 := hη N'
    have e1 : A * SixPhase.gap σ η g N ≤ A * SixPhase.gap σ η g N' :=
      mul_le_mul_of_nonneg_left hmono (by omega)
    have e2 : 0 ≤ A * η N' := mul_nonneg (by omega) h2
    have e3 : A * SixPhase.gap σ η g N' =
        A * ∑ n ∈ Finset.range N', σ n - A * g * N' - A * η N' := by
      simp only [SixPhase.gap]; ring
    rw [hm] at hb
    linarith
  by_contra hne
  push Not at hne
  have grow (j : ℕ) : ∃ N, M ≤ N ∧ SixPhase.gap σ η g M + j ≤ SixPhase.gap σ η g N := by
    induction j with
    | zero => exact ⟨M, le_refl M, by simp⟩
    | succ j ih =>
      obtain ⟨N, hMN, hj⟩ := ih
      obtain ⟨n, hn, hneq⟩ := hne N
      have hle := hedge n (by omega)
      have hmono := SixPhase.gap_mono hedge hMN hn
      refine ⟨n + 1, by omega, ?_⟩
      have hs : SixPhase.gap σ η g (n + 1) =
          SixPhase.gap σ η g n + (σ n - g - (η (n + 1) - η n)) := by
        simp only [SixPhase.gap, Finset.sum_range_succ, Nat.cast_succ]; ring
      have : 1 ≤ σ n - g - (η (n + 1) - η n) := by omega
      push_cast
      linarith
  set G := SixPhase.gap σ η g M
  obtain ⟨N, hMN, hj⟩ := grow (G.natAbs + C.natAbs + 1)
  have hb := bound N hMN
  push_cast at hj
  have habs := neg_abs_le G
  have hC := le_abs_self C
  have hpos : 0 ≤ SixPhase.gap σ η g N - (|C| + 1) := by linarith
  have hg : 0 ≤ SixPhase.gap σ η g N := by linarith [abs_nonneg C]
  have hm1 := mul_le_mul_of_nonneg_right hA hg
  have : (|C| + 1) ≤ A * SixPhase.gap σ η g N := by linarith
  linarith

/-- The child edges of the component of rank `r`. -/
def childOk (ok : ℕ → ℕ → Bool) (q : F4) (rk : List ℕ) (r : ℕ) (v w : ℕ) : Bool :=
  ok v w && q.tight v w && rk.getD v 0 == r && rk.getD w 0 == r

/-- Along tight `ok`-edges the rank does not drop, and stays only inside a listed component. -/
def rankOK (ok : ℕ → ℕ → Bool) (q : F4) (rk : List ℕ) (rs : List ℕ) : Bool :=
  allPairs ok fun v w => !q.tight v w || decide (rk.getD v 0 < rk.getD w 0) ||
    (rk.getD v 0 == rk.getD w 0 && rs.contains (rk.getD v 0))

/-- **A critical certificate kills** once every cyclic component of its tight graph does. -/
theorem kill_crit {B : ℤ} {ok : ℕ → ℕ → Bool} {q : F4} {rk rs : List ℕ}
    (hp : allPairs ok q.pays = true) (hx : q.norm = 13 * q.gain) (hr : rankOK ok q rk rs = true)
    (hR : ∀ v, rk.getD v 0 ≤ 1024) (hk : ∀ r ∈ rs, Kills B (childOk ok q rk r)) :
    Kills B ok := by
  intro x M hok hbal
  obtain ⟨M1, htight⟩ := tele_crit_gen (σ := fun n => q.score (cell x n))
    (η := fun n => q.ht (cell x n)) (g := q.gain) (A := 13) (K := q.norm) (C := q.norm * B)
    (M := M) (fun n hn => edge_of_pays (orbit_pair hp x n (hok n hn))) (fun n => ht_nonneg q _)
    (by decide)
    (fun L => by
      obtain ⟨N, hN, h1, h2, h3, h4⟩ := hbal L
      exact ⟨N, hN, by have := score_bal4 q x N B h1 h2 h3 h4; linarith⟩)
    hx
  let f (n : ℕ) := rk.getD (cell x n) 0
  have step (n : ℕ) (hn : max M M1 ≤ n) :
      f n < f (n + 1) ∨ (f n = f (n + 1) ∧ f n ∈ rs) := by
    have e := orbit_pair hr x n (hok n (by omega))
    have ti : q.tight (cell x n) (cell x (n + 1)) = true := by
      simp only [F4.tight, beq_iff_eq]; exact htight n (by omega)
    simp only [ti, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
    rcases e with e | ⟨e1, e2⟩
    · exact Or.inl e
    · exact Or.inr ⟨e1, e2⟩
  obtain ⟨M2, c, hconst⟩ := eventually_const_four (f := f) (M := max M M1)
    (fun n hn => by rcases step n hn with h | ⟨h, -⟩ <;> omega) (fun n => hR _)
  set M3 := max M2 (max M M1)
  have hc : c ∈ rs := by
    rcases step M3 (by omega) with h | ⟨-, h⟩
    · have := hconst M3 (by omega); have := hconst (M3 + 1) (by omega); omega
    · rwa [hconst M3 (by omega)] at h
  refine hk c hc x M3 (fun n hn => ?_) hbal
  have ti : q.tight (cell x n) (cell x (n + 1)) = true := by
    simp only [F4.tight, beq_iff_eq]; exact htight n (by omega)
  have h1 := hconst n (by omega)
  have h2 := hconst (n + 1) (by omega)
  simp only [childOk, hok n (by omega), ti, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1, h2⟩
where
  eventually_const_four {f : ℕ → ℕ} {M : ℕ} (hmono : ∀ n, M ≤ n → f n ≤ f (n + 1))
      (hR : ∀ n, f n ≤ 1024) : ∃ M' c, ∀ n, M' ≤ n → f n = c :=
    SixPhase.eventually_const hmono hR

/-! ## The certificate trees -/

def rkBound (rk : List ℕ) : Bool := rk.all (· ≤ 1024)

theorem getD_le {rk : List ℕ} (h : rkBound rk = true) (v : ℕ) : rk.getD v 0 ≤ 1024 := by
  unfold rkBound at h
  rw [List.getD_eq_getElem?_getD]
  cases hv : rk[v]? with
  | none => simp
  | some a =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_of_getElem? hv))

/-- A strict child checks. -/
def leafOK (ok : ℕ → ℕ → Bool) (c : F4) : Bool :=
  allPairs ok c.pays && decide (c.norm < 13 * c.gain)

/-- A critical node with strict children checks. -/
def midOK (ok : ℕ → ℕ → Bool) (q : F4) (rk : List ℕ) (ls : List (ℕ × F4)) : Bool :=
  allPairs ok q.pays && q.norm == 13 * q.gain && rankOK ok q rk (ls.map (·.1)) && rkBound rk &&
    ls.all fun c => leafOK (childOk ok q rk c.1) c.2

/-- A critical set checks: strict children and critical children with strict grandchildren. -/
def critOK (ok : ℕ → ℕ → Bool) (q : F4) (rk : List ℕ) (ls : List (ℕ × F4))
    (cs : List (ℕ × F4 × List ℕ × List (ℕ × F4))) : Bool :=
  allPairs ok q.pays && q.norm == 13 * q.gain &&
    rankOK ok q rk (ls.map (·.1) ++ cs.map (·.1)) && rkBound rk &&
    (ls.all fun c => leafOK (childOk ok q rk c.1) c.2) &&
    cs.all fun c => midOK (childOk ok q rk c.1) c.2.1 c.2.2.1 c.2.2.2

theorem leaf_kills {B : ℤ} (hB : 0 ≤ B) {ok : ℕ → ℕ → Bool} {c : F4}
    (h : leafOK ok c = true) : Kills B ok := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact kill_strict hB h.1 h.2

theorem mid_kills {B : ℤ} (hB : 0 ≤ B) {ok : ℕ → ℕ → Bool} {q : F4} {rk : List ℕ}
    {ls : List (ℕ × F4)} (h : midOK ok q rk ls = true) : Kills B ok := by
  simp only [midOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hx⟩, hr⟩, hb⟩, hl⟩ := h
  refine kill_crit hp hx hr (getD_le hb) fun r hr' => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr'
  exact leaf_kills hB (List.all_eq_true.mp hl c hc)

theorem crit_kills {B : ℤ} (hB : 0 ≤ B) {ok : ℕ → ℕ → Bool} {q : F4} {rk : List ℕ}
    {ls : List (ℕ × F4)} {cs : List (ℕ × F4 × List ℕ × List (ℕ × F4))}
    (h : critOK ok q rk ls cs = true) : Kills B ok := by
  simp only [critOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hx⟩, hr⟩, hb⟩, hl⟩, hc⟩ := h
  refine kill_crit hp hx hr (getD_le hb) fun r hr' => ?_
  rcases List.mem_append.mp hr' with h1 | h1
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h1
    exact leaf_kills hB (List.all_eq_true.mp hl c hc')
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp h1
    exact mid_kills hB (List.all_eq_true.mp hc c hc')

/-- Trapped edges of a mask. -/
def maskOk (m : ℕ) (v w : ℕ) : Bool := m.testBit v && m.testBit w

/-- The six critical sets with their trees. -/
def crits : List (F4 × List ℕ × List (ℕ × F4) × List (ℕ × F4 × List ℕ × List (ℕ × F4))) :=
  [(f0, r0, L0, C0), (f2, r2, L2, C2), (f14, r14, L14, C14), (f23, r23, L23, C23),
   (f27, r27, L27, C27), (f28, r28, L28, C28)]

theorem crits_ok : crits.all (fun c => critOK (maskOk c.1.mask) c.1 c.2.1 c.2.2.1 c.2.2.2) = true := by
  decide +kernel

/-- Every certificate is strict or critical with a checked tree. -/
theorem fs_split : fs.all (fun q => decide (q.norm < 13 * q.gain) ||
    crits.any (fun c => c.1.mask == q.mask)) = true := by
  decide +kernel

theorem fs_pays : fs.all (fun q => allPairs (maskOk q.mask) q.pays) = true := by
  decide +kernel

theorem mask_kills {B : ℤ} (hB : 0 ≤ B) {q : F4} (hq : q ∈ fs) : Kills B (maskOk q.mask) := by
  have hs := List.all_eq_true.mp fs_split q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | hs
  · exact kill_strict hB (List.all_eq_true.mp fs_pays q hq) hs
  · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hs
    rw [← beq_iff_eq.mp he]
    exact crit_kills hB (List.all_eq_true.mp crits_ok c hc)

/-! ## The endpoint theorem -/

theorem centered26 {c N B : ℕ} (h : |(c : ℝ) - N / 2| ≤ N / 26 + B) :
    13 * |2 * (c : ℤ) - N| ≤ N + 26 * B := by
  have b := abs_le.mp h
  have br : (13 : ℝ) * |2 * (c : ℝ) - N| ≤ N + 26 * B := by
    rw [← abs_of_pos (show (0 : ℝ) < 13 by norm_num), ← abs_mul, abs_le]
    constructor <;> linarith [b.1, b.2]
  exact_mod_cast br

/-- **Four counts at the inclusive endpoint `1/26`, with bounded additive error.**  If at
arbitrarily large `N` the ones of `x` and of `3x` and the adjacent changes of `x` and of `5x` are
all within `N/26 + B` of `N/2`, some member of `x, 3x, 5x` has all eight triples recurrent. -/
theorem member_of_four_endpoint (B : ℕ) {x : ℝ}
    (h : ∀ L : ℕ, ∃ N ≥ L, |(onesCount x N : ℝ) - N / 2| ≤ N / 26 + B ∧
      |(onesCount (3 * x) N : ℝ) - N / 2| ≤ N / 26 + B ∧
      |(changes x N : ℝ) - N / 2| ≤ N / 26 + B ∧
      |(changes (5 * x) N : ℝ) - N / 2| ≤ N / 26 + B) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t := by
  have hbal : Bal4 x (26 * B) := by
    intro L
    obtain ⟨N, hN, h1, h2, h3, h4⟩ := h L
    have e1 := col_one (m := 1) (Or.inl rfl) x N
    have e3 := col_one (m := 3) (Or.inr (Or.inl rfl)) x N
    have p1 := col_pair (m := 1) (Or.inl rfl) x N
    have p5 := col_pair (m := 5) (Or.inr (Or.inr rfl)) x N
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e3 p1 p5
    refine ⟨N, hN, ?_, ?_, ?_, ?_⟩
    · simp only [c1]; rw [e1]; exact centered26 h1
    · simp only [c2]; rw [e3]; exact centered26 h2
    · simp only [c3]; rw [p1]; exact centered26 h3
    · simp only [c4]; rw [p5]; exact centered26 h4
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp fs_coverage p hp)
  rw [← beq_iff_eq.mp eq]
  by_contra hx
  obtain ⟨M, ht⟩ := BalanceDrift.trapped_of_not_escapes hx
  exact mask_kills (by positivity) hq x M
    (fun n hn => by simp only [maskOk, ht n hn, ht (n + 1) (by omega), Bool.and_self]) hbal

end NormalNumbers.SqrtTwoRoutes.FourCounts
