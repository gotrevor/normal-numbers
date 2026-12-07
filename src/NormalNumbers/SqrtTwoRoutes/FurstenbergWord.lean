/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Furstenberg
import NormalNumbers.Disjunctive
import NormalNumbers.MahlerProductBlock

/-!
# One fixed power of three carries a word arbitrarily late (Furstenberg corollary)

Read `docs/sqrt-two-routes/windowed-blocks.md` ("One power of three").

**`exists_pow_three_frequently`**: for every irrational `x` and every finite binary word `W`
there is ONE exponent `m` such that `W` occurs in the binary expansion of `3^m x` at arbitrarily
late positions.  Moreover `m ≤ M(W)`, a bound depending on `W` alone (`exists_bound`), though the
successful `m` depends on `x`.  No value of `m` or `M(W)` is identified (the bound comes from a
finite subcover).

`sqrtTwo_quarterReturn` / `sqrtTwo_word_window`: bounded waiting time for `√2`; every window
`[N, 2N + C]` holds `W` in some `3^m √2`, `m ≤ M` (the `QuarterReturn` interface,
`word_window` re-homed on `cover_data`), from the quadratic bound `sqrtTwo_error_lower`.

`sqrtTwo_pow_three_bytes`: the instance `x = √2` for the bit string of any byte array, read most
significant bit first.  Applied to the frozen edition this says that one fixed power of three,
times `√2`, contains the entire edition at arbitrarily late positions.

Proof (compactness argument).  Let `U` be the open
`W` cylinder on the circle and `F` the set of points whose whole `⟨2, 3⟩` orbit misses `U`.
`F` is closed, invariant under `×2` and `×3`, and proper, so it is finite
(`Furstenberg.isClosed_invariant_finite_or_univ`, kernel-proved in this repo).  Every point of
`F` is torsion, so one `H ≥ 1` kills `F`.  For irrational `x`, `‖H 2^n x‖ ≥ 1/4` happens
arbitrarily late (`doubling_escape`: otherwise the error doubles each step and must be `0`).  The
compact set `K = {y : ‖H y‖ ≥ 1/4}` misses `F`, so finitely many preimages of `U` under `2^i 3^j`
cover it.  One `(i, j)` is used arbitrarily late.

Scope.  A classical-theorem corollary, not a statement about `√2` itself: nothing here shows
that `W` occurs in `√2`, or that one `m` serves every word.  It is compatible with
`PaddedFactor.forcing_needs_factor`, which concerns a finite family fixed before `x`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FurstenbergWord

open NormalNumbers Furstenberg Set Filter Topology

local notation "𝕋" => UnitAddCircle

/-- Points whose whole `⟨2, 3⟩` orbit misses `U`. -/
def Avoid (U : Set 𝕋) : Set 𝕋 := {y | ∀ i j : ℕ, (2 ^ i * 3 ^ j) • y ∉ U}

theorem avoid_closed {U : Set 𝕋} (hU : IsOpen U) : IsClosed (Avoid U) := by
  have : Avoid U = ⋂ i : ℕ, ⋂ j : ℕ, (fun y : 𝕋 => (2 ^ i * 3 ^ j) • y) ⁻¹' Uᶜ := by
    ext y; simp [Avoid]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    hU.isClosed_compl.preimage (continuous_nsmul _)

theorem avoid_maps (U : Set 𝕋) (a b : ℕ) :
    MapsTo ((2 ^ a * 3 ^ b) • · : 𝕋 → 𝕋) (Avoid U) (Avoid U) := by
  intro y hy i j
  show (2 ^ i * 3 ^ j) • ((2 ^ a * 3 ^ b) • y) ∉ U
  rw [← mul_nsmul', show 2 ^ i * 3 ^ j * (2 ^ a * 3 ^ b) = 2 ^ (i + a) * 3 ^ (j + b) by ring]
  exact hy _ _

theorem avoid_finite {U : Set 𝕋} (hU : IsOpen U) (hne : U.Nonempty) : (Avoid U).Finite := by
  have h2 : MapsTo (2 • · : 𝕋 → 𝕋) (Avoid U) (Avoid U) := by
    simpa using avoid_maps U 1 0
  have h3 : MapsTo (3 • · : 𝕋 → 𝕋) (Avoid U) (Avoid U) := by
    simpa using avoid_maps U 0 1
  rcases isClosed_invariant_finite_or_univ (p := 2) (q := 3) le_rfl (by norm_num)
    multIndep_two_three (avoid_closed hU) h2 h3 with h | h
  · exact h
  · obtain ⟨y, hy⟩ := hne
    have := (h ▸ mem_univ y : y ∈ Avoid U) 0 0
    simp at this
    exact absurd hy this

/-- One positive integer kills every point of a finite doubling-invariant set. -/
theorem exists_killer {F : Set 𝕋} (hF : F.Finite)
    (h2 : MapsTo (2 • · : 𝕋 → 𝕋) F F) : ∃ H : ℕ, 0 < H ∧ ∀ y ∈ F, H • y = 0 := by
  classical
  have htor : ∀ y ∈ F, IsOfFinAddOrder y := by
    intro y hy
    have hmem : ∀ n : ℕ, (2 ^ n) • y ∈ F := by
      intro n
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        have := h2 ih
        simp only at this
        rwa [← mul_nsmul', ← pow_succ'] at this
    obtain ⟨a, b, hab, heq⟩ := hF.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (2 ^ n) • y) hmem
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2 ^ b - 2 ^ a, Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) hab), ?_⟩
    have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
    have := congrArg (fun z => z - (2 ^ a) • y) heq.symm
    simp only [sub_self] at this
    rw [sub_nsmul _ hle, ← sub_eq_add_neg]; exact this
  refine ⟨∏ y ∈ hF.toFinset, addOrderOf y, ?_, ?_⟩
  · exact Finset.prod_pos fun y hy => (htor y (hF.mem_toFinset.1 hy)).addOrderOf_pos
  · intro y hy
    apply addOrderOf_dvd_iff_nsmul_eq_zero.1
    exact Finset.dvd_prod_of_mem _ (hF.mem_toFinset.2 hy)

/-- **Doubling escape**: for irrational `x` and `H ≥ 1`, `‖H 2^n x‖ ≥ 1/4` arbitrarily late. -/
theorem doubling_escape {x : ℝ} (hx : Irrational x) {H : ℕ} (hH : 0 < H) (N : ℕ) :
    ∃ n ≥ N, (1 : ℝ) / 4 ≤ ‖(((H : ℝ) * 2 ^ n * x : ℝ) : 𝕋)‖ := by
  by_contra hcon
  push Not at hcon
  set t : ℕ → ℝ := fun n => (H : ℝ) * 2 ^ n * x with ht
  set e : ℕ → ℝ := fun n => t n - round (t n) with he
  have hnorm : ∀ n, ‖((t n : ℝ) : 𝕋)‖ = |e n| := by
    intro n; rw [AddCircle.norm_eq]; simp [e]
  have hsmall : ∀ k, |e (N + k)| < 1 / 4 := fun k => by
    rw [← hnorm]; exact hcon _ (by omega)
  have hdouble : ∀ k, e (N + k + 1) = 2 * e (N + k) := by
    intro k
    have htt : t (N + k + 1) = 2 * t (N + k) := by simp only [t, pow_succ]; ring
    have hr : round (t (N + k + 1)) = 2 * round (t (N + k)) := by
      rw [htt, round_eq_iff]
      have h := abs_lt.1 (hsmall k)
      simp only [e] at h
      push_cast
      constructor <;> linarith [h.1, h.2]
    show t (N + k + 1) - round (t (N + k + 1)) = 2 * (t (N + k) - round (t (N + k)))
    rw [hr, htt]; push_cast; ring
  have hgrow : ∀ k, e (N + k) = 2 ^ k * e N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, hdouble, ih, pow_succ]; ring
  have hzero : e N = 0 := by
    by_contra hne
    have hpos : 0 < |e N| := abs_pos.2 hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (4 * |e N|)) (by norm_num : (1 : ℝ) < 2)
    have := hsmall k
    rw [hgrow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at this
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  apply hx
  refine ⟨(round (t N) : ℚ) / ((H : ℚ) * 2 ^ N), ?_⟩
  have hHN : (0 : ℝ) < (H : ℝ) * 2 ^ N := by positivity
  have : t N = round (t N) := by simp only [e] at hzero; linarith
  push_cast
  rw [div_eq_iff hHN.ne', ← this]
  simp only [t]; ring

/-- Open circle image of an open interval. -/
def cyl (a c : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Ioo a c

theorem cyl_open (a c : ℝ) : IsOpen (cyl a c) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem mem_cyl {a c t : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) :
    ((t : ℝ) : 𝕋) ∈ cyl a c ↔ Int.fract t ∈ Ioo a c := by
  constructor
  · rintro ⟨s, hs, hst⟩
    have h1 : s ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : Int.fract t ∈ Ico (0 : ℝ) (0 + 1) := ⟨Int.fract_nonneg t, by simpa using Int.fract_lt_one t⟩
    have : ((s : ℝ) : 𝕋) = ((Int.fract t : ℝ) : 𝕋) := by rw [hst, coe_fract]
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2] at this
    rw [← this]; exact hs
  · intro h; exact ⟨Int.fract t, h, coe_fract t⟩

/-- **The finite subcover, factored out.**  For a valid binary word `W` there are `H ≥ 1` and a
finite set `S` of pairs `(i, j)` such that, whenever `‖H 2^n x‖ ≥ 1/4`, some `(i, j) ∈ S` puts
`W` at position `n + i` of `3^j x`.  Uniform in `x` and `n`. -/
theorem cover_data (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ H : ℕ, 0 < H ∧ ∃ S : Finset (ℕ × ℕ), ∀ (x : ℝ) (n : ℕ),
      (1 : ℝ) / 4 ≤ ‖(((H : ℝ) * 2 ^ n * x : ℝ) : 𝕋)‖ →
        ∃ ij ∈ S, OccursAt 2 ((3 : ℝ) ^ ij.2 * x) W (n + ij.1) := by
  classical
  set a : ℝ := (blockNatVal 2 W : ℝ) / (2 : ℝ) ^ W.length
  set c : ℝ := ((blockNatVal 2 W : ℝ) + 1) / (2 : ℝ) ^ W.length
  have hpow : (0 : ℝ) < (2 : ℝ) ^ W.length := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hac : a < c := by
    simp only [a, c]; exact div_lt_div_of_pos_right (by linarith) hpow
  have hc1 : c ≤ 1 := by
    simp only [c]; rw [div_le_one hpow]
    exact_mod_cast Nat.succ_le_of_lt (blockNatVal_lt 2 W hW)
  set U := cyl a c
  have hUo : IsOpen U := cyl_open a c
  have hUne : U.Nonempty := ⟨(((a + c) / 2 : ℝ) : 𝕋), _, ⟨by linarith, by linarith⟩, rfl⟩
  have hF := avoid_finite hUo hUne
  obtain ⟨H, hH, hkill⟩ := exists_killer hF (by simpa using avoid_maps U 1 0)
  set K : Set 𝕋 := {y | (1 : ℝ) / 4 ≤ ‖H • y‖}
  have hKc : IsCompact K :=
    (isClosed_le continuous_const ((continuous_nsmul H).norm)).isCompact
  have hcover : K ⊆ ⋃ ij : ℕ × ℕ, (fun y : 𝕋 => (2 ^ ij.1 * 3 ^ ij.2) • y) ⁻¹' U := by
    intro y hy
    by_contra hno
    simp only [mem_iUnion, mem_preimage, not_exists] at hno
    have hyF : y ∈ Avoid U := fun i j => hno (i, j)
    have : ‖H • y‖ = 0 := by rw [hkill y hyF, norm_zero]
    have := hy.out
    linarith
  obtain ⟨S, hS⟩ := hKc.elim_finite_subcover _ (fun ij => hUo.preimage (continuous_nsmul _)) hcover
  refine ⟨H, hH, S, fun x n hb => ?_⟩
  have hnK : (((2 : ℝ) ^ n * x : ℝ) : 𝕋) ∈ K := by
    show (1 : ℝ) / 4 ≤ ‖H • (((2 : ℝ) ^ n * x : ℝ) : 𝕋)‖
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    simpa [mul_assoc] using hb
  have hit := hS hnK
  simp only [mem_iUnion, mem_preimage] at hit
  obtain ⟨⟨i, j⟩, hij, hmem⟩ := hit
  refine ⟨(i, j), hij, ?_⟩
  apply (occursAt_iff_orbit_mem 2 le_rfl _ W hW (n + i)).2
  have e : (2 ^ i * 3 ^ j) • (((2 : ℝ) ^ n * x : ℝ) : 𝕋)
      = (((2 : ℝ) ^ (n + i) * ((3 : ℝ) ^ j * x) : ℝ) : 𝕋) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; push_cast; ring_nf
  rw [e, mem_cyl ha0 hc1] at hmem
  simp only [orbit]; push_cast
  rw [mul_comm]
  exact Ioo_subset_Ico_self hmem

/-- **Uniform bound and fixed exponent.**  For every valid binary word `W` there is a
bound `M` (depending on `W` only) such that every irrational `x` has one `m ≤ M` with `W`
occurring in `3^m x` arbitrarily late. -/
theorem exists_bound (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ M : ℕ, ∀ x : ℝ, Irrational x → ∃ m ≤ M, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) W n := by
  classical
  obtain ⟨H, hH, S, hS⟩ := cover_data W hW
  refine ⟨S.sup Prod.snd, fun x hx => ?_⟩
  -- pigeonhole over the finite subcover, along the arbitrarily late quarter returns
  have hpig : ∃ ij ∈ S, ∃ᶠ n in atTop, OccursAt 2 ((3 : ℝ) ^ ij.2 * x) W (n + ij.1) := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ ij ∈ S, ¬ OccursAt 2 ((3 : ℝ) ^ ij.2 * x) W (n + ij.1) :=
      (eventually_all_finset S).2 fun ij hij => hno ij hij
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hb⟩ := doubling_escape hx hH N
    obtain ⟨ij, hij, hocc⟩ := hS x n hb
    exact hN n hn ij hij hocc
  obtain ⟨⟨i, j⟩, hij, hfreq⟩ := hpig
  refine ⟨j, Finset.le_sup (f := Prod.snd) hij, fun N => ?_⟩
  obtain ⟨n, hn, hocc⟩ := (frequently_atTop.1 hfreq) N
  exact ⟨n + i, by omega, hocc⟩

/-! ## Bounded waiting time -/

/-- Arithmetic input: a quarter turn away from the integers within a window `[N, 2N + C]`
(the predicate of `PowerThreeWindow.lean`). -/
def QuarterReturn (x : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, n ≤ 2 * N + C ∧
    (1 : ℝ) / 4 ≤ ‖(((H : ℝ) * 2 ^ n * x : ℝ) : 𝕋)‖

/-- **Windowed version** (`word_window`, re-homed on `cover_data`): from
`QuarterReturn x`, every window `[N, 2N + C]` holds `W` in some `3^m x`, `m ≤ M`.  Different
windows may use different `m`. -/
theorem word_window {x : ℝ} (ret : QuarterReturn x) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ M C : ℕ, ∀ N : ℕ, ∃ m ≤ M, ∃ n ≥ N, n ≤ 2 * N + C ∧ OccursAt 2 ((3 : ℝ) ^ m * x) W n := by
  classical
  obtain ⟨H, hH, S, hS⟩ := cover_data W hW
  obtain ⟨C, hC⟩ := ret H hH
  refine ⟨S.sup Prod.snd, C + S.sup Prod.fst, fun N => ?_⟩
  obtain ⟨n, hn, hupper, hb⟩ := hC N
  obtain ⟨⟨i, j⟩, hij, hocc⟩ := hS x n hb
  have hi : i ≤ S.sup Prod.fst := Finset.le_sup (f := Prod.fst) hij
  exact ⟨j, Finset.le_sup (f := Prod.snd) hij, n + i, by omega, by omega, hocc⟩

/-- Distance to the nearest integer as a circle norm. -/
theorem norm_coe_eq (t : ℝ) : ‖((t : ℝ) : 𝕋)‖ = |t - round t| := by
  rw [AddCircle.norm_eq]; simp

/-- While the circle norm stays below `1/4`, the signed error doubles. -/
theorem error_doubles {x : ℝ} {H N : ℕ} :
    ∀ k, (∀ i ≤ k, ‖(((H : ℝ) * 2 ^ (N + i) * x : ℝ) : 𝕋)‖ < 1 / 4) →
      (H : ℝ) * 2 ^ (N + k) * x - round ((H : ℝ) * 2 ^ (N + k) * x)
        = 2 ^ k * ((H : ℝ) * 2 ^ N * x - round ((H : ℝ) * 2 ^ N * x)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hsmall
    set t := (H : ℝ) * 2 ^ (N + k) * x
    have htt : (H : ℝ) * 2 ^ (N + (k + 1)) * x = 2 * t := by
      simp only [t, show N + (k + 1) = N + k + 1 by omega, pow_succ]; ring
    have hk := hsmall k (by omega)
    rw [norm_coe_eq] at hk
    have hr : round (2 * t) = 2 * round t := by
      rw [round_eq_iff]
      have h := abs_lt.1 hk
      push_cast
      constructor <;> linarith [h.1, h.2]
    have ih' := ih (fun i hi => hsmall i (by omega))
    rw [htt, hr, pow_succ]; push_cast
    linear_combination 2 * ih'

/-- **Quadratic lower bound**: `H 2^N √2` is at least `1/(4 H 2^N)` from the nearest integer,
because `2 (H 2^N)^2 − P^2` is a nonzero integer. -/
theorem sqrtTwo_error_lower {H N : ℕ} (hH : 0 < H) :
    1 / (4 * (H : ℝ) * 2 ^ N) ≤
      |(H : ℝ) * 2 ^ N * Real.sqrt 2 - round ((H : ℝ) * 2 ^ N * Real.sqrt 2)| := by
  set Q : ℝ := (H : ℝ) * 2 ^ N
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    nlinarith
  set t := Q * Real.sqrt 2
  set P : ℤ := round t
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_lo : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hround := abs_sub_round t
  have hpos : 0 < t + P := by
    have := abs_le.1 hround; nlinarith
  -- `t^2 - P^2` is a nonzero integer
  have hQint : ∃ q : ℕ, (q : ℝ) = Q := ⟨H * 2 ^ N, by push_cast; rfl⟩
  obtain ⟨q, hq⟩ := hQint
  have hsq : t ^ 2 = ((2 * q ^ 2 : ℕ) : ℝ) := by
    simp only [t]; push_cast; rw [hq]; nlinarith [hs2]
  have hne : (2 * q ^ 2 : ℤ) - P ^ 2 ≠ 0 := by
    intro h
    have hP : (P : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by exact_mod_cast (by linarith : (P ^ 2 : ℤ) = 2 * q ^ 2)
    have hq0 : (0 : ℝ) < q := by rw [hq]; linarith
    apply irrational_sqrt_two
    refine ⟨(|P| : ℚ) / q, ?_⟩
    push_cast
    rw [div_eq_iff hq0.ne']
    have h1 : (|(P : ℝ)|) ^ 2 = (Real.sqrt 2 * q) ^ 2 := by
      rw [sq_abs, hP, mul_pow, Real.sq_sqrt (by norm_num)]
    have := (pow_left_inj₀ (abs_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h1
    linarith
  have hge1 : (1 : ℝ) ≤ |t ^ 2 - (P : ℝ) ^ 2| := by
    rw [hsq]
    have : ((2 * q ^ 2 : ℕ) : ℝ) - (P : ℝ) ^ 2 = (((2 * q ^ 2 : ℤ) - P ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hfac : |t ^ 2 - (P : ℝ) ^ 2| = |t - P| * (t + P) := by
    rw [show t ^ 2 - (P : ℝ) ^ 2 = (t - P) * (t + P) by ring, abs_mul, abs_of_pos hpos]
  have hbound : t + P ≤ 4 * Q := by
    have := abs_le.1 hround; nlinarith
  rw [hfac] at hge1
  have h4Q : (0 : ℝ) < 4 * Q := by positivity
  rw [show (4 : ℝ) * H * 2 ^ N = 4 * Q by simp only [Q]; ring, div_le_iff₀ h4Q]
  nlinarith [abs_nonneg (t - P)]

/-- **`√2` returns a quarter turn within `[N, 2N + H + 2]`.** -/
theorem sqrtTwo_quarterReturn : QuarterReturn (Real.sqrt 2) := by
  intro H hH
  refine ⟨H + 2, fun N => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ i ≤ N + H + 2,
      ‖(((H : ℝ) * 2 ^ (N + i) * Real.sqrt 2 : ℝ) : 𝕋)‖ < 1 / 4 :=
    fun i hi => hcon (N + i) (by omega) (by omega)
  have hd := error_doubles (x := Real.sqrt 2) (H := H) (N := N) (N + H + 2) hsmall
  have hlast := hsmall (N + H + 2) le_rfl
  rw [norm_coe_eq, hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (N + H + 2))] at hlast
  have hlow := sqrtTwo_error_lower (N := N) hH
  have hH' : (H : ℝ) < 2 ^ H := by exact_mod_cast Nat.lt_two_pow_self
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have key : (1 : ℝ) ≤ 2 ^ (N + H + 2) * (1 / (4 * (H : ℝ) * 2 ^ N)) := by
    rw [pow_add, pow_add, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 ^ (N + H + 2))
  linarith

/-- Teeth: the predicate fails for a rational, e.g. `0`. -/
theorem not_quarterReturn_zero : ¬ QuarterReturn 0 := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos
  obtain ⟨n, -, -, hb⟩ := hC 0
  simp at hb
  linarith

/-- **`√2` windowed**: for every binary word `W` there are `M, C` such that every window
`[N, 2N + C]` holds `W` in some `3^m √2` with `m ≤ M`. -/
theorem sqrtTwo_word_window (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ M C : ℕ, ∀ N : ℕ, ∃ m ≤ M, ∃ n ≥ N, n ≤ 2 * N + C ∧
      OccursAt 2 ((3 : ℝ) ^ m * Real.sqrt 2) W n :=
  word_window sqrtTwo_quarterReturn W hW

/-- **One fixed power of three carries `W` arbitrarily late.** -/
theorem exists_pow_three_frequently {x : ℝ} (hx : Irrational x) (W : List ℕ)
    (hW : ∀ d ∈ W, d < 2) : ∃ m : ℕ, ∀ N, ∃ n ≥ N, OccursAt 2 ((3 : ℝ) ^ m * x) W n := by
  obtain ⟨M, hM⟩ := exists_bound W hW
  obtain ⟨m, -, hm⟩ := hM x hx
  exact ⟨m, hm⟩

/-- **In the Mahler-block vocabulary**: for every binary word `W`, the finite family
`{3^m : m ≤ M(W)}` is a binary word block for `{W}` (`Adder.IsWordSetBlock`).  By
`PaddedFactor.forcing_needs_factor` one of these powers must spell `W` in its padded binary
expansion, consistent with the leading binary digits of `3^m` being dense. -/
theorem isWordSetBlock_pow_three (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ M : ℕ, Adder.IsWordSetBlock 2 {W} ((Finset.range (M + 1)).image (3 ^ ·)) := by
  obtain ⟨M, hM⟩ := exists_bound W hW
  refine ⟨M, fun X hX => ?_⟩
  obtain ⟨m, hm, hocc⟩ := hM X hX
  refine ⟨3 ^ m, Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), rfl⟩, ?_⟩
  intro w hw N
  rw [Set.mem_singleton_iff.1 hw]
  obtain ⟨n, hn, h⟩ := hocc N
  exact ⟨n, hn, by push_cast; exact h⟩

/-- Bit `j` of a byte array, most significant bit of each byte first. -/
def bitAt (bytes : ByteArray) (j : ℕ) : ℕ := (bytes[j / 8]!).toNat / 2 ^ (7 - j % 8) % 2

/-- **`√2` instance for any byte string**: one fixed `m` such that `3^m √2` contains the bits
of `bytes` as one contiguous block at arbitrarily late positions. -/
theorem sqrtTwo_pow_three_bytes (bytes : ByteArray) :
    ∃ m : ℕ, ∀ N, ∃ n ≥ N, ∀ j < 8 * bytes.size,
      digitOf 2 (Int.fract ((3 : ℝ) ^ m * Real.sqrt 2)) (n + j) = bitAt bytes j := by
  let word := (List.range (8 * bytes.size)).map (bitAt bytes)
  have valid : ∀ d ∈ word, d < 2 := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ (by decide)
  obtain ⟨m, hm⟩ := exists_pow_three_frequently irrational_sqrt_two word valid
  refine ⟨m, fun N => ?_⟩
  obtain ⟨n, hn, hit⟩ := hm N
  refine ⟨n, hn, fun j hj => ?_⟩
  have hlen : j < word.length := by simpa [word] using hj
  simpa [word] using hit j hlen

end NormalNumbers.SqrtTwoRoutes.FurstenbergWord
