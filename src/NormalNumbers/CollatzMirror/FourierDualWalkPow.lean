/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualDeepDelta

/-!
# The dual Proposition 7.3 with every polynomial rate

Lane G, lap 17.  `FourierDualWalk.lean` runs the dual
Proposition 7.8 induction with the exponent fixed at `A = 2`.  Here the same three cases run with
any `A`:

* white points: `TwhiteA A = ⌈2A/γ⌉ + 2`, since `(1 - γ)(1 + 2/s)^A ≤ (1 - γ) e^{2A/s} ≤ 1`;
* shallow black runs: run budget `K0A A = ⌈8A/γ⌉ + 4`, since `(1 - γ/2)(t/(t - n - 2))^A ≤ 1` when
  `4A(n + 2) ≤ γ t` (`one_sub_mul_pow_le'`);
* deep black runs: `cosF_deep_delta` at `δ = (5/13)^A`, since an admissible run of class `n` has
  `13 n < 8 t` (`run_lt_of_adm`).

`cosF_decay_pow A`: `cosF t x ≤ C_A / t^A` at every admissible point, hence
`exists_uniform_cosW_pow`: one constant for every unit twist `c`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-! ## Elementary ratio bounds -/

/-- `(1 + a)^A ≤ e^{A a}`. -/
theorem one_add_pow_le_exp (A : ℕ) {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ A ≤ Real.exp (A * a) := by
  rw [Real.exp_nat_mul]
  have h := Real.add_one_le_exp a
  exact pow_le_pow_left₀ (by linarith) (by linarith) A

/-- `(1 - g) t^A ≤ u^A` when `t ≤ u (1 + a)` and `A a ≤ g ≤ 1`. -/
theorem one_sub_mul_pow_le {A : ℕ} {g a t u : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (htu : t ≤ u * (1 + a)) (hAa : A * a ≤ g) (hg1 : g ≤ 1) :
    (1 - g) * t ^ A ≤ u ^ A := by
  have h1 : t ^ A ≤ u ^ A * (1 + a) ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ht htu A
  have h2 : (1 + a) ^ A ≤ Real.exp g :=
    (one_add_pow_le_exp A ha).trans (Real.exp_le_exp.mpr hAa)
  have h3 : (1 - g) * Real.exp g ≤ 1 := by
    have h4 := Real.add_one_le_exp (-g)
    have hexp : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos g).le
    linarith
  have hg0 : 0 ≤ 1 - g := by linarith
  have huA : 0 ≤ u ^ A := pow_nonneg hu A
  calc (1 - g) * t ^ A ≤ (1 - g) * (u ^ A * (1 + a) ^ A) := mul_le_mul_of_nonneg_left h1 hg0
    _ ≤ (1 - g) * (u ^ A * Real.exp g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 huA) hg0
    _ = u ^ A * ((1 - g) * Real.exp g) := by ring
    _ ≤ u ^ A * 1 := mul_le_mul_of_nonneg_left h3 huA
    _ = u ^ A := mul_one _

/-- The same in multiplicative form: `t² ≤ u (t + b)` and `A b ≤ g t`. -/
theorem one_sub_mul_pow_le' {A : ℕ} {g b t u : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (hb : 0 ≤ b)
    (htu : t * t ≤ u * (t + b)) (hAb : A * b ≤ g * t) (hg1 : g ≤ 1) :
    (1 - g) * t ^ A ≤ u ^ A := by
  refine one_sub_mul_pow_le (a := b / t) hu ht.le (div_nonneg hb ht.le) ?_ ?_ hg1
  · have key : t * t ≤ (u + u * b / t) * t := by
      rw [add_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    have := le_of_mul_le_mul_right key ht
    calc t ≤ u + u * b / t := this
      _ = u * (1 + b / t) := by rw [mul_add, mul_one, mul_div_assoc']
  · rw [mul_div_assoc', div_le_iff₀ ht]
    exact hAb

/-! ## The induction hypothesis with exponent `A` -/

/-- The bound `C / s^A` at every admissible point of every earlier time `s < t`. -/
def DecayBelowA (A : ℕ) (C : ℝ) (t : ℕ) : Prop :=
  ∀ s < t, ∀ x : ℝ, Adm s x → cosF s x ≤ C / ((max s 1 : ℕ) : ℝ) ^ A

theorem DecayBelowA.mono {A : ℕ} {C : ℝ} {t t' : ℕ} (h : DecayBelowA A C t) (ht : t' ≤ t) :
    DecayBelowA A C t' := fun s hs x hx => h s (by omega) x hx

/-- The raw white step: from a white admissible point at time `s + 1`, the bound at time `s`
improves by the factor `1 - γ`. -/
theorem cosF_white_rawA {A : ℕ} {C : ℝ} {s : ℕ} (hs1 : 1 ≤ s) (hD : DecayBelowA A C (s + 1))
    {x : ℝ} (hx : Adm (s + 1) x) (hw : epsW < |x - round x|) :
    cosF (s + 1) x ≤ C / (s : ℝ) ^ A * (1 - gamW) := by
  have hchild : ∀ b : ℕ, cosF s (9 * 2 ^ b * x) ≤ C / (s : ℝ) ^ A := by
    intro b
    have := hD s (by omega) _ (adm_child hx b)
    rwa [show max s 1 = s by omega] at this
  have h1 := cosF_succ_le s x _ hchild
  have hcos := abs_cos_le_of_white hw
  have hgam : 1 - (1 - |Real.cos (Real.pi * x)|) / 4 ≤ 1 - gamW := by unfold gamW; linarith
  have hC : 0 ≤ C / (s : ℝ) ^ A := (cosF_nonneg _ _).trans (hchild 0)
  calc cosF (s + 1) x ≤ C / (s : ℝ) ^ A * (1 - (1 - |Real.cos (Real.pi * x)|) / 4) := h1
    _ ≤ C / (s : ℝ) ^ A * (1 - gamW) := by gcongr


/-- **One step of a black run.**  If the in-run children obey the bound `B = C(1-γ/2)/(t-n-2)^A`,
so does the point: in-run children carry `1 - γ/2`, white exits `1 - γ`, black exits `1`, and the
black exits (gap `≥ b* + 7`, `b*` the first exiting gap) weigh at most half the exits. -/
theorem cosF_run_stepA {A : ℕ} {C : ℝ} (hC : 0 ≤ C) {n t : ℕ} (ht : n + 4 ≤ t) (hD : DecayBelowA A C t)
    {x : ℝ} (hx : Adm t x) (hbl : |x - round x| ≤ epsW)
    (hdepth : epsW < 36 ^ (n + 1) * |x - round x|)
    (hin : ∀ b : ℕ, 2 ≤ b → |9 * 2 ^ b * (x - round x)| ≤ epsW →
      cosF (t - 1) (9 * 2 ^ b * x) ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ A) :
    cosF t x ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ A := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs2 : 2 ≤ s := by omega
  set y := x - round x with hy
  have hden : (0 : ℝ) < ((s + 1 - n - 2 : ℕ) : ℝ) := by
    have : 0 < s + 1 - n - 2 := by omega
    exact_mod_cast this
  set D : ℝ := C / ((s + 1 - n - 2 : ℕ) : ℝ) ^ A with hDdef
  have hD0 : 0 ≤ D := div_nonneg hC (by positivity)
  have hγ := gamW_pos
  have hγ1 := gamW_le_one
  have hε := epsW_pos
  have hypos : 0 < |y| := by
    rcases (abs_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hdepth
      exact absurd hdepth (not_lt.mpr hε.le)
  have hex : ∃ b : ℕ, epsW < 9 * 2 ^ b * |y| := by
    obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (epsW / (9 * |y|)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨b, ?_⟩
    rw [div_lt_iff₀ (mul_pos (by norm_num) hypos)] at hb
    calc epsW < 2 ^ b * (9 * |y|) := hb
      _ = 9 * 2 ^ b * |y| := by ring
  set bs := Nat.find hex with hbs
  have hbs_spec : epsW < 9 * 2 ^ bs * |y| := Nat.find_spec hex
  have hbs_min : ∀ b < bs, 9 * 2 ^ b * |y| ≤ epsW := fun b hb => not_lt.mp (Nat.find_min hex hb)
  have hmono : ∀ b b' : ℕ, b ≤ b' → 9 * 2 ^ b * |y| ≤ 9 * 2 ^ b' * |y| := by
    intro b b' h
    have : (2 : ℝ) ^ b ≤ 2 ^ b' := pow_le_pow_right₀ (by norm_num) h
    have := abs_nonneg y
    nlinarith
  have habsw : ∀ b : ℕ, |9 * 2 ^ b * y| = 9 * 2 ^ b * |y| := fun b => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 * 2 ^ b)]
  -- black exits need a gap at least `bs + 7`
  have hbad : ∀ b : ℕ, b < bs + 7 → 9 * 2 ^ b * |y| < 1 - epsW := by
    intro b hb
    have hε' : epsW = 1 / 1024 := by unfold epsW; norm_num
    rcases Nat.eq_zero_or_pos bs with h0 | hpos
    · have hb6 : b ≤ 6 := by omega
      have : (2 : ℝ) ^ b ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hb6
      have hyle : |y| ≤ epsW := hbl
      rw [hε'] at hyle ⊢
      nlinarith [abs_nonneg y]
    · have hprev := hbs_min (bs - 1) (by omega)
      by_cases hle : b ≤ bs - 1
      · have := hmono b (bs - 1) hle
        rw [hε'] at hprev ⊢
        linarith
      · push_neg at hle
        have hsplit : (2 : ℝ) ^ b = 2 ^ (bs - 1) * 2 ^ (b - (bs - 1)) := by
          rw [← pow_add]; congr 1; omega
        have hk : (2 : ℝ) ^ (b - (bs - 1)) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos2 : (0 : ℝ) ≤ 9 * 2 ^ (bs - 1) * |y| := by positivity
        rw [hsplit]
        rw [hε'] at hprev ⊢
        nlinarith
  set e := max bs 1 with he
  set h' : ℕ → ℝ := fun b => (1 - gamW / 2) - gamW / 2 * (if e ≤ b then 1 else 0) +
    gamW * (if bs + 7 ≤ b then 1 else 0) with hh'
  -- the child bound
  have hchild : ∀ b : ℕ, 2 ≤ b → cosF s (9 * 2 ^ b * x) ≤ D * h' b := by
    intro b hb2
    have hadm := adm_child hx b
    have hrc := round_child x b
    by_cases hb1 : b < bs
    · -- in-run child
      have hw : |9 * 2 ^ b * y| ≤ epsW := by rw [habsw]; exact hbs_min b hb1
      have := hin b hb2 hw
      simp only [Nat.add_sub_cancel] at this
      have hh : h' b = 1 - gamW / 2 := by
        simp only [hh']
        rw [if_neg (show ¬ (e ≤ b) by omega), if_neg (show ¬ (bs + 7 ≤ b) by omega)]
        ring
      rw [hh, hDdef]
      calc cosF s (9 * 2 ^ b * x) ≤ C * (1 - gamW / 2) / ((s + 1 - n - 2 : ℕ) : ℝ) ^ A := this
        _ = C / ((s + 1 - n - 2 : ℕ) : ℝ) ^ A * (1 - gamW / 2) := by ring
    · push_neg at hb1
      by_cases hb7 : b < bs + 7
      · -- white exit
        have h1 : epsW < |9 * 2 ^ b * y| := by
          rw [habsw]; exact lt_of_lt_of_le hbs_spec (hmono bs b hb1)
        have h2 : |9 * 2 ^ b * y| < 1 - epsW := by rw [habsw]; exact hbad b hb7
        have hwhite : epsW < |9 * 2 ^ b * x - round (9 * 2 ^ b * x)| := by
          rw [hrc]; exact lt_abs_sub_round_of_mid h1 h2
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hraw := cosF_white_rawA (s := s') (by omega) (hD.mono (by omega)) hadm hwhite
        have hh : h' b = 1 - gamW := by
          simp only [hh']
          rw [if_pos (show e ≤ b by omega), if_neg (show ¬ (bs + 7 ≤ b) by omega)]
          ring
        rw [hh, hDdef]
        refine hraw.trans ?_
        have hs'pos : (0 : ℝ) < (s' : ℝ) := by
          have : 1 ≤ s' := by omega
          exact_mod_cast this
        have hcmp : ((s' + 1 + 1 - n - 2 : ℕ) : ℝ) ≤ (s' : ℝ) := by
          have : s' + 1 + 1 - n - 2 ≤ s' := by omega
          exact_mod_cast this
        have h1g : 0 ≤ 1 - gamW := by linarith
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (pow_pos hden A)
          (pow_le_pow_left₀ hden.le hcmp A)) h1g
      · -- black exit: the trivial bound
        push_neg at hb7
        have hh : h' b = 1 := by
          simp only [hh']
          rw [if_pos (show e ≤ b by omega), if_pos (show bs + 7 ≤ b by omega)]
          ring
        rw [hh, mul_one, hDdef]
        have := hD s (by omega) _ hadm
        rw [show max s 1 = s by omega] at this
        refine this.trans ?_
        have hcmp : ((s + 1 - n - 2 : ℕ) : ℝ) ≤ (s : ℝ) := by
          have : s + 1 - n - 2 ≤ s := by omega
          exact_mod_cast this
        exact div_le_div_of_nonneg_left hC (pow_pos hden A) (pow_le_pow_left₀ hden.le hcmp A)
  -- termwise comparison
  have hterm : ∀ b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF s (9 * 2 ^ b * x) ≤
      D * ((1 - gamW / 2) * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)) -
        gamW / 2 * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0)) +
        gamW * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0))) := by
    intro b
    have hre : D * ((1 - gamW / 2) * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)) -
        gamW / 2 * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0)) +
        gamW * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0))) =
        (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (D * h' b) := by
      simp only [hh']
      ring
    rw [hre]
    by_cases hb2 : b < 2
    · have h0 : ((b - 1 : ℕ) : ℝ) = 0 := by
        have : b - 1 = 0 := by omega
        rw [this]
        simp
      have hr : realWgt x b = 0 := by
        unfold realWgt
        rw [if_neg (show b ≠ 3 by omega), h0]
      rw [hr, h0]
      simp
    push_neg at hb2
    exact mul_le_mul (mul_le_mul_of_nonneg_left (realWgt_le x b) (by positivity))
      (hchild b hb2) (cosF_nonneg _ _) (by positivity)
  -- the comparison series
  have hsP := summable_pascal
  have hsE := summable_pascal_ind e
  have hsB := summable_pascal_ind (bs + 7)
  have hsum : Summable (fun b : ℕ => D * ((1 - gamW / 2) * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)) -
        gamW / 2 * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0)) +
        gamW * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0)))) :=
    (((hsP.mul_left _).sub (hsE.mul_left _)).add (hsB.mul_left _)).mul_left D
  have htsum : ∑' b : ℕ, D * ((1 - gamW / 2) * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)) -
        gamW / 2 * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0)) +
        gamW * ((1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0))) =
      D * ((1 - gamW / 2) -
        gamW / 2 * ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0) +
        gamW * ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0)) := by
    rw [tsum_mul_left, Summable.tsum_add ((hsP.mul_left _).sub (hsE.mul_left _)) (hsB.mul_left _),
      Summable.tsum_sub (hsP.mul_left _) (hsE.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_pascal, mul_one]
  -- the tails: black exits weigh at most half the exits
  have htail : 2 * ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if bs + 7 ≤ b then 1 else 0) ≤
      ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if e ≤ b then 1 else 0) := by
    rw [show bs + 7 = (bs + 6) + 1 by omega, tsum_pascal_tail]
    rcases Nat.eq_zero_or_pos bs with h0 | hpos
    · have he1 : e = 0 + 1 := by omega
      rw [he1, tsum_pascal_tail, h0]
      norm_num
    · obtain ⟨k, hk⟩ : ∃ k, bs = k + 1 := ⟨bs - 1, by omega⟩
      have he1 : e = k + 1 := by omega
      rw [he1, tsum_pascal_tail, hk]
      have hpk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hsplit : (1 / 2 : ℝ) ^ (k + 1 + 6) = (1 / 2 : ℝ) ^ k * (1 / 128) := by
        rw [pow_add, pow_add]
        ring
      rw [hsplit]
      push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  rw [cosF_succ]
  calc ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF s (9 * 2 ^ b * x)
      ≤ _ := (cosF_bounds s x).2.2.tsum_le_tsum hterm hsum
    _ = _ := htsum
    _ ≤ D * (1 - gamW / 2) := by
      apply mul_le_mul_of_nonneg_left _ hD0
      nlinarith
    _ = C * (1 - gamW / 2) / ((s + 1 - n - 2 : ℕ) : ℝ) ^ A := by
      rw [hDdef]
      ring

/-- **The run bound** (Case 2 by induction along the run): a black point whose run ends within
`n` steps satisfies `cosF t x ≤ C (1 - γ/2) / (t - n - 2)^A`. -/
theorem cosF_run_boundA {A : ℕ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : ∀ t : ℕ, n + 4 ≤ t → DecayBelowA A C t →
    ∀ x : ℝ, Adm t x → |x - round x| ≤ epsW → epsW < 36 ^ (n + 1) * |x - round x| →
      cosF t x ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ A := by
  induction n with
  | zero =>
    intro t ht hD x hx hbl hdepth
    refine cosF_run_stepA hC ht hD hx hbl hdepth (fun b hb2 hw => ?_)
    exfalso
    have h36 : (36 : ℝ) ≤ 9 * 2 ^ b := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb2
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 * 2 ^ b)] at hw
    have := abs_nonneg (x - round x)
    simp only [zero_add, pow_one] at hdepth
    nlinarith
  | succ n ih =>
    intro t ht hD x hx hbl hdepth
    refine cosF_run_stepA hC ht hD hx hbl hdepth (fun b hb2 hw => ?_)
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hrc := round_child x b
    have hr0 : round (9 * 2 ^ b * (x - round x)) = 0 := round_eq_zero_of_abs_le hw
    have hyc : 9 * 2 ^ b * x - round (9 * 2 ^ b * x) = 9 * 2 ^ b * (x - round x) := by
      rw [hrc, hr0]
      simp
    have h36 : (36 : ℝ) ≤ 9 * 2 ^ b := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb2
      linarith
    have hdepth' : epsW < 36 ^ (n + 1) * |9 * 2 ^ b * x - round (9 * 2 ^ b * x)| := by
      rw [hyc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 * 2 ^ b)]
      have h0 := abs_nonneg (x - round x)
      have hp : (0 : ℝ) ≤ 36 ^ (n + 1) := by positivity
      calc epsW < 36 ^ (n + 1 + 1) * |x - round x| := hdepth
        _ = 36 ^ (n + 1) * (36 * |x - round x|) := by ring
        _ ≤ 36 ^ (n + 1) * (9 * 2 ^ b * |x - round x|) := by gcongr
    have := ih s (by omega) (hD.mono (by omega)) _ (adm_child hx b) (by rw [hyc]; exact hw)
      hdepth'
    rwa [show s - n - 2 = s + 1 - (n + 1) - 2 by omega] at this


/-! ## Case 1: white points -/

/-- The time after which a white step closes the induction with exponent `A`. -/
noncomputable def TwhiteA (A : ℕ) : ℕ := ⌈2 * (A : ℝ) / gamW⌉₊ + 2

/-- **Case 1 with exponent `A`.** -/
theorem cosF_step_whiteA {A : ℕ} {C : ℝ} (hC : 0 ≤ C) {t : ℕ} (ht : TwhiteA A ≤ t)
    (hD : DecayBelowA A C t) {x : ℝ} (hx : Adm t x) (hw : epsW < |x - round x|) :
    cosF t x ≤ C / (t : ℝ) ^ A := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by unfold TwhiteA at ht; omega⟩
  have hs1 : 1 ≤ s := by unfold TwhiteA at ht; omega
  have h1 := cosF_white_rawA hs1 hD hx hw
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hγ := gamW_pos
  have hsbig : 2 * (A : ℝ) / gamW ≤ s := by
    have h2 : ⌈2 * (A : ℝ) / gamW⌉₊ ≤ s := by unfold TwhiteA at ht; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hratio : (1 - gamW) * ((s : ℝ) + 1) ^ A ≤ (s : ℝ) ^ A := by
    refine one_sub_mul_pow_le' (b := 2) hspos.le (by positivity) zero_le_two ?_ ?_ gamW_le_one
    · have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    · rw [div_le_iff₀ hγ] at hsbig
      linarith
  have hCs : 0 ≤ C / (s : ℝ) ^ A := div_nonneg hC (pow_nonneg hspos.le A)
  calc cosF (s + 1) x ≤ C / (s : ℝ) ^ A * (1 - gamW) := h1
    _ ≤ C / ((s + 1 : ℕ) : ℝ) ^ A := by
      push_cast
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hspos A) (by positivity)]
      have := mul_le_mul_of_nonneg_left hratio hC
      linarith

/-! ## Case 2: shallow black runs -/

/-- The run budget for exponent `A`. -/
noncomputable def K0A (A : ℕ) : ℕ := ⌈8 * (A : ℝ) / gamW⌉₊ + 4

/-- The time after which a shallow run closes the induction with exponent `A`. -/
noncomputable def TshallowA (A : ℕ) : ℕ := ⌈16 * (A : ℝ) / gamW⌉₊ + 2 * K0A A + 8

/-- **Case 2 with exponent `A`.** -/
theorem shallowStepA {A : ℕ} {C : ℝ} (hC : 0 ≤ C) {t : ℕ} (ht : TshallowA A ≤ t)
    (hD : DecayBelowA A C t) {x : ℝ} (hx : Adm t x) (hbl : |x - round x| ≤ epsW)
    (hdepth : epsW < 36 ^ (t / K0A A + 1) * |x - round x|) :
    cosF t x ≤ C / (t : ℝ) ^ A := by
  set n := t / K0A A with hn
  have hK02 : 4 ≤ K0A A := by unfold K0A; omega
  have hnt : n * K0A A ≤ t := Nat.div_mul_le_self t (K0A A)
  have hn2 : n * 4 ≤ n * K0A A := Nat.mul_le_mul_left n hK02
  have ht8 : 8 ≤ t := by unfold TshallowA at ht; omega
  have hn4 : n + 4 ≤ t := by omega
  have hrun := cosF_run_boundA hC n t hn4 hD x hx hbl hdepth
  refine hrun.trans ?_
  have hγ := gamW_pos
  have htpos : (0 : ℝ) < t := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  have hK0 : 8 * (A : ℝ) / gamW ≤ K0A A := by
    unfold K0A
    push_cast
    linarith [Nat.le_ceil (8 * (A : ℝ) / gamW)]
  have hnR : (n : ℝ) * K0A A ≤ t := by exact_mod_cast hnt
  have h8 : 8 * (A : ℝ) * n ≤ gamW * t := by
    have h1 : (n : ℝ) * (8 * A / gamW) ≤ t :=
      le_trans (mul_le_mul_of_nonneg_left hK0 (Nat.cast_nonneg n)) hnR
    have h2 : (n : ℝ) * (8 * A / gamW) * gamW = 8 * A * n := by
      rw [mul_assoc, div_mul_cancel₀ _ hγ.ne']
      ring
    have h3 := mul_le_mul_of_nonneg_right h1 hγ.le
    rw [h2] at h3
    linarith
  have h16 : 16 * (A : ℝ) ≤ gamW * t := by
    have h1 : 16 * (A : ℝ) / gamW ≤ t := by
      have h2 : ⌈16 * (A : ℝ) / gamW⌉₊ ≤ t := by unfold TshallowA at ht; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [div_le_iff₀ hγ] at h1
    linarith
  have h2n : 2 * ((n : ℝ) + 2) ≤ t := by
    have : 2 * (n + 2) ≤ t := by omega
    exact_mod_cast this
  set u : ℝ := ((t - n - 2 : ℕ) : ℝ) with hu
  have hu_eq : u = (t : ℝ) - n - 2 := by
    have : n + 2 ≤ t := by omega
    rw [hu, Nat.sub_sub, Nat.cast_sub this]
    push_cast
    ring
  have hupos : 0 < u := by rw [hu_eq]; linarith
  have hkey : (1 - gamW / 2) * (t : ℝ) ^ A ≤ u ^ A := by
    refine one_sub_mul_pow_le' (b := 2 * ((n : ℝ) + 2)) hupos.le htpos (by positivity) ?_ ?_
      (by linarith [gamW_le_one])
    · rw [hu_eq]
      have hp : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
      have hq : (0 : ℝ) ≤ (t : ℝ) - 2 * ((n : ℝ) + 2) := by linarith
      nlinarith [mul_nonneg hp hq]
    · nlinarith
  rw [div_le_div_iff₀ (pow_pos hupos A) (pow_pos htpos A)]
  calc C * (1 - gamW / 2) * (t : ℝ) ^ A = C * ((1 - gamW / 2) * (t : ℝ) ^ A) := by ring
    _ ≤ C * u ^ A := mul_le_mul_of_nonneg_left hkey hC

/-! ## Case 3: deep black runs -/

/-- **Case 3 with exponent `A`**, from `cosF_deep_delta` at `δ = (5/13)^A`. -/
theorem deepStepA (A : ℕ) : ∃ T0 : ℕ, ∀ C : ℝ, 0 ≤ C → ∀ t : ℕ, T0 ≤ t → DecayBelowA A C t →
    ∀ x : ℝ, Adm t x → 36 ^ (t / K0A A + 1) * |x - round x| ≤ epsW →
      cosF t x ≤ C / (t : ℝ) ^ A := by
  classical
  obtain ⟨N0, hDD⟩ := cosF_deep_delta (δ := (5 / 13 : ℝ) ^ A) (by positivity)
  refine ⟨K0A A * (N0 + 1) + 2, fun C hC t ht hD x hx hdeep => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hK0pos : 1 ≤ K0A A := by unfold K0A; omega
  have hy0 : 0 < |x - round x| :=
    lt_of_lt_of_le (by positivity) (abs_sub_round_ge_of_adm ht1 hx)
  have hex : ∃ n : ℕ, epsW < 36 ^ (n + 1) * |x - round x| := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (epsW / |x - round x|) (by norm_num : (1 : ℝ) < 36)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hy0] at hn
    have : (36 : ℝ) ^ n ≤ 36 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  set n := Nat.find hex with hn
  have hn_spec : epsW < 36 ^ (n + 1) * |x - round x| := Nat.find_spec hex
  have hn_low : t / K0A A + 1 ≤ n := by
    by_contra hlt
    push_neg at hlt
    have h36 : (36 : ℝ) ^ (n + 1) ≤ 36 ^ (t / K0A A + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_right h36 (abs_nonneg (x - round x))
    linarith
  have hn_run : 36 ^ n * |x - round x| ≤ epsW := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      have : (1 : ℝ) ≤ 36 ^ (t / K0A A + 1) := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg (x - round x)]
    · have := Nat.find_min hex (show n - 1 < n by omega)
      push_neg at this
      rwa [show n - 1 + 1 = n by omega] at this
  have hN0 : N0 ≤ n := by
    have hQ : K0A A * (N0 + 1) ≤ t := by omega
    have : N0 + 1 ≤ t / K0A A := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm] at hQ
      exact hQ
    omega
  have h13 := run_lt_of_adm ht1 hx hn_run
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 (t / K0A A)) hn_low
  have hdd := hDD n hN0 x hn_run hn_spec
  set m := t - n with hm
  have hm1 : 1 ≤ m := by omega
  have hmt : m + n = t := by omega
  have hsplit := cosF_split (M := C / (m : ℝ) ^ A) (m := m) (fun z hz => by
      have := hD m (by omega) z hz
      rwa [show max m 1 = m by omega] at this) n x (by rw [hmt]; exact hx)
  rw [hmt] at hsplit
  refine hsplit.trans ?_
  have hm13 : 5 * t ≤ 13 * m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hmR : 5 * (t : ℝ) ≤ 13 * m := by exact_mod_cast hm13
  have hCm : 0 ≤ C / (m : ℝ) ^ A := div_nonneg hC (pow_nonneg hmpos.le A)
  have h513 : (5 / 13 : ℝ) ≤ (m : ℝ) / t := by
    rw [le_div_iff₀ htpos]
    linarith
  have hp : (5 / 13 : ℝ) ^ A ≤ ((m : ℝ) / t) ^ A := pow_le_pow_left₀ (by norm_num) h513 A
  calc C / (m : ℝ) ^ A * cosF n x ≤ C / (m : ℝ) ^ A * (5 / 13 : ℝ) ^ A :=
        mul_le_mul_of_nonneg_left hdd hCm
    _ ≤ C / (m : ℝ) ^ A * ((m : ℝ) / t) ^ A := mul_le_mul_of_nonneg_left hp hCm
    _ = C / (t : ℝ) ^ A := by
        rw [div_pow, mul_div_assoc', div_mul_cancel₀ C (pow_ne_zero A hmpos.ne')]

/-! ## The induction -/

/-- **The dual Proposition 7.3 with every polynomial rate**: `cosF t x ≤ C_A / t^A` at every
admissible point. -/
theorem cosF_decay_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∀ x : ℝ, Adm t x →
    cosF t x ≤ C / ((max t 1 : ℕ) : ℝ) ^ A := by
  obtain ⟨T2, h2⟩ := deepStepA A
  obtain ⟨T, hTw, hT1, hT2⟩ : ∃ T : ℕ, TwhiteA A ≤ T ∧ TshallowA A ≤ T ∧ T2 ≤ T :=
    ⟨TwhiteA A + TshallowA A + T2, by omega, by omega, by omega⟩
  have hT2' : 2 ≤ T := le_trans (by unfold TwhiteA; omega) hTw
  refine ⟨(T : ℝ) ^ A, by positivity, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x hx
    by_cases htT : T ≤ t
    · have hDB : DecayBelowA A ((T : ℝ) ^ A) t := fun s hs y hy => ih s hs y hy
      have ht1 : max t 1 = t := max_eq_left (by omega)
      rw [ht1]
      by_cases hw : epsW < |x - round x|
      · exact cosF_step_whiteA (by positivity) (le_trans hTw htT) hDB hx hw
      · push_neg at hw
        by_cases hdeep : 36 ^ (t / K0A A + 1) * |x - round x| ≤ epsW
        · exact h2 _ (by positivity) t (le_trans hT2 htT) hDB x hx hdeep
        · push_neg at hdeep
          exact shallowStepA (by positivity) (le_trans hT1 htT) hDB hx hw hdeep
    · push_neg at htT
      have hle : ((max t 1 : ℕ) : ℝ) ≤ T := by
        exact_mod_cast max_le htT.le (by omega)
      have hpos : (0 : ℝ) < ((max t 1 : ℕ) : ℝ) := by
        have : 1 ≤ max t 1 := le_max_right _ _
        exact_mod_cast this
      calc cosF t x ≤ 1 := cosF_le_one t x
        _ ≤ (T : ℝ) ^ A / ((max t 1 : ℕ) : ℝ) ^ A := by
          rw [le_div_iff₀ (pow_pos hpos A), one_mul]
          exact pow_le_pow_left₀ hpos.le hle A

/-- **One constant for every unit twist, every polynomial rate.** -/
theorem exists_uniform_cosW_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ t m : ℕ,
    cosW c t m ≤ C / ((max t 1 : ℕ) : ℝ) ^ A := by
  obtain ⟨C, hC, hdec⟩ := cosF_decay_pow A
  exact ⟨C, hC, fun c hc t m => by
    rw [cosW_eq_cosF]; exact hdec t _ (adm_cosW_phase hc t m)⟩

end NormalNumbers.ConjecturePoolCollatzFourier
