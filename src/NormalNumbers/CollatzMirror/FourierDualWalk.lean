/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierCosWalk

/-!
# The dual cosine walk lives on the circle: the phase is multiplied by `9·2^b`

Lane G, lap 3.

The cosine walk `cosW c t m` of `FourierCosWalk.lean` reads the phase `c 2^{m+1}/3^{2t+1}` and
moves `m ↦ m + b`, `t ↦ t - 1`.  The next phase is `c 2^{m+b+1}/3^{2t-1}`, which is **exactly**
`9·2^b` times the current one.  So the walk is a random multiplicative walk on `ℝ` (equivalently
on `ℝ/ℤ`, where multiplication by the integer `9·2^b` is well defined):

    cosF 0 x = 1,
    cosF (t+1) x = Σ_b 2^{-b} wgt(x, b) cosF t (9·2^b x),
    wgt(x, 3) = 2|cos(π x)|,   wgt(x, b) = b - 1 otherwise,

and `cosW c t m = cosF t (c 2^{m+1}/3^{2t-1})` (`cosW_eq_cosF`).  This is the dual of Tao's
identity (7.12): in Tao's walk the phase is multiplied by `9·2^{-b}`, which is not defined on
`ℝ/ℤ` (division by 2 is the 3-adic inverse), so his black set must be described by the
triangles of his Lemma 7.4.  Here, along any walk started at `x`, the phase after `k` steps is
the exact real number `9^k 2^{B_k} x̃` reduced mod 1 (`x̃` the signed fractional part of `x`):
inside a black run (`|x̃| ≤ ε`) it grows by a factor `≥ 36` per step, so a black run started at
depth `|x̃| = ε e^{-d}` lasts at most `d/log 36 + 1` steps, deterministically.

## The decomposition of Tao's Proposition 7.3 for the dual walk

Fix `A = 2`.  Admissible points at time `t ≥ 1` are `u/3^{2t-1}` with `3 ∤ u` (`Adm`); every
child of an admissible point is admissible.  The bound `cosF t x ≤ C t^{-2}` is proved by strong
induction on `t` (`cosF_decay_of_steps`), the dual of Tao's `Q_m` monotonicity (Prop 7.8):

* **white** points (`|x - round x| > ε`, `ε = 2^{-10}`): one step gains the factor
  `1 - (1 - cos πε)/4` (`cosF_step_white`, proved; Tao's Case 1 with Lemma 7.2);
* **shallow black** points (the run ends within `t/K0` steps): `ShallowStep`, Tao's Case 2;
* **deep black** points (the run lasts more than `t/K0` steps): `DeepStep`, Tao's Case 3.

`cosWalkDecay_of_steps`: `ShallowStep → DeepStep → CosWalkDecay c` for `3 ∤ c`, hence the
`2^x` axis is summable (`summable_axis_of_steps`).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-! ## The walk on the real line -/

/-- The gap weight on the real line (unnormalized: `b - 1` free positions, or the pair sum). -/
noncomputable def realWgt (x : ℝ) (b : ℕ) : ℝ :=
  if b = 3 then 2 * |Real.cos (Real.pi * x)| else ((b - 1 : ℕ) : ℝ)

theorem realWgt_nonneg (x : ℝ) (b : ℕ) : 0 ≤ realWgt x b := by
  unfold realWgt; split_ifs <;> positivity

theorem realWgt_le (x : ℝ) (b : ℕ) : realWgt x b ≤ ((b - 1 : ℕ) : ℝ) := by
  unfold realWgt
  split_ifs with h
  · subst h
    have := Real.abs_cos_le_one (Real.pi * x)
    norm_num
    linarith
  · exact le_rfl

/-- **The dual cosine walk on the circle.** -/
noncomputable def cosF : ℕ → ℝ → ℝ
  | 0, _ => 1
  | t + 1, x => ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)

theorem cosF_zero (x : ℝ) : cosF 0 x = 1 := by rw [cosF]

theorem cosF_succ (t : ℕ) (x : ℝ) : cosF (t + 1) x =
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x) := by
  rw [cosF]

/-- The Pascal law `P(b) = (b - 1) 2^{-b}` (sum of two geometric gaps) is summable. -/
theorem summable_pascal : Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)) := by
  have hgeo : Summable (fun b : ℕ => (b : ℝ) * (1 / 2 : ℝ) ^ b) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  refine Summable.of_nonneg_of_le (fun b => by positivity) (fun b => ?_) hgeo
  rw [mul_comm]
  gcongr
  exact_mod_cast Nat.sub_le b 1

/-- The Pascal law has total mass `1`. -/
theorem tsum_pascal : ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) = 1 := by
  rw [summable_pascal.tsum_eq_zero_add]
  have h : ∀ b : ℕ, (1 / 2 : ℝ) ^ (b + 1) * ((b + 1 - 1 : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ((b : ℝ) * (1 / 2 : ℝ) ^ b) := by
    intro b
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  simp only [h, tsum_mul_left]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  norm_num

/-- The one-step mass of the walk: the cosine at `b = 3` loses `(1 - |cos πx|)/4`. -/
theorem tsum_realWgt (x : ℝ) :
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b = 1 - (1 - |Real.cos (Real.pi * x)|) / 4 := by
  have h : ∀ b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b = (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) -
      (if b = 3 then (1 - |Real.cos (Real.pi * x)|) / 4 else 0) := by
    intro b
    unfold realWgt
    split_ifs with hb
    · subst hb
      norm_num
      ring
    · ring
  simp only [h]
  rw [Summable.tsum_sub summable_pascal (summable_of_ne_finset_zero (s := {3}) (fun b hb => by
    simp only [Finset.mem_singleton] at hb
    simp [hb])), tsum_pascal, tsum_ite_eq]

theorem summable_realWgt (x : ℝ) : Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * realWgt x b) :=
  Summable.of_nonneg_of_le (fun b => mul_nonneg (by positivity) (realWgt_nonneg x b))
    (fun b => mul_le_mul_of_nonneg_left (realWgt_le x b) (by positivity)) summable_pascal

/-- `0 ≤ cosF ≤ 1`, and the defining series is summable. -/
theorem cosF_bounds : ∀ t : ℕ, ∀ x : ℝ, 0 ≤ cosF t x ∧ cosF t x ≤ 1 ∧
    Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)) := by
  intro t
  induction t with
  | zero =>
    intro x
    simp only [cosF_zero, mul_one]
    exact ⟨zero_le_one, le_rfl, summable_realWgt x⟩
  | succ t ih =>
    have hS : ∀ x, Summable (fun b : ℕ => (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)) :=
      fun x => (ih x).2.2
    have hval : ∀ x, 0 ≤ cosF (t + 1) x ∧ cosF (t + 1) x ≤ 1 := by
      intro x
      rw [cosF_succ]
      refine ⟨tsum_nonneg fun b => mul_nonneg (mul_nonneg (by positivity) (realWgt_nonneg x b))
        (ih _).1, ?_⟩
      calc ∑' b : ℕ, (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)
          ≤ ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) := by
            refine (hS x).tsum_le_tsum (fun b => ?_) summable_pascal
            have h1 := realWgt_le x b
            have h2 := realWgt_nonneg x b
            have h3 := (ih (9 * 2 ^ b * x)).2.1
            have h4 := (ih (9 * 2 ^ b * x)).1
            calc (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)
                ≤ (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * 1 := by gcongr
              _ = (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) := mul_one _
        _ = 1 := tsum_pascal
    intro x
    refine ⟨(hval x).1, (hval x).2, ?_⟩
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by positivity)
      (realWgt_nonneg x b)) (hval _).1) (fun b => ?_) (summable_realWgt x)
    have h3 := (hval (9 * 2 ^ b * x)).2
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b) (realWgt_nonneg x b)
    calc (1 / 2 : ℝ) ^ b * realWgt x b * cosF (t + 1) (9 * 2 ^ b * x)
        ≤ (1 / 2 : ℝ) ^ b * realWgt x b * 1 := by gcongr
      _ = (1 / 2 : ℝ) ^ b * realWgt x b := mul_one _

theorem cosF_nonneg (t : ℕ) (x : ℝ) : 0 ≤ cosF t x := (cosF_bounds t x).1

theorem cosF_le_one (t : ℕ) (x : ℝ) : cosF t x ≤ 1 := (cosF_bounds t x).2.1

/-- One step against a uniform bound `M` on the children. -/
theorem cosF_succ_le (t : ℕ) (x M : ℝ) (hM : ∀ b : ℕ, cosF t (9 * 2 ^ b * x) ≤ M) :
    cosF (t + 1) x ≤ M * (1 - (1 - |Real.cos (Real.pi * x)|) / 4) := by
  rw [cosF_succ, ← tsum_realWgt, ← tsum_mul_left]
  refine (cosF_bounds t x).2.2.tsum_le_tsum (fun b => ?_) ((summable_realWgt x).mul_left M)
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b) (realWgt_nonneg x b)
  calc (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)
      ≤ (1 / 2 : ℝ) ^ b * realWgt x b * M := by gcongr; exact hM b
    _ = M * ((1 / 2 : ℝ) ^ b * realWgt x b) := by ring

/-- **The cosine walk is the walk on the circle.**  The phase is multiplied by `9·2^b`. -/
theorem cosW_eq_cosF (c : ℕ) : ∀ t m : ℕ,
    cosW c t m = cosF t (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ (2 * t - 1)) := by
  intro t
  induction t with
  | zero => intro m; rw [cosW_zero, cosF_zero]
  | succ t ih =>
    intro m
    rw [cosW_succ, cosF_succ, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
    refine tsum_congr fun b => ?_
    have hw : cosWgt c (2 * t + 1) m b =
        realWgt (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ (2 * t + 1)) b := rfl
    rw [hw, ih (m + b)]
    congr 1
    rcases t with _ | s
    · rw [cosF_zero, cosF_zero]
    · congr 1
      rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega,
        show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, pow_add]
      push_cast
      field_simp
      ring

/-! ## Admissible points and the white step -/

/-- Admissible phases at time `t`: `u / 3^{2t-1}` with `3 ∤ u` (any phase at time `0`). -/
def Adm (t : ℕ) (x : ℝ) : Prop :=
  t = 0 ∨ ∃ u : ℤ, ¬ (3 : ℤ) ∣ u ∧ x = u / 3 ^ (2 * t - 1)

theorem adm_child {t : ℕ} {x : ℝ} (hx : Adm (t + 1) x) (b : ℕ) : Adm t (9 * 2 ^ b * x) := by
  rcases t with _ | s
  · exact Or.inl rfl
  right
  rcases hx with h | ⟨u, hu, rfl⟩
  · omega
  refine ⟨2 ^ b * u, ?_, ?_⟩
  · intro h
    rcases (Int.prime_three.dvd_or_dvd h) with h2 | h2
    · have := Int.prime_three.dvd_of_dvd_pow h2
      omega
    · exact hu h2
  · rw [show 2 * (s + 1 + 1) - 1 = (2 * (s + 1) - 1) + 2 by omega, pow_add]
    push_cast
    field_simp
    ring

/-- The cosine walk started from an admissible phase of the `2^x` chain. -/
theorem adm_cosW_phase {c : ℕ} (hc : ¬ 3 ∣ c) (t m : ℕ) :
    Adm t (((c * 2 ^ (m + 1) : ℕ) : ℝ) / 3 ^ (2 * t - 1)) := by
  rcases t with _ | s
  · exact Or.inl rfl
  right
  refine ⟨((c * 2 ^ (m + 1) : ℕ) : ℤ), ?_, by push_cast; ring⟩
  intro h
  have h' : (3 : ℕ) ∣ c * 2 ^ (m + 1) := by exact_mod_cast h
  rcases (Nat.prime_three.dvd_mul.mp h') with h2 | h2
  · exact hc h2
  · have := Nat.prime_three.dvd_of_dvd_pow h2
    omega

/-- The white threshold `ε = 2^{-10}`. -/
noncomputable def epsW : ℝ := 1 / 2 ^ 10

/-- The white gain: a white step loses at least `γ = (1 - cos πε)/4`. -/
noncomputable def gamW : ℝ := (1 - Real.cos (Real.pi * epsW)) / 4

theorem epsW_pos : 0 < epsW := by unfold epsW; positivity

theorem gamW_pos : 0 < gamW := by
  unfold gamW
  have h1 : 0 < Real.pi * epsW := mul_pos Real.pi_pos epsW_pos
  have h2 : Real.pi * epsW < 2 * Real.pi := by
    have : epsW < 2 := by unfold epsW; norm_num
    nlinarith [Real.pi_pos]
  have : Real.cos (Real.pi * epsW) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by
      have : epsW ≤ 1 := by unfold epsW; norm_num
      nlinarith [Real.pi_pos]) h1
  linarith

theorem gamW_le_one : gamW ≤ 1 := by
  unfold gamW
  have := Real.neg_one_le_cos (Real.pi * epsW)
  linarith

/-- **Tao's Lemma 7.2 on the circle**: at a white phase the cosine is at most `cos πε`. -/
theorem abs_cos_le_of_white {x : ℝ} (hx : epsW < |x - round x|) :
    |Real.cos (Real.pi * x)| ≤ Real.cos (Real.pi * epsW) := by
  set y := x - round x with hy
  have hxy : Real.pi * x = Real.pi * y + (round x : ℤ) * Real.pi := by rw [hy]; ring
  have hcos : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * y)| := by
    rw [hxy, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h1 : Real.cos (Real.pi * y) = Real.cos (Real.pi * |y|) := by
    rw [← Real.cos_abs (Real.pi * y), abs_mul, abs_of_pos Real.pi_pos]
  rw [hcos, h1]
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hnn : 0 ≤ Real.cos (Real.pi * |y|) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [Real.pi_pos, abs_nonneg y]
    · nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hnn]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le epsW_pos.le
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hx.le Real.pi_pos.le

/-- The induction hypothesis: the bound `C / s^2` at every admissible point of every earlier
time `s < t` (with `max s 1` at `s = 0`). -/
def DecayBelow (C : ℝ) (t : ℕ) : Prop :=
  ∀ s < t, ∀ x : ℝ, Adm s x → cosF s x ≤ C / ((max s 1 : ℕ) : ℝ) ^ 2

theorem DecayBelow.mono {C : ℝ} {t t' : ℕ} (h : DecayBelow C t) (ht : t' ≤ t) :
    DecayBelow C t' := fun s hs x hx => h s (by omega) x hx

/-- The raw white step: from a white admissible point at time `s + 1`, the bound at time `s`
improves by the factor `1 - γ`. -/
theorem cosF_white_raw {C : ℝ} {s : ℕ} (hs1 : 1 ≤ s) (hD : DecayBelow C (s + 1))
    {x : ℝ} (hx : Adm (s + 1) x) (hw : epsW < |x - round x|) :
    cosF (s + 1) x ≤ C / (s : ℝ) ^ 2 * (1 - gamW) := by
  have hchild : ∀ b : ℕ, cosF s (9 * 2 ^ b * x) ≤ C / (s : ℝ) ^ 2 := by
    intro b
    have := hD s (by omega) _ (adm_child hx b)
    rwa [show max s 1 = s by omega] at this
  have h1 := cosF_succ_le s x _ hchild
  have hcos := abs_cos_le_of_white hw
  have hgam : 1 - (1 - |Real.cos (Real.pi * x)|) / 4 ≤ 1 - gamW := by unfold gamW; linarith
  have hC : 0 ≤ C / (s : ℝ) ^ 2 := (cosF_nonneg _ _).trans (hchild 0)
  calc cosF (s + 1) x ≤ C / (s : ℝ) ^ 2 * (1 - (1 - |Real.cos (Real.pi * x)|) / 4) := h1
    _ ≤ C / (s : ℝ) ^ 2 * (1 - gamW) := by gcongr

/-- The time after which a white step closes the induction. -/
noncomputable def Twhite : ℕ := ⌈3 / gamW⌉₊ + 2

theorem two_le_Twhite : 2 ≤ Twhite := by unfold Twhite; omega

/-- **Case 1 (white points).**  Tao's Case 1 of Proposition 7.8, (7.42)–(7.43). -/
theorem cosF_step_white {C : ℝ} (hC : 0 ≤ C) {t : ℕ} (ht : Twhite ≤ t) (hD : DecayBelow C t)
    {x : ℝ} (hx : Adm t x) (hw : epsW < |x - round x|) : cosF t x ≤ C / (t : ℝ) ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by unfold Twhite at ht; omega⟩
  have hs1 : 1 ≤ s := by unfold Twhite at ht; omega
  have h1 := cosF_white_raw hs1 hD hx hw
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsbig : 3 / gamW ≤ s := by
    have : (⌈3 / gamW⌉₊ : ℝ) ≤ s := by
      have : ⌈3 / gamW⌉₊ ≤ s := by unfold Twhite at ht; omega
      exact_mod_cast this
    exact (Nat.le_ceil _).trans this
  have hratio : (1 - gamW) * ((s : ℝ) + 1) ^ 2 ≤ (s : ℝ) ^ 2 := by
    have hg := gamW_pos
    have h3 : 3 ≤ gamW * s := by
      rw [div_le_iff₀ hg] at hsbig
      linarith
    nlinarith
  calc cosF (s + 1) x ≤ C / (s : ℝ) ^ 2 * (1 - gamW) := h1
    _ ≤ C / ((s + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hratio hC
      nlinarith

/-! ## The decomposition: Case 2 (shallow black runs) and Case 3 (deep black runs) -/

/-- The run budget: a black run that ends within `t / K0` steps is shallow (Tao's Case 2). -/
noncomputable def K0 : ℕ := ⌈40 / gamW⌉₊ + 1

/-- **Case 2 (shallow black points).**  A black point whose run ends within `t / K0` steps
(`ε < 36^{t/K0+1}|x̃|`, `x̃ = x - round x`): Tao's Case 2 of Proposition 7.8.  Proved below
(`shallowStep`). -/
def ShallowStep : Prop :=
  ∃ T0 : ℕ, ∀ C : ℝ, 0 ≤ C → ∀ t : ℕ, T0 ≤ t → DecayBelow C t → ∀ x : ℝ, Adm t x →
    |x - round x| ≤ epsW → epsW < 36 ^ (t / K0 + 1) * |x - round x| →
      cosF t x ≤ C / (t : ℝ) ^ 2

/-- **Case 3 (deep black points): Tao's Case 3 of Proposition 7.8 for the dual walk.**  A black
point whose run lasts more than `t / K0` steps (`36^{t/K0+1}|x̃| ≤ ε`).

Open.  English proof plan (Tao 2019, pp. 48–56, transported; lane G lap 3): the
run is crossed deterministically in at
most `(2t-1) log 3 / log 36 + 1 ≤ 0.62 t` steps (the phase is the exact real `9^k 2^{B_k} x̃`
inside the run), so the weight loss is at most `(1/0.38)^2`; this must be repaid by `O(1)`
white weights within `P = O(1)` steps after the exit, with probability `1 - O(10^{-4})`.
Ingredients, all dual-specific simplifications of Tao's: (i) every run exit lands white unless
the exit gap is `≥ 7` larger than the first exiting gap (the bound of `cosF_run_step`), so many
runs force many white points (Tao's Lemma 7.9); (ii) after the exit, the walk stays in the
forward cone of `x`, where the phase is `x̃ 9^a 2^b` exactly, so a point of depth `≥ s'` is
`K + δ` with `K ∈ ℤ`, `|δ| ≤ ε e^{-s'}`, its apex is `-(v_9(K), v_2(K))` away, and two such
points with different apexes are `≳ s'` apart because `9^a K ≠ 2^c K'` (integrality replaces
Tao's Lemma 7.4); (iii) the position after the crossing is spread over `≳ √t` lattice points:
`P(B_k = m) = C(m-1, 2k-1) 2^{-m} ≤ 1/(2√(2k))` (negative binomial, `choose_div_two_pow_le`)
plus a Chernoff tail, which gives Tao's Lemma 7.10 (`P(deep apex within reach) ≲ poly(p)/s'`).
Evidence: `dual_tao_majorant_probe.py` (CRUDE column = `cosW`): decay `0.94`–`0.96` per step
through depth 12. -/
def DeepStep : Prop :=
  ∃ T0 : ℕ, ∀ C : ℝ, 0 ≤ C → ∀ t : ℕ, T0 ≤ t → DecayBelow C t → ∀ x : ℝ, Adm t x →
    36 ^ (t / K0 + 1) * |x - round x| ≤ epsW → cosF t x ≤ C / (t : ℝ) ^ 2

/-- **The dual Proposition 7.8 induction.**  The three cases give `cosF t x ≤ C t^{-2}` at every
admissible point. -/
theorem cosF_decay_of_steps (hS : ShallowStep) (hD : DeepStep) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∀ x : ℝ, Adm t x → cosF t x ≤ C / ((max t 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨T1, h1⟩ := hS
  obtain ⟨T2, h2⟩ := hD
  obtain ⟨T, hTw, hT1, hT2⟩ : ∃ T : ℕ, Twhite ≤ T ∧ T1 ≤ T ∧ T2 ≤ T :=
    ⟨Twhite + T1 + T2, by omega, by omega, by omega⟩
  have hT2' : 2 ≤ T := le_trans two_le_Twhite hTw
  refine ⟨(T : ℝ) ^ 2, by positivity, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x hx
    by_cases htT : T ≤ t
    · have hDB : DecayBelow ((T : ℝ) ^ 2) t := fun s hs y hy => ih s hs y hy
      have ht1 : max t 1 = t := max_eq_left (by omega)
      rw [ht1]
      by_cases hw : epsW < |x - round x|
      · exact cosF_step_white (by positivity) (le_trans hTw htT) hDB hx hw
      · push_neg at hw
        by_cases hdeep : 36 ^ (t / K0 + 1) * |x - round x| ≤ epsW
        · exact h2 _ (by positivity) t (le_trans hT2 htT) hDB x hx hdeep
        · push_neg at hdeep
          exact h1 _ (by positivity) t (le_trans hT1 htT) hDB x hx hw hdeep
    · push_neg at htT
      have hle : ((max t 1 : ℕ) : ℝ) ≤ T := by
        exact_mod_cast max_le htT.le (by omega)
      have hpos : (0 : ℝ) < ((max t 1 : ℕ) : ℝ) := by
        have : 1 ≤ max t 1 := le_max_right _ _
        exact_mod_cast this
      calc cosF t x ≤ 1 := cosF_le_one t x
        _ ≤ (T : ℝ) ^ 2 / ((max t 1 : ℕ) : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_left₀ hpos.le hle 2

/-- **Edge: the two black cases give `CosWalkDecay`** (with `A = 2`). -/
theorem cosWalkDecay_of_steps (hS : ShallowStep) (hD : DeepStep) {c : ℕ} (hc : ¬ 3 ∣ c) :
    CosWalkDecay c := by
  obtain ⟨C, hC, hdec⟩ := cosF_decay_of_steps hS hD
  refine ⟨4 * C, 2, by norm_num, fun t m => ?_⟩
  rw [cosW_eq_cosF]
  refine (hdec t _ (adm_cosW_phase hc t m)).trans ?_
  set M : ℝ := ((max t 1 : ℕ) : ℝ) with hM
  have hm : (1 : ℝ) ≤ M := by
    have : 1 ≤ max t 1 := le_max_right t 1
    rw [hM]
    exact_mod_cast this
  have hm2 : (t : ℝ) + 1 ≤ 2 * M := by
    have : t + 1 ≤ 2 * max t 1 := by omega
    rw [hM]
    exact_mod_cast this
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
  have hsq : ((t : ℝ) + 1) ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (by positivity) hm2 2
  calc C * ((t : ℝ) + 1) ^ 2 ≤ C * (2 * M) ^ 2 := mul_le_mul_of_nonneg_left hsq hC
    _ = 4 * C * M ^ 2 := by ring

/-! ## Case 2: a black run exits into a white point at least as often as into a black one -/

/-- Shifting by an integer does not move the signed fractional part. -/
theorem round_child (x : ℝ) (b : ℕ) :
    9 * 2 ^ b * x - round (9 * 2 ^ b * x) =
      9 * 2 ^ b * (x - round x) - round (9 * 2 ^ b * (x - round x)) := by
  have h : 9 * 2 ^ b * x = 9 * 2 ^ b * (x - round x) + ((9 * 2 ^ b * round x : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, round_add_intCast]
  push_cast
  ring

theorem epsW_lt_half : epsW < 1 / 2 := by unfold epsW; norm_num

theorem round_eq_zero_of_abs_le {w : ℝ} (hw : |w| ≤ epsW) : round w = 0 := by
  rw [round_eq_zero_iff, Set.mem_Ico]
  obtain ⟨h1, h2⟩ := abs_le.mp hw
  have := epsW_lt_half
  constructor <;> linarith

/-- A real at distance in `(ε, 1 - ε)` from `0` is at distance more than `ε` from `ℤ`. -/
theorem lt_abs_sub_round_of_mid {w : ℝ} (h1 : epsW < |w|) (h2 : |w| < 1 - epsW) :
    epsW < |w - round w| := by
  by_cases h0 : round w = 0
  · rw [h0]
    simpa using h1
  · have hn : (1 : ℝ) ≤ |((round w : ℤ) : ℝ)| := by
      have := Int.one_le_abs h0
      exact_mod_cast this
    have := abs_sub_abs_le_abs_sub ((round w : ℤ) : ℝ) w
    rw [abs_sub_comm] at this
    linarith

/-- The Pascal law restricted to `b ≥ n`. -/
theorem summable_pascal_ind (n : ℕ) : Summable (fun b : ℕ =>
    (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if n ≤ b then 1 else 0)) := by
  refine Summable.of_nonneg_of_le (fun b => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (fun b => ?_) summable_pascal
  split_ifs <;> simp

/-- **Pascal tail**: `P(b ≥ k + 1) = (k + 1) 2^{-k}`. -/
theorem tsum_pascal_tail (k : ℕ) :
    ∑' b : ℕ, (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) * (if k + 1 ≤ b then 1 else 0) =
      ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
  rw [← (summable_pascal_ind (k + 1)).sum_add_tsum_nat_add (k + 1)]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [Finset.mem_range] at hi
    simp [show ¬ (k + 1 ≤ i) by omega])]
  rw [zero_add]
  have h : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1)) * ((i + (k + 1) - 1 : ℕ) : ℝ) *
      (if k + 1 ≤ i + (k + 1) then 1 else 0) =
      (1 / 2 : ℝ) ^ (k + 1) * ((i : ℝ) * (1 / 2 : ℝ) ^ i) +
        (1 / 2 : ℝ) ^ (k + 1) * (k : ℝ) * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [if_pos (by omega), show i + (k + 1) - 1 = i + k by omega, pow_add]
    push_cast
    ring
  simp only [h]
  have hs1 : Summable (fun i : ℕ => (i : ℝ) * (1 / 2 : ℝ) ^ i) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hs2 : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) := summable_geometric_two
  rw [Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
    tsum_geometric_two]
  ring

/-- **One step of a black run.**  If the in-run children obey the bound `B = C(1-γ/2)/(t-n-2)^2`,
so does the point: in-run children carry `1 - γ/2`, white exits `1 - γ`, black exits `1`, and the
black exits (gap `≥ b* + 7`, `b*` the first exiting gap) weigh at most half the exits. -/
theorem cosF_run_step {C : ℝ} (hC : 0 ≤ C) {n t : ℕ} (ht : n + 4 ≤ t) (hD : DecayBelow C t)
    {x : ℝ} (hx : Adm t x) (hbl : |x - round x| ≤ epsW)
    (hdepth : epsW < 36 ^ (n + 1) * |x - round x|)
    (hin : ∀ b : ℕ, 2 ≤ b → |9 * 2 ^ b * (x - round x)| ≤ epsW →
      cosF (t - 1) (9 * 2 ^ b * x) ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ 2) :
    cosF t x ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ 2 := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs2 : 2 ≤ s := by omega
  set y := x - round x with hy
  have hden : (0 : ℝ) < ((s + 1 - n - 2 : ℕ) : ℝ) := by
    have : 0 < s + 1 - n - 2 := by omega
    exact_mod_cast this
  set D : ℝ := C / ((s + 1 - n - 2 : ℕ) : ℝ) ^ 2 with hDdef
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
      calc cosF s (9 * 2 ^ b * x) ≤ C * (1 - gamW / 2) / ((s + 1 - n - 2 : ℕ) : ℝ) ^ 2 := this
        _ = C / ((s + 1 - n - 2 : ℕ) : ℝ) ^ 2 * (1 - gamW / 2) := by ring
    · push_neg at hb1
      by_cases hb7 : b < bs + 7
      · -- white exit
        have h1 : epsW < |9 * 2 ^ b * y| := by
          rw [habsw]; exact lt_of_lt_of_le hbs_spec (hmono bs b hb1)
        have h2 : |9 * 2 ^ b * y| < 1 - epsW := by rw [habsw]; exact hbad b hb7
        have hwhite : epsW < |9 * 2 ^ b * x - round (9 * 2 ^ b * x)| := by
          rw [hrc]; exact lt_abs_sub_round_of_mid h1 h2
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hraw := cosF_white_raw (s := s') (by omega) (hD.mono (by omega)) hadm hwhite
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
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (pow_pos hden 2)
          (pow_le_pow_left₀ hden.le hcmp 2)) h1g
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
        exact div_le_div_of_nonneg_left hC (pow_pos hden 2) (pow_le_pow_left₀ hden.le hcmp 2)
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
    _ = C * (1 - gamW / 2) / ((s + 1 - n - 2 : ℕ) : ℝ) ^ 2 := by
      rw [hDdef]
      ring

/-- **The run bound** (Case 2 by induction along the run): a black point whose run ends within
`n` steps satisfies `cosF t x ≤ C (1 - γ/2) / (t - n - 2)^2`. -/
theorem cosF_run_bound {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : ∀ t : ℕ, n + 4 ≤ t → DecayBelow C t →
    ∀ x : ℝ, Adm t x → |x - round x| ≤ epsW → epsW < 36 ^ (n + 1) * |x - round x| →
      cosF t x ≤ C * (1 - gamW / 2) / ((t - n - 2 : ℕ) : ℝ) ^ 2 := by
  induction n with
  | zero =>
    intro t ht hD x hx hbl hdepth
    refine cosF_run_step hC ht hD hx hbl hdepth (fun b hb2 hw => ?_)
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
    refine cosF_run_step hC ht hD hx hbl hdepth (fun b hb2 hw => ?_)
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

/-- The time after which a shallow run closes the induction. -/
noncomputable def Tshallow : ℕ := ⌈80 / gamW⌉₊ + 2 * K0 + 8

/-- **Case 2 proved.** -/
theorem shallowStep : ShallowStep := by
  refine ⟨Tshallow, fun C hC t ht hD x hx hbl hdepth => ?_⟩
  set n := t / K0 with hn
  have hK0 : (40 / gamW : ℝ) ≤ K0 := by
    unfold K0
    push_cast
    linarith [Nat.le_ceil (40 / gamW)]
  have hK0pos : (0 : ℝ) < K0 := by
    have : 1 ≤ K0 := by unfold K0; omega
    exact_mod_cast this
  have hnt : n * K0 ≤ t := Nat.div_mul_le_self t K0
  have hK0' : 2 ≤ K0 := by
    unfold K0
    have : 1 ≤ ⌈40 / gamW⌉₊ := by
      rw [Nat.one_le_ceil_iff]
      exact div_pos (by norm_num) gamW_pos
    omega
  have hn4 : n + 4 ≤ t := by
    have : n * 2 ≤ t := le_trans (Nat.mul_le_mul_left n hK0') hnt
    unfold Tshallow at ht
    omega
  have hrun := cosF_run_bound hC n t hn4 hD x hx hbl hdepth
  refine hrun.trans ?_
  have hγ := gamW_pos
  have hγ1 := gamW_le_one
  have htpos : (0 : ℝ) < t := by
    have : 1 ≤ t := by unfold Tshallow at ht; omega
    exact_mod_cast this
  have hγne : gamW ≠ 0 := hγ.ne'
  have ht80 : 80 / gamW ≤ (t : ℝ) := by
    have : (⌈80 / gamW⌉₊ : ℝ) ≤ t := by
      have : ⌈80 / gamW⌉₊ ≤ t := by unfold Tshallow at ht; omega
      exact_mod_cast this
    exact (Nat.le_ceil _).trans this
  have hnR : (n : ℝ) * (40 / gamW) ≤ t := by
    have : (n : ℝ) * K0 ≤ t := by exact_mod_cast hnt
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hnγ : (n : ℝ) ≤ gamW * t / 40 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (n : ℝ) * (40 / gamW) * gamW = n * 40 := by field_simp
    nlinarith
  have h2γ : 2 ≤ gamW * t / 40 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 80 / gamW * gamW = 80 := by field_simp
    nlinarith
  set u : ℝ := ((t - n - 2 : ℕ) : ℝ) with hu
  have hu_eq : u = (t : ℝ) - n - 2 := by
    have : n + 2 ≤ t := by omega
    rw [hu, Nat.sub_sub, Nat.cast_sub this]
    push_cast
    ring
  have hulow : (1 - gamW / 20) * t ≤ u := by
    rw [hu_eq]
    nlinarith
  have hupos : 0 < u := by
    have : 0 < (1 - gamW / 20) * t := by
      apply mul_pos _ htpos
      linarith
    linarith
  rw [div_le_div_iff₀ (pow_pos hupos 2) (pow_pos htpos 2)]
  have hsq : ((1 - gamW / 20) * t) ^ 2 ≤ u ^ 2 := by
    have : 0 ≤ (1 - gamW / 20) * t := by
      apply mul_nonneg _ htpos.le
      linarith
    exact pow_le_pow_left₀ this hulow 2
  have hkey : (1 - gamW / 2) * (t : ℝ) ^ 2 ≤ u ^ 2 := by
    have : (1 - gamW / 2) * (t : ℝ) ^ 2 ≤ ((1 - gamW / 20) * t) ^ 2 := by
      have ht2 : 0 ≤ (t : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  calc C * (1 - gamW / 2) * (t : ℝ) ^ 2 = C * ((1 - gamW / 2) * (t : ℝ) ^ 2) := by ring
    _ ≤ C * u ^ 2 := mul_le_mul_of_nonneg_left hkey hC

/-- **The crux in one node**: Tao's Case 3 for the dual walk gives `CosWalkDecay`. -/
theorem cosWalkDecay_of_deepStep (hD : DeepStep) {c : ℕ} (hc : ¬ 3 ∣ c) : CosWalkDecay c :=
  cosWalkDecay_of_steps shallowStep hD hc

/-- **The `2^x` axis is summable once Tao's Case 3 holds for the dual walk.** -/
@[blueprint (title := "Collatz mirror: Case 3 of the dual Proposition 7.8 gives summability on the 2^x axis")]
theorem summable_axis_of_deepStep {ν : MeasureTheory.Measure ℝ}
    (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) (hD : DeepStep) :
    Summable fun x : ℕ => ‖NormalNumbers.CollatzMirror.nuHat ν ((2 : ℝ) ^ x)‖ :=
  summable_axis_of_cosWalkDecay hν (cosWalkDecay_of_deepStep hD (by norm_num))


/-! ## Case 3 reduced to a finite-horizon statement -/

/-- **The walk factorizes over time**: the last `m` levels are bounded by their worst case. -/
theorem cosF_split {M : ℝ} {m : ℕ} (hM : ∀ z : ℝ, Adm m z → cosF m z ≤ M) :
    ∀ L : ℕ, ∀ x : ℝ, Adm (m + L) x → cosF (m + L) x ≤ M * cosF L x := by
  intro L
  induction L with
  | zero =>
    intro x hx
    rw [cosF_zero, mul_one]
    exact hM x hx
  | succ L ih =>
    intro x hx
    have hx' : Adm (m + L + 1) x := hx
    rw [← add_assoc, cosF_succ, cosF_succ, ← tsum_mul_left]
    refine (cosF_bounds (m + L) x).2.2.tsum_le_tsum (fun b => ?_)
      ((cosF_bounds L x).2.2.mul_left M)
    have h1 := ih _ (adm_child hx' b)
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b) (realWgt_nonneg x b)
    calc (1 / 2 : ℝ) ^ b * realWgt x b * cosF (m + L) (9 * 2 ^ b * x)
        ≤ (1 / 2 : ℝ) ^ b * realWgt x b * (M * cosF L (9 * 2 ^ b * x)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = M * ((1 / 2 : ℝ) ^ b * realWgt x b * cosF L (9 * 2 ^ b * x)) := by ring

/-- Admissible phases at positive time are at distance at least `3^{-(2t-1)}` from `ℤ` (the
strip of Tao's Lemma 7.4: `3 ∤ u`). -/
theorem abs_sub_round_ge_of_adm {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (hx : Adm t x) :
    1 / (3 : ℝ) ^ (2 * t - 1) ≤ |x - round x| := by
  rcases hx with h | ⟨u, hu, rfl⟩
  · omega
  set N : ℕ := 2 * t - 1 with hN
  have hN1 : 1 ≤ N := by omega
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  have hkey : ((u : ℝ) / 3 ^ N - round ((u : ℝ) / 3 ^ N)) =
      ((u - round ((u : ℝ) / 3 ^ N) * 3 ^ N : ℤ) : ℝ) / 3 ^ N := by
    push_cast
    field_simp
  rw [hkey, abs_div, abs_of_pos h3, div_le_div_iff_of_pos_right h3]
  have hne : (u - round ((u : ℝ) / 3 ^ N) * 3 ^ N : ℤ) ≠ 0 := by
    intro h0
    apply hu
    have hdvd : (3 : ℤ) ∣ round ((u : ℝ) / 3 ^ N) * 3 ^ N :=
      Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
    have hu' : u = round ((u : ℝ) / 3 ^ N) * 3 ^ N := sub_eq_zero.mp h0
    rw [hu']
    exact hdvd
  have := Int.one_le_abs hne
  exact_mod_cast this

/-- A black run from an admissible point at time `t ≥ 1` has length `n < 8t/13`
(`36^n ≤ 3^{2t-1}` and `36^8 > 9^13`). -/
theorem run_lt_of_adm {t n : ℕ} (ht : 1 ≤ t) {x : ℝ} (hx : Adm t x)
    (hn : 36 ^ n * |x - round x| ≤ epsW) : 13 * n < 8 * t := by
  have hge := abs_sub_round_ge_of_adm ht hx
  have h1 : (36 : ℝ) ^ n < 9 ^ t := by
    have hε : epsW < 1 := by unfold epsW; norm_num
    have h3 : (3 : ℝ) ^ (2 * t - 1) ≤ 9 ^ t := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < 3 ^ (2 * t - 1) := by positivity
    have hle : (36 : ℝ) ^ n * (1 / 3 ^ (2 * t - 1)) ≤ epsW :=
      le_trans (mul_le_mul_of_nonneg_left hge (by positivity)) hn
    rw [mul_one_div, div_le_iff₀ hpos] at hle
    nlinarith
  have h1n : (36 : ℕ) ^ n < 9 ^ t := by exact_mod_cast h1
  by_contra hcon
  push_neg at hcon
  have h8 : (36 ^ n) ^ 8 < (9 ^ t) ^ 8 := Nat.pow_lt_pow_left h1n (by norm_num)
  rw [← pow_mul, ← pow_mul] at h8
  have h9 : 9 ^ (t * 8) ≤ 9 ^ (13 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h10 : 9 ^ (13 * n) ≤ 36 ^ (n * 8) := by
    rw [show n * 8 = 8 * n by ring, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (show 9 ^ 13 ≤ 36 ^ 8 by norm_num) n
  omega

/-- **Case 3 as a finite-horizon statement (the crux, open).**  After a black run of class `n`
(`36^n |x̃| ≤ ε < 36^{n+1} |x̃|`, so the run lasts at most `n` steps) from an admissible phase,
`P ≤ n/64` further steps bring the walk below `1/8`, once `n ≥ N0`.  The window `P` may grow
with `n` (polylogarithmically in the intended proof).

No induction constant appears: this is a statement about walks of length `n + P`.  It is Tao's
estimate (7.56) for the dual walk.  Plan, lane G lap 3
(path expansion; negative-binomial anti-concentration; integrality apex lemma
`FourierDualApex.apex_far`; dual Lemma 7.10; supermartingales; Tao's deterministic claim
(7.67)).  Note: false without admissibility (`x̃ = 2^{-r} 36^{-n}` reaches exact integers and
stays black). -/
def DeepDecay : Prop :=
  ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∃ P : ℕ, 64 * P ≤ n ∧ ∀ T : ℕ, 1 ≤ T → ∀ x : ℝ, Adm T x →
    36 ^ n * |x - round x| ≤ epsW → epsW < 36 ^ (n + 1) * |x - round x| →
      cosF (n + P) x ≤ 1 / 8

/-- **Edge: `DeepDecay → DeepStep`.**  Split the walk at `t - (n + P)`: the first `n + P` steps
give `1/8`, the induction hypothesis the rest, and `n < 8t/13`, `P ≤ n/64` leave
`t - n - P ≥ 9t/25`. -/
theorem deepStep_of_deepDecay (h : DeepDecay) : DeepStep := by
  classical
  obtain ⟨N0, hDD⟩ := h
  refine ⟨K0 * (N0 + 1) + 2, fun C hC t ht hD x hx hdeep => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hK0pos : 1 ≤ K0 := by unfold K0; omega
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
  have hn_low : t / K0 + 1 ≤ n := by
    by_contra hlt
    push_neg at hlt
    have h36 : (36 : ℝ) ^ (n + 1) ≤ 36 ^ (t / K0 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_right h36 (abs_nonneg (x - round x))
    linarith
  have hn_run : 36 ^ n * |x - round x| ≤ epsW := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      have : (1 : ℝ) ≤ 36 ^ (t / K0 + 1) := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg (x - round x)]
    · have := Nat.find_min hex (show n - 1 < n by omega)
      push_neg at this
      rwa [show n - 1 + 1 = n by omega] at this
  have hN0 : N0 ≤ n := by
    have hQ : K0 * (N0 + 1) ≤ t := by omega
    have : N0 + 1 ≤ t / K0 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm] at hQ
      exact hQ
    omega
  have h13 := run_lt_of_adm ht1 hx hn_run
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 (t / K0)) hn_low
  obtain ⟨P, hP, hDDn⟩ := hDD n hN0
  have hdd := hDDn t ht1 x hx hn_run hn_spec
  have hLt : n + P < t := by omega
  set m := t - (n + P) with hm
  have hm1 : 1 ≤ m := by omega
  have hmt : m + (n + P) = t := by omega
  have hsplit := cosF_split (M := C / (m : ℝ) ^ 2) (m := m) (fun z hz => by
      have := hD m (by omega) z hz
      rwa [show max m 1 = m by omega] at this) (n + P) x (by rw [hmt]; exact hx)
  rw [hmt] at hsplit
  refine hsplit.trans ?_
  have hm25 : 9 * t ≤ 25 * m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hmR : 9 * (t : ℝ) ≤ 25 * m := by exact_mod_cast hm25
  have hCm : 0 ≤ C / (m : ℝ) ^ 2 := div_nonneg hC (by positivity)
  calc C / (m : ℝ) ^ 2 * cosF (n + P) x ≤ C / (m : ℝ) ^ 2 * (1 / 8) :=
        mul_le_mul_of_nonneg_left hdd hCm
    _ ≤ C / (t : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (pow_pos htpos 2)]
        have : (t : ℝ) ^ 2 ≤ 8 * (m : ℝ) ^ 2 := by nlinarith
        nlinarith

/-- **The crux in one finite-horizon node**: `DeepDecay` gives summability on the `2^x` axis. -/
@[blueprint (title := "Collatz mirror: the dual deep-run decay (Tao's (7.56)) gives summability on the 2^x axis")]
theorem summable_axis_of_deepDecay {ν : MeasureTheory.Measure ℝ}
    (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) (hD : DeepDecay) :
    Summable fun x : ℕ => ‖NormalNumbers.CollatzMirror.nuHat ν ((2 : ℝ) ^ x)‖ :=
  summable_axis_of_deepStep hν (deepStep_of_deepDecay hD)

end NormalNumbers.ConjecturePoolCollatzFourier
