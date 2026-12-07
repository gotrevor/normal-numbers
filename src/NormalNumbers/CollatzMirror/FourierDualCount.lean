/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualApex
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Few deep points in a window (the counting half of Tao's Lemma 7.10, by integrality)

Lane G, lap 4.  Ingredient (4) of the plan for `DeepDecay`.  Along the dual walk from the phase
`θ`, a lattice point `(a, b)` is deep at tolerance `η` when `θ 9^a 2^b` is within `η` of an
integer.  Inside the shell `ε ≤ |phase| < X` and the `b`-window `[a₀, a₀ + W]`:

* `sep_of_apex_ne`: deep points with different apexes have `b`-coordinates at least `D` apart,
  once `(X/ε + 1) η 2^D ≤ 1` (from `apex_far`: the forward-cone case is impossible in the shell,
  and the corner case forces `2^{Δb} (X/ε + 1) η ≥ 1`);
* points with one apex are determined by `(v₉ K, v₂ K)`, both at most `log₂ X`;
* `card_deep_le`: so there are at most `(log₂ X + 1)² (W/D + 1)` deep points in the window.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- The white threshold `ε = 2^{-10}` (the value of `epsW` in `FourierDualWalk`, restated to
keep this module's imports small). -/
noncomputable def epsD : ℝ := 1 / 2 ^ 10

/-- The deep-point predicate in the shell `ε ≤ |phase| < X`. -/
def DeepIn (θ X η : ℝ) (p : ℕ × ℕ) : Prop :=
  epsD ≤ |conePhase θ p.1 p.2| ∧ |conePhase θ p.1 p.2| < X ∧
    |conePhase θ p.1 p.2 - round (conePhase θ p.1 p.2)| ≤ η

theorem deepAt_round {θ X η : ℝ} {p : ℕ × ℕ} (hp : DeepIn θ X η p)
    (hη : η < epsD) :
    DeepAt θ η p.1 p.2 (round (conePhase θ p.1 p.2)) := by
  refine ⟨fun h0 => ?_, hp.2.2⟩
  have h := hp.2.2
  rw [h0, Int.cast_zero, sub_zero] at h
  linarith [hp.1]

/-- The integer part of a point of the shell is at most `Xn`. -/
theorem abs_round_le {θ X η : ℝ} {p : ℕ × ℕ} (hp : DeepIn θ X η p) (hη : η < 1 / 2)
    {Xn : ℕ} (hX : X ≤ Xn) : |round (conePhase θ p.1 p.2)| ≤ Xn := by
  set x := conePhase θ p.1 p.2
  have h1 : |((round x : ℤ) : ℝ)| ≤ |x| + |x - round x| := by
    have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
    rw [abs_sub_comm ((round x : ℤ) : ℝ) x] at this
    linarith
  have h2 : |((round x : ℤ) : ℝ)| < (Xn : ℝ) + 1 := by linarith [hp.2.1, hp.2.2]
  have h3 : |round x| < (Xn : ℤ) + 1 := by
    have : ((|round x| : ℤ) : ℝ) < ((Xn + 1 : ℤ) : ℝ) := by push_cast; exact_mod_cast h2
    exact_mod_cast this
  omega

theorem v2_le_log {K : ℤ} (hK : K ≠ 0) {Xn : ℕ} (h : |K| ≤ Xn) : v2 K ≤ Nat.log 2 Xn := by
  have hd : (2 : ℤ) ^ v2 K ∣ K := by
    have := padicValInt_dvd (p := 2) K; unfold v2; exact_mod_cast this
  have hle : (2 : ℤ) ^ v2 K ≤ |K| := Int.le_of_dvd (abs_pos.mpr hK) ((dvd_abs _ _).mpr hd)
  have hle' : 2 ^ v2 K ≤ Xn := by
    have : ((2 ^ v2 K : ℕ) : ℤ) ≤ (Xn : ℤ) := by push_cast; exact hle.trans h
    exact_mod_cast this
  exact Nat.le_log_of_pow_le (by norm_num) hle'

theorem v9_le_log {K : ℤ} (hK : K ≠ 0) {Xn : ℕ} (h : |K| ≤ Xn) : v9 K ≤ Nat.log 2 Xn := by
  have hd3 : (3 : ℤ) ^ padicValInt 3 K ∣ K := by exact_mod_cast padicValInt_dvd (p := 3) K
  have hd : (9 : ℤ) ^ v9 K ∣ K := by
    refine dvd_trans ?_ hd3
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul]
    exact pow_dvd_pow 3 (by unfold v9; omega)
  have hle : (9 : ℤ) ^ v9 K ≤ |K| := Int.le_of_dvd (abs_pos.mpr hK) ((dvd_abs _ _).mpr hd)
  have h29 : (2 : ℤ) ^ v9 K ≤ 9 ^ v9 K := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hle' : 2 ^ v9 K ≤ Xn := by
    have : ((2 ^ v9 K : ℕ) : ℤ) ≤ (Xn : ℤ) := by push_cast; exact (h29.trans hle).trans h
    exact_mod_cast this
  exact Nat.le_log_of_pow_le (by norm_num) hle'

theorem conePhase_mul_corner (θ : ℝ) (a b A C : ℕ) :
    2 ^ C * conePhase θ (a + A) b = 9 ^ A * conePhase θ a (b + C) := by
  unfold conePhase; rw [pow_add, pow_add]; ring

/-- **Separation in the window.**  Deep points of the shell with different apexes have
`b`-coordinates at least `D` apart. -/
theorem sep_of_apex_ne {θ X η : ℝ} {D : ℕ} (hη : 0 < η) (hηε : η < epsD)
    (hsep : (X / epsD + 1) * η * 2 ^ D ≤ 1) :
    ∀ {p q : ℕ × ℕ}, DeepIn θ X η p → DeepIn θ X η q →
      apex p.1 p.2 (round (conePhase θ p.1 p.2)) ≠ apex q.1 q.2 (round (conePhase θ q.1 q.2)) →
      p.1 ≤ q.1 → p.2 + D ≤ q.2 ∨ q.2 + D ≤ p.2 := by
  intro p q hp hq hne hpq
  have hε : (0 : ℝ) < epsD := by unfold epsD; positivity
  have h1 := deepAt_round hp hηε
  have h2 := deepAt_round hq hηε
  rcases apex_far h1 h2 hpq hne with ⟨hb, hfar⟩ | ⟨hb, hfar⟩
  · -- forward cone: impossible inside the shell
    exfalso
    obtain ⟨A, hA⟩ : ∃ A, q.1 = p.1 + A := ⟨q.1 - p.1, by omega⟩
    obtain ⟨B, hB⟩ : ∃ B, q.2 = p.2 + B := ⟨q.2 - p.2, by omega⟩
    have hph : conePhase θ q.1 q.2 = 9 ^ A * 2 ^ B * conePhase θ p.1 p.2 := by
      rw [hA, hB, conePhase_add]
    have hAB : q.1 - p.1 = A ∧ q.2 - p.2 = B := ⟨by omega, by omega⟩
    rw [hAB.1, hAB.2] at hfar
    have hpos : (0 : ℝ) < 9 ^ A * 2 ^ B := by positivity
    have hq2 := hq.2.1
    rw [hph, abs_mul, abs_of_pos hpos] at hq2
    have hlt : (9 : ℝ) ^ A * 2 ^ B * epsD < X :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp.1 hpos.le) hq2
    have hlt' : (9 : ℝ) ^ A * 2 ^ B < X / epsD := by rwa [lt_div_iff₀ hε]
    have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    have : ((9 : ℝ) ^ A * 2 ^ B + 1) * η < (X / epsD + 1) * η :=
      mul_lt_mul_of_pos_right (by linarith) hη
    have : (X / epsD + 1) * η ≤ (X / epsD + 1) * η * 2 ^ D := by
      have : 0 ≤ (X / epsD + 1) * η := by
        have : 0 ≤ X / epsD := by
          rw [le_div_iff₀ hε]; linarith [hp.1, hp.2.1]
        positivity
      nlinarith
    linarith
  · -- corner: the `b`-gap is at least `D`
    right
    by_contra hlt
    push_neg at hlt
    obtain ⟨A, hA⟩ : ∃ A, q.1 = p.1 + A := ⟨q.1 - p.1, by omega⟩
    obtain ⟨C, hC⟩ : ∃ C, p.2 = q.2 + C := ⟨p.2 - q.2, by omega⟩
    have hAC : q.1 - p.1 = A ∧ p.2 - q.2 = C := ⟨by omega, by omega⟩
    rw [hAC.1, hAC.2] at hfar
    have hCD : C < D := by omega
    have hcorner := conePhase_mul_corner θ p.1 q.2 A C
    rw [← hA, ← hC] at hcorner
    -- `9^A |φ_p| = 2^C |φ_q| < 2^C X`
    have h9 : (9 : ℝ) ^ A * epsD < 2 ^ C * X := by
      have e : (9 : ℝ) ^ A * |conePhase θ p.1 p.2| = 2 ^ C * |conePhase θ q.1 q.2| := by
        have := congrArg (fun z => |z|) hcorner
        simp only [abs_mul, abs_pow, abs_two] at this
        rw [show |(9 : ℝ)| = 9 by norm_num] at this
        linarith
      have := mul_le_mul_of_nonneg_left hp.1 (by positivity : (0 : ℝ) ≤ 9 ^ A)
      have := mul_lt_mul_of_pos_left hq.2.1 (by positivity : (0 : ℝ) < 2 ^ C)
      linarith
    have h9' : (9 : ℝ) ^ A < 2 ^ C * (X / epsD) := by
      rw [mul_div_assoc', lt_div_iff₀ hε]; exact h9
    have h2C : (2 : ℝ) ^ C ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hCD.le
    have : ((9 : ℝ) ^ A + 2 ^ C) * η < 2 ^ C * (X / epsD + 1) * η := by
      have : (9 : ℝ) ^ A + 2 ^ C < 2 ^ C * (X / epsD + 1) := by nlinarith
      exact mul_lt_mul_of_pos_right this hη
    have : 2 ^ C * (X / epsD + 1) * η ≤ (X / epsD + 1) * η * 2 ^ D := by
      have : 0 ≤ (X / epsD + 1) * η := by
        have : 0 ≤ X / epsD := by
          rw [le_div_iff₀ hε]; linarith [hp.1, hp.2.1]
        positivity
      nlinarith
    linarith

/-- **Few deep points in a window.**  A finite set of deep points of the shell
`ε ≤ |phase| < X ≤ Xn` with `b`-coordinates in `[a₀, a₀ + W]` has at most
`(log₂ Xn + 1)² (W / D + 1)` elements, once `(X/ε + 1) η 2^D ≤ 1`. -/
theorem card_deep_le {θ X η : ℝ} {Xn D W a₀ : ℕ} (hη : 0 < η) (hηε : η < epsD)
    (hX : X ≤ Xn) (hD : 1 ≤ D) (hsep : (X / epsD + 1) * η * 2 ^ D ≤ 1)
    (T : Finset (ℕ × ℕ)) (hT : ∀ p ∈ T, DeepIn θ X η p ∧ a₀ ≤ p.2 ∧ p.2 ≤ a₀ + W) :
    T.card ≤ (Nat.log 2 Xn + 1) ^ 2 * (W / D + 1) := by
  classical
  have hε : (0 : ℝ) < epsD := by unfold epsD; positivity
  set l := Nat.log 2 Xn
  set f : ℕ × ℕ → ℕ := fun p => (p.2 - a₀) / D
  have himg : T.image f ⊆ range (W / D + 1) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Finset.mem_range]
    have := (hT p hp).2.2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  -- points with the same quotient share an apex
  have hsame : ∀ p ∈ T, ∀ q ∈ T, f p = f q →
      apex p.1 p.2 (round (conePhase θ p.1 p.2)) = apex q.1 q.2 (round (conePhase θ q.1 q.2)) := by
    intro p hp q hq hfq
    by_contra hne
    have hdiv : ∀ x y : ℕ, a₀ ≤ x → x + D ≤ y → (x - a₀) / D < (y - a₀) / D := by
      intro x y hx hxy
      have : (x - a₀) / D + 1 = (x - a₀ + D) / D := (Nat.add_div_right _ (by omega)).symm
      have : (x - a₀ + D) / D ≤ (y - a₀) / D := Nat.div_le_div_right (by omega)
      omega
    rcases le_total p.1 q.1 with h | h
    · rcases sep_of_apex_ne hη hηε hsep (hT p hp).1 (hT q hq).1 hne h with h' | h'
      · have := hdiv _ _ (hT p hp).2.1 h'; simp only [f] at hfq; omega
      · have := hdiv _ _ (hT q hq).2.1 h'; simp only [f] at hfq; omega
    · rcases sep_of_apex_ne hη hηε hsep (hT q hq).1 (hT p hp).1 (Ne.symm hne) h with h' | h'
      · have := hdiv _ _ (hT q hq).2.1 h'; simp only [f] at hfq; omega
      · have := hdiv _ _ (hT p hp).2.1 h'; simp only [f] at hfq; omega
  have hfib : ∀ c ∈ T.image f, (T.filter fun p => f p = c).card ≤ (l + 1) ^ 2 := by
    intro c _
    set g : ℕ × ℕ → ℕ × ℕ := fun p =>
      (v9 (round (conePhase θ p.1 p.2)), v2 (round (conePhase θ p.1 p.2)))
    have hmaps : ∀ p ∈ T.filter (fun p => f p = c), g p ∈ range (l + 1) ×ˢ range (l + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hdp := (hT p hp.1).1
      have hK := (deepAt_round hdp hηε).1
      have hKle := abs_round_le hdp (by unfold epsD at hηε; linarith) hX
      simp only [g, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (v9_le_log hK hKle), Nat.lt_succ_of_le (v2_le_log hK hKle)⟩
    have hinj : Set.InjOn g (T.filter fun p => f p = c) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have ha := hsame p hp.1 q hq.1 (hp.2.trans hq.2.symm)
      simp only [g, Prod.mk.injEq] at hpq
      unfold apex at ha
      simp only [Prod.mk.injEq] at ha
      rw [hpq.1, hpq.2] at ha
      have h1 : (p.1 : ℤ) = q.1 := by linarith [ha.1]
      have h2 : (p.2 : ℤ) = q.2 := by linarith [ha.2]
      exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
    calc (T.filter fun p => f p = c).card ≤ (range (l + 1) ×ˢ range (l + 1)).card :=
          Finset.card_le_card_of_injOn g hmaps hinj
      _ = (l + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
  calc T.card ≤ (l + 1) ^ 2 * (T.image f).card := Finset.card_le_mul_card_image T _ hfib
    _ ≤ (l + 1) ^ 2 * (range (W / D + 1)).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)
    _ = (l + 1) ^ 2 * (W / D + 1) := by rw [Finset.card_range]

end NormalNumbers.ConjecturePoolCollatzFourier
