/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Layer 3 core of the generic pair-window checker: real size of a term list

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).


A term `(c, a, b)` is `c · X^a · U^b` with `X, U > 0`.  `good_lower`: a list whose terms all have
the sign `σ` has `|Σ| ≥ |c_lead| X^a U^b` for any member.  `bad_upper`: if every monomial of a
list has log size `a log X + b log U ≤ M`, then `|Σ| ≤ (Σ|c|)·exp M`.  `split_lower` combines
them: a good part bounded below and a bad part bounded above.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

abbrev Terms := List (ℤ × ℕ × ℕ)

noncomputable def tval (t : ℤ × ℕ × ℕ) (X U : ℝ) : ℝ := (t.1 : ℝ) * X^t.2.1 * U^t.2.2

noncomputable def sval (ts : Terms) (X U : ℝ) : ℝ := (ts.map (fun t => tval t X U)).sum

def absSum (ts : Terms) : ℕ := (ts.map (fun t => t.1.natAbs)).sum

theorem sval_cons (t : ℤ × ℕ × ℕ) (ts : Terms) (X U : ℝ) :
    sval (t :: ts) X U = tval t X U + sval ts X U := by simp [sval]

/-- All terms have sign `σ`: then `σ · Σ` is a sum of nonnegative terms, each one a lower bound. -/
theorem good_lower (G : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (X U : ℝ) (hX : 0 < X) (hU : 0 < U)
    (hsign : ∀ t ∈ G, 0 ≤ σ * t.1) (lead : ℤ × ℕ × ℕ) (hl : lead ∈ G) :
    |(lead.1 : ℝ)| * X^lead.2.1 * U^lead.2.2 ≤ |sval G X U| := by
  have key : ∀ ts : Terms, (∀ t ∈ ts, 0 ≤ σ * t.1) →
      0 ≤ (σ:ℝ) * sval ts X U ∧ ∀ t ∈ ts, |(t.1 : ℝ)| * X^t.2.1 * U^t.2.2 ≤ (σ:ℝ) * sval ts X U := by
    intro ts
    induction ts with
    | nil => intro _; simp [sval]
    | cons t ts ih =>
      intro h
      obtain ⟨ih0, ih1⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have ht : 0 ≤ σ * t.1 := h t List.mem_cons_self
      have hmono : 0 < X^t.2.1 * U^t.2.2 := by positivity
      have ht' : (σ:ℝ) * tval t X U = |(t.1:ℝ)| * X^t.2.1 * U^t.2.2 := by
        unfold tval
        have : |(t.1:ℝ)| = (σ:ℝ) * t.1 := by
          rcases hσ with rfl | rfl
          · simp only [Int.cast_one, one_mul]; exact abs_of_nonneg (by exact_mod_cast (by simpa using ht))
          · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
            exact abs_of_nonpos (by have : (0:ℤ) ≤ -t.1 := by simpa using ht
                                    have : (t.1:ℝ) ≤ 0 := by exact_mod_cast (by omega : t.1 ≤ 0)
                                    exact this)
        rw [this]; ring
      have hpos : 0 ≤ (σ:ℝ) * tval t X U := by rw [ht']; positivity
      rw [sval_cons, mul_add]
      refine ⟨by linarith, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [← ht']; linarith
      · have := ih1 s hs; linarith
  obtain ⟨_, h1⟩ := key G hsign
  have hσabs : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  calc |(lead.1 : ℝ)| * X^lead.2.1 * U^lead.2.2 ≤ (σ:ℝ) * sval G X U := h1 lead hl
    _ ≤ |(σ:ℝ) * sval G X U| := le_abs_self _
    _ = |sval G X U| := by rw [abs_mul, hσabs, one_mul]

/-- Every monomial below `exp M` in log size: `|Σ| ≤ (Σ|c|)·exp M`. -/
theorem bad_upper (Bd : Terms) (X U M : ℝ) (hX : 0 < X) (hU : 0 < U)
    (hsize : ∀ t ∈ Bd, (t.2.1:ℝ) * Real.log X + t.2.2 * Real.log U ≤ M) :
    |sval Bd X U| ≤ (absSum Bd : ℝ) * Real.exp M := by
  induction Bd with
  | nil => simp [sval, absSum]
  | cons t ts ih =>
    rw [sval_cons]
    have ih' := ih (fun s hs => hsize s (List.mem_cons_of_mem _ hs))
    have ht := hsize t List.mem_cons_self
    have hmono : X^t.2.1 * U^t.2.2 ≤ Real.exp M := by
      have e : X^t.2.1 * U^t.2.2 = Real.exp ((t.2.1:ℝ) * Real.log X + t.2.2 * Real.log U) := by
        rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
      rw [e]; exact Real.exp_le_exp.mpr ht
    have h1 : |tval t X U| ≤ (t.1.natAbs : ℝ) * Real.exp M := by
      unfold tval
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < X^t.2.1),
        abs_of_pos (by positivity : (0:ℝ) < U^t.2.2), mul_assoc]
      have : |(t.1:ℝ)| = (t.1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have : (absSum (t :: ts) : ℝ) = t.1.natAbs + absSum ts := by simp [absSum]
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 ih')

/-- Good part bounded below by `A`, bad part bounded above by `E < A`: the sum is at least
`A − E` in absolute value, in particular nonzero. -/
theorem split_lower (G Bd : Terms) (X U A E : ℝ) (hA : A ≤ |sval G X U|) (hE : |sval Bd X U| ≤ E) :
    A - E ≤ |sval (G ++ Bd) X U| := by
  have : sval (G ++ Bd) X U = sval G X U + sval Bd X U := by simp [sval]
  rw [this]
  have := abs_sub_abs_le_abs_sub (sval G X U) (-sval Bd X U)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-- **Cell lower bound.**  Good terms of one sign with leader `lead`; every bad monomial at least
`γ` below the leader in log size; and the bad absolute sum below `|c_lead| · e^γ`.  Then the
projected form is at least `|c_lead| X^a U^b − (Σ_bad |c|) e^(λ − γ) > 0`. -/
theorem cell_lower (G Bd : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (X U γ : ℝ) (hX : 0 < X)
    (hU : 0 < U) (hsign : ∀ t ∈ G, 0 ≤ σ * t.1) (lead : ℤ × ℕ × ℕ) (hl : lead ∈ G)
    (hbad : ∀ t ∈ Bd, (t.2.1:ℝ) * Real.log X + t.2.2 * Real.log U ≤
      (lead.2.1:ℝ) * Real.log X + lead.2.2 * Real.log U - γ) :
    |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2 - (absSum Bd : ℝ) * Real.exp (-γ) *
        (X^lead.2.1 * U^lead.2.2) ≤ |sval (G ++ Bd) X U| := by
  have hg := good_lower G σ hσ X U hX hU hsign lead hl
  have hb := bad_upper Bd X U _ hX hU hbad
  have e : Real.exp ((lead.2.1:ℝ) * Real.log X + lead.2.2 * Real.log U - γ) =
      Real.exp (-γ) * (X^lead.2.1 * U^lead.2.2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, ← Real.log_pow, ← Real.log_pow,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]; ring
  rw [e] at hb
  have := split_lower G Bd X U _ _ hg hb
  linarith

/-- **Cell contradiction.**  The projected value `ΦU` is at least `lo`, the projection error is
below `lo`, the cleared integer `Z = jw · Φ` is divisible by `2^F`, and `jw (|ΦU| + err) < 2^F`. -/
theorem cell_contra (Φ ΦU lo err jw : ℝ) (Z : ℤ) (F : ℕ) (hlo : lo ≤ |ΦU|)
    (herr : |Φ - ΦU| ≤ err) (hlt : err < lo) (hjw : 0 < jw) (hZ : (Z:ℝ) = jw * Φ)
    (hup : jw * (|ΦU| + err) < 2^F) (hdvd : (2:ℤ)^F ∣ Z) : False := by
  have hΦ : Φ ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg] at herr; linarith
  have hZ0 : Z ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hZ
    rcases mul_eq_zero.mp hZ.symm with h | h
    · exact hjw.ne' h
    · exact hΦ h
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hZ0 hc
  have h1 : (1:ℝ) ≤ |(c:ℝ)| := by
    have : (1:ℤ) ≤ |c| := Int.one_le_abs hc0
    exact_mod_cast this
  have hZabs : (2:ℝ)^F ≤ |(Z:ℝ)| := by
    rw [hc]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^F)]
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) F]
  have hΦle : |Φ| ≤ |ΦU| + err := by
    have := abs_sub_abs_le_abs_sub Φ ΦU; linarith
  rw [hZ, abs_mul, abs_of_pos hjw] at hZabs
  nlinarith [mul_le_mul_of_nonneg_left hΦle hjw.le]

end NormalNumbers.SqrtTwoRoutes.PairCert
