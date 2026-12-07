/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertPoly
import NormalNumbers.SqrtTwoRoutes.PairCertReal
import NormalNumbers.SqrtTwoRoutes.PairCertScalars
import NormalNumbers.SqrtTwoRoutes.PairCertTrunc

/-!
# Layer 3 of the generic pair-window checker: one cell, from form data to `False`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

A form term `(a, c, e, γ, k)` is `k · X^a Y^c B^e j^γ`.  With `X = j² X'`, `Y = j² U²`, `B = j W`
and a homogeneous form of degree `J` (`2a + 2c + e + γ = J`), the integer value is
`j^J · rval f X' U W` (`cast_eval`), where `rval` is `Σ k X'^a U^(2c) W^e`.  With `e ≤ 1` it splits
as `P + W Q` (`rval_split`); replacing `W` by `U` gives the term list `projRaw f` (exponents
`(a, 2c + e)`), so `square_correction` bounds the projection error.

`cell_core` is the generic real-side contradiction for one cell: a good group bounded below by
`glo · M*`, bad terms at least `γ` below the leader monomial `M* = X'^a* U^b*` in log size, all
terms at most `ρ` above it, the projection factor `|1 − X'|/U² ≤ ε`, and a dyadic floor `2^F ∣ Z`
above the resulting size bound.  The cell data supplies `γ`, `ρ`, `ε` and `F` through
`affine_nonneg` (the next layer).
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- Real value of a form after dividing out `j`: `Σ k X'^a U^(2c) W^e`. -/
noncomputable def rval (f : Form) (X' U W : ℝ) : ℝ :=
  (f.map fun t => (t.2.2.2.2 : ℝ) * X'^t.1 * U^(2*t.2.1) * W^t.2.2.1).sum

/-- The `e = 0` part and the `e = 1` coefficient of `W`. -/
noncomputable def rvalP (f : Form) (X' U : ℝ) : ℝ :=
  ((f.filter fun t => t.2.2.1 = 0).map fun t => (t.2.2.2.2 : ℝ) * X'^t.1 * U^(2*t.2.1)).sum

noncomputable def rvalQ (f : Form) (X' U : ℝ) : ℝ :=
  ((f.filter fun t => t.2.2.1 = 1).map fun t => (t.2.2.2.2 : ℝ) * X'^t.1 * U^(2*t.2.1)).sum

/-- The projected term list: `(k, a, 2c + e)`, i.e. `k · X'^a · U^(2c+e)`. -/
def projRaw (f : Form) : Terms := f.map fun t => (t.2.2.2.2, t.1, 2*t.2.1 + t.2.2.1)

/-- The `e = 1` part of the projected list, i.e. the terms of `U · Q`. -/
def projQ (f : Form) : Terms := projRaw (f.filter fun t => t.2.2.1 = 1)

theorem cast_eval (f : Form) (J : ℕ) (hhom : ∀ t ∈ f, 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 = J)
    (X Y B j : ℤ) (X' U W : ℝ) (hX : (X:ℝ) = (j:ℝ)^2 * X') (hY : (Y:ℝ) = (j:ℝ)^2 * U^2)
    (hB : (B:ℝ) = (j:ℝ) * W) :
    ((f.eval X Y B j : ℤ) : ℝ) = (j:ℝ)^J * rval f X' U W := by
  induction f with
  | nil => simp [Form.eval, rval]
  | cons t f ih =>
    have ih' := ih (fun s hs => hhom s (List.mem_cons_of_mem _ hs))
    have ht := hhom t List.mem_cons_self
    simp only [Form.eval, rval, List.map_cons, List.sum_cons, Int.cast_add] at ih' ⊢
    rw [ih', mul_add]
    congr 1
    push_cast
    rw [hX, hY, hB, ← ht]
    ring

theorem rval_split (f : Form) (he : ∀ t ∈ f, t.2.2.1 ≤ 1) (X' U W : ℝ) :
    rval f X' U W = rvalP f X' U + W * rvalQ f X' U := by
  induction f with
  | nil => simp [rval, rvalP, rvalQ]
  | cons t f ih =>
    have ih' := ih (fun s hs => he s (List.mem_cons_of_mem _ hs))
    have ht := he t List.mem_cons_self
    simp only [rval, rvalP, rvalQ] at ih' ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with h0 | h1
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h0, decide_true,
        if_true, zero_ne_one, decide_false, Bool.false_eq_true, if_false, pow_zero, mul_one]
      rw [ih']; ring
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, decide_true,
        if_true, one_ne_zero, decide_false, Bool.false_eq_true, if_false, pow_one]
      rw [ih']; ring

theorem rval_self (f : Form) (X' U : ℝ) : rval f X' U U = sval (projRaw f) X' U := by
  induction f with
  | nil => simp [rval, sval, projRaw]
  | cons t f ih =>
    simp only [rval, sval, projRaw, List.map_cons, List.sum_cons, tval] at ih ⊢
    rw [ih, pow_add]; ring

theorem projQ_eq (f : Form) (X' U : ℝ) : sval (projQ f) X' U = U * rvalQ f X' U := by
  have hs := rval_self (f.filter fun t => t.2.2.1 = 1) X' U
  have he : ∀ t ∈ f.filter (fun t => t.2.2.1 = 1), t.2.2.1 ≤ 1 := by
    intro t ht; have := (List.mem_filter.mp ht).2; simp at this; omega
  rw [rval_split _ he] at hs
  have hP : rvalP (f.filter fun t => t.2.2.1 = 1) X' U = 0 := by
    unfold rvalP; rw [List.filter_filter]
    have : (f.filter fun t => (decide (t.2.2.1 = 0) && decide (t.2.2.1 = 1))) = [] := by
      rw [List.filter_eq_nil_iff]; intro t _; simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [this]; simp
  have hQ : rvalQ (f.filter fun t => t.2.2.1 = 1) X' U = rvalQ f X' U := by
    unfold rvalQ; rw [List.filter_filter]; simp
  unfold projQ; rw [← hs, hP, hQ, zero_add]

theorem sval_filter (ts : Terms) (p : ℤ × ℕ × ℕ → Bool) (X U : ℝ) :
    sval ts X U = sval (ts.filter p) X U + sval (ts.filter fun t => !p t) X U := by
  induction ts with
  | nil => simp [sval]
  | cons t ts ih =>
    rw [sval_cons, ih]
    cases hp : p t <;> simp [hp, sval_cons] <;> ring

/-- Weighted absolute sum `Σ |c| · 5^b` (`√18 < 5` absorbs the `U = √18 T / j` scale). -/
def wabs (ts : Terms) : ℕ := (ts.map fun t => t.1.natAbs * 5^t.2.2).sum

/-- Raw-scale upper bound: with `X' ≤ X`, `U ≤ 5T` and every raw exponent `a log X + b log T ≤ Λ`,
`|Σ| ≤ (Σ |c| 5^b) e^Λ`. -/
theorem weighted_upper (ts : Terms) (X' U X T Λ : ℝ) (hX'0 : 0 < X') (hX'X : X' ≤ X)
    (hU0 : 0 < U) (hUT : U ≤ 5*T)
    (hsize : ∀ t ∈ ts, (t.2.1:ℝ) * Real.log X + t.2.2 * Real.log T ≤ Λ) :
    |sval ts X' U| ≤ (wabs ts : ℝ) * Real.exp Λ := by
  have hX : 0 < X := lt_of_lt_of_le hX'0 hX'X
  have hT : 0 < T := by linarith
  induction ts with
  | nil => simp [sval, wabs]
  | cons t ts ih =>
    rw [sval_cons]
    have ih' := ih (fun s hs => hsize s (List.mem_cons_of_mem _ hs))
    have ht := hsize t List.mem_cons_self
    have hmono : X^t.2.1 * T^t.2.2 ≤ Real.exp Λ := by
      have e : X^t.2.1 * T^t.2.2 = Real.exp ((t.2.1:ℝ) * Real.log X + t.2.2 * Real.log T) := by
        rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
      rw [e]; exact Real.exp_le_exp.mpr ht
    have h1 : |tval t X' U| ≤ (t.1.natAbs : ℝ) * 5^t.2.2 * Real.exp Λ := by
      unfold tval
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < X'^t.2.1),
        abs_of_pos (by positivity : (0:ℝ) < U^t.2.2)]
      have hc : |(t.1:ℝ)| = (t.1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hc]
      have hXa : X'^t.2.1 ≤ X^t.2.1 := pow_le_pow_left₀ hX'0.le hX'X _
      have hUb : U^t.2.2 ≤ 5^t.2.2 * T^t.2.2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hU0.le hUT _
      calc (t.1.natAbs : ℝ) * X'^t.2.1 * U^t.2.2
          ≤ (t.1.natAbs : ℝ) * X^t.2.1 * (5^t.2.2 * T^t.2.2) := by gcongr
        _ = (t.1.natAbs : ℝ) * 5^t.2.2 * (X^t.2.1 * T^t.2.2) := by ring
        _ ≤ _ := by gcongr
    have : (wabs (t :: ts) : ℝ) = t.1.natAbs * 5^t.2.2 + wabs ts := by simp [wabs]
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 ih')

/-- Leader lower bound on the raw scale: `X' ≥ X/4` and `U ≥ T` (`j ≤ 2`). -/
theorem lead_lower (G : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (X' U X T : ℝ) (hX : 0 < X)
    (hX' : X/4 ≤ X') (hT : 0 < T) (hUT : T ≤ U) (hsign : ∀ t ∈ G, 0 ≤ σ * t.1)
    (lead : ℤ × ℕ × ℕ) (hl : lead ∈ G) :
    (|(lead.1:ℝ)| / 4^lead.2.1) *
      Real.exp (lead.2.1 * Real.log X + lead.2.2 * Real.log T) ≤ |sval G X' U| := by
  have hg := good_lower G σ hσ X' U (by linarith) (by linarith) hsign lead hl
  have e : Real.exp (lead.2.1 * Real.log X + lead.2.2 * Real.log T) =
      X^lead.2.1 * T^lead.2.2 := by
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  rw [e]
  calc |(lead.1:ℝ)| / 4^lead.2.1 * (X^lead.2.1 * T^lead.2.2)
      = |(lead.1:ℝ)| * (X/4)^lead.2.1 * T^lead.2.2 := by rw [div_pow]; ring
    _ ≤ |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 := by
        have hX'0 : 0 < X' := by linarith [div_pos hX (by norm_num : (0:ℝ) < 4)]
        gcongr
    _ ≤ _ := hg

theorem split_filter_lower (ts : Terms) (p : ℤ × ℕ × ℕ → Bool) (X' U A E : ℝ)
    (hA : A ≤ |sval (ts.filter p) X' U|) (hE : |sval (ts.filter fun t => !p t) X' U| ≤ E) :
    A - E ≤ |sval ts X' U| := by
  have := split_lower _ _ X' U A E hA hE
  have e : sval (ts.filter p ++ ts.filter fun t => !p t) X' U = sval ts X' U := by
    rw [sval_filter ts p]; simp only [sval, List.map_append, List.sum_append]
  rwa [e] at this

/-- **Generic cell contradiction** (abstract sizes).  `Z` is the integer value of the form `f`
(homogeneous of degree `J`, linear in `B`) at `X = j² X'`, `Y = j² U²`, `B = j W` with
`W² = U² + 1 − X'`.  The projected value is at least `lo` and at most `Eall`, the `B`-part at most
`EQ`, the projection factor `|1 − X'|/U² ≤ ε`; then `ε EQ < lo` and `j^J (Eall + ε EQ) < 2^F`
contradict `2^F ∣ Z`. -/
theorem cell_core (f : Form) (J : ℕ)
    (hhom : ∀ t ∈ f, 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 = J) (he : ∀ t ∈ f, t.2.2.1 ≤ 1)
    (X Y B j : ℤ) (X' U W : ℝ) (hj : 0 < j) (hU : 0 < U) (hW : 0 ≤ W)
    (hX : (X:ℝ) = (j:ℝ)^2 * X') (hY : (Y:ℝ) = (j:ℝ)^2 * U^2) (hB : (B:ℝ) = (j:ℝ) * W)
    (hsq : W^2 = U^2 + 1 - X') (lo Eall EQ ε : ℝ) (hε0 : 0 ≤ ε)
    (hlo : lo ≤ |sval (projRaw f) X' U|) (hall : |sval (projRaw f) X' U| ≤ Eall)
    (hQ : |sval (projQ f) X' U| ≤ EQ) (hproj : |1 - X'| / U^2 ≤ ε) (hmargin : ε * EQ < lo)
    (F : ℕ) (hdvd : (2:ℤ)^F ∣ f.eval X Y B j)
    (hsizeF : (j:ℝ)^J * (Eall + ε * EQ) < 2^F) : False := by
  have herr : |rval f X' U W - sval (projRaw f) X' U| ≤ ε * EQ := by
    have h1 := square_correction W U X' (rvalP f X' U) (rvalQ f X' U) hW hU hsq
    rw [← rval_split f he, ← rval_split f he, rval_self, ← projQ_eq] at h1
    exact h1.trans (mul_le_mul hproj hQ (abs_nonneg _) hε0)
  have hjw : (0:ℝ) < (j:ℝ)^J := by positivity
  refine cell_contra (rval f X' U W) (sval (projRaw f) X' U) lo (ε * EQ) ((j:ℝ)^J)
    (f.eval X Y B j) F hlo herr hmargin hjw (cast_eval f J hhom X Y B j X' U W hX hY hB) ?_ hdvd
  calc (j:ℝ)^J * (|sval (projRaw f) X' U| + ε * EQ) ≤ (j:ℝ)^J * (Eall + ε * EQ) := by gcongr
    _ < 2^F := hsizeF

/-! ## Integer cell data and the affine checks -/

/-- A closed cell `pl/ql ≤ s ≤ pr/qr` in `s = log X / log T`. -/
structure CellData where
  pl : ℤ
  ql : ℤ
  pr : ℤ
  qr : ℤ

/-- `0 ≤ m s + b0` at both endpoints, after clearing denominators. -/
def affOK (c : CellData) (m b0 : ℤ) : Bool :=
  decide (0 ≤ m*c.pl + b0*c.ql) && decide (0 ≤ m*c.pr + b0*c.qr)

theorem aff_hom (c : CellData) (hq : 0 < c.ql) (hQ : 0 < c.qr) (m b0 : ℤ)
    (h : affOK c m b0 = true) (x ℓ : ℝ) (hℓ : 0 < ℓ) (hl : (c.pl:ℝ) * ℓ ≤ c.ql * x)
    (hr : (c.qr:ℝ) * x ≤ c.pr * ℓ) : 0 ≤ (m:ℝ) * x + b0 * ℓ := by
  simp only [affOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := affine_nonneg m b0 c.pl c.ql c.pr c.qr hq hQ h.1 h.2 (s := x/ℓ)
    (by rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith)
    (by rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]; linarith)
  have e : (m:ℝ)*x + b0*ℓ = ℓ * ((m:ℝ)*(x/ℓ) + b0) := by field_simp
  rw [e]; exact mul_nonneg hℓ.le hs

/-- Raw exponent `(a, b)` dominated by the leader `(la, lb)` on the cell. -/
def domOK (c : CellData) (la lb : ℕ) (t : ℤ × ℕ × ℕ) : Bool :=
  affOK c ((la:ℤ) - t.2.1) ((lb:ℤ) - t.2.2)

/-- Raw exponent at least `gn/gd` below the leader on the cell. -/
def badOK (c : CellData) (la lb gn gd : ℕ) (t : ℤ × ℕ × ℕ) : Bool :=
  affOK c ((gd:ℤ) * ((la:ℤ) - t.2.1)) ((gd:ℤ) * ((lb:ℤ) - t.2.2) - gn)

/-- Adic exponent `α r + 2β`, with `(2d+1) r ≥ d s + 1`, at least `gn/gd` above the leader. -/
def adicOK (c : CellData) (d la lb gn gd : ℕ) (q : ℕ × ℕ) : Bool :=
  affOK c ((q.1:ℤ) * d * gd - (2*d+1) * gd * la)
    ((q.1:ℤ) * gd + (2*d+1) * gd * (2 * (q.2:ℤ) - lb) - (2*d+1) * gn)

theorem dom_real (c : CellData) (hq : 0 < c.ql) (hQ : 0 < c.qr) (la lb : ℕ) (t : ℤ × ℕ × ℕ)
    (h : domOK c la lb t = true) (x ℓ : ℝ) (hℓ : 0 < ℓ) (hl : (c.pl:ℝ) * ℓ ≤ c.ql * x)
    (hr : (c.qr:ℝ) * x ≤ c.pr * ℓ) : (t.2.1:ℝ) * x + t.2.2 * ℓ ≤ la * x + lb * ℓ := by
  have := aff_hom c hq hQ _ _ h x ℓ hℓ hl hr
  push_cast at this; linarith

theorem bad_real (c : CellData) (hq : 0 < c.ql) (hQ : 0 < c.qr) (la lb gn gd : ℕ) (hgd : 0 < gd)
    (t : ℤ × ℕ × ℕ) (h : badOK c la lb gn gd t = true) (x ℓ : ℝ) (hℓ : 0 < ℓ)
    (hl : (c.pl:ℝ) * ℓ ≤ c.ql * x) (hr : (c.qr:ℝ) * x ≤ c.pr * ℓ) :
    (t.2.1:ℝ) * x + t.2.2 * ℓ ≤ la * x + lb * ℓ - (gn / gd : ℝ) * ℓ := by
  have := aff_hom c hq hQ _ _ h x ℓ hℓ hl hr
  push_cast at this
  have hg : (0:ℝ) < gd := by exact_mod_cast hgd
  have e : (gn / gd : ℝ) * ℓ = gn * ℓ / gd := by ring
  rw [e, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hg]
  nlinarith

theorem adic_real (c : CellData) (hq : 0 < c.ql) (hQ : 0 < c.qr) (d la lb gn gd : ℕ)
    (hgd : 0 < gd) (q : ℕ × ℕ) (h : adicOK c d la lb gn gd q = true) (x ℓ η : ℝ) (hℓ : 0 < ℓ)
    (hl : (c.pl:ℝ) * ℓ ≤ c.ql * x) (hr : (c.qr:ℝ) * x ≤ c.pr * ℓ)
    (hη : (d:ℝ) * x + ℓ ≤ (2*d+1) * η) :
    la * x + lb * ℓ + (gn / gd : ℝ) * ℓ ≤ (q.1:ℝ) * η + 2 * q.2 * ℓ := by
  have := aff_hom c hq hQ _ _ h x ℓ hℓ hl hr
  push_cast at this
  have hg : (0:ℝ) < gd := by exact_mod_cast hgd
  have hα : (q.1:ℝ) * ((d:ℝ) * x + ℓ) ≤ (q.1:ℝ) * ((2*d+1) * η) :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  have hd : (0:ℝ) < 2*d+1 := by positivity
  have e : (gn / gd : ℝ) * ℓ = gn * ℓ / gd := by ring
  have key : (2*d+1) * gd * (la * x + lb * ℓ) + (2*d+1) * gn * ℓ ≤
      (2*d+1) * gd * ((q.1:ℝ) * η + 2 * q.2 * ℓ) := by nlinarith
  rw [e]
  have key' : (2*d+1) * (gd * (la * x + lb * ℓ) + gn * ℓ) ≤
      (2*d+1) * (gd * ((q.1:ℝ) * η + 2 * q.2 * ℓ)) := by linarith
  have k2 := le_of_mul_le_mul_left key' hd
  have : gd * (la * x + lb * ℓ + gn * ℓ / gd) = gd * (la * x + lb * ℓ) + gn * ℓ := by
    field_simp
  nlinarith

/-! ## The dyadic floor from a Pareto cover -/

/-- Every nonzero monomial of `expandForm f` dominates a Pareto point of `P`. -/
def coverOK (f : Form) (P : List (ℕ × ℕ)) : Bool :=
  (expandForm f).all fun m => m.2.2.2 == 0 || P.any fun q => decide (q.1 ≤ m.1 ∧ q.2 ≤ m.2.1)

theorem dyadic_floor (f : Form) (P : List (ℕ × ℕ)) (hP : P ≠ []) (hcov : coverOK f P = true)
    (h t : ℕ) (U0 V0 j : ℤ) :
    ∃ q ∈ P, (2:ℤ)^(h*q.1 + (2*t+1)*q.2) ∣
      (expandForm f).eval (2^h * U0) (2^(2*t+1) * V0) j := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P.toFinset
    (fun q : ℕ × ℕ => h*q.1 + (2*t+1)*q.2) (by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil P hP
      exact ⟨a, List.mem_toFinset.mpr ha⟩)
  refine ⟨q, List.mem_toFinset.mp hq, dvd_of_support _ h t _ U0 V0 j ?_⟩
  intro m hm h0
  simp only [coverOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at hcov
  rcases hcov m hm with hz | ⟨q', hq', h1, h2⟩
  · exact absurd hz h0
  · have := hmin q' (List.mem_toFinset.mpr hq')
    calc h*q.1 + (2*t+1)*q.2 ≤ h*q'.1 + (2*t+1)*q'.2 := this
      _ ≤ h * m.1 + (2*t+1) * m.2.1 := by gcongr

/-! ## One cell: integer data plus the real instance give `False` -/

/-- Good predicate: the leader's sign. -/
def goodP (σ : ℤ) (t : ℤ × ℕ × ℕ) : Bool := decide (0 ≤ σ * t.1)

theorem projQ_sub (f : Form) (t : ℤ × ℕ × ℕ) (ht : t ∈ projQ f) : t ∈ projRaw f := by
  unfold projQ projRaw at ht
  unfold projRaw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, rfl⟩

/-- The real instance: `X' = X/j²`, `U = √18 T/j`, `W = B/j`. -/
theorem inst_facts (j X B T : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hX1 : 1 ≤ X) (hB0 : 0 ≤ B)
    (hBsq : B^2 = 18*T^2 + j^2 - X) (hT1 : (1:ℝ) ≤ T) :
    ∃ X' U W : ℝ, (X:ℝ) = (j:ℝ)^2 * X' ∧ (((18*T^2 : ℤ)) : ℝ) = (j:ℝ)^2 * U^2 ∧
      (B:ℝ) = (j:ℝ) * W ∧ W^2 = U^2 + 1 - X' ∧ 0 < U ∧ 0 ≤ W ∧ 0 < X' ∧ X' ≤ X ∧
      (X:ℝ)/4 ≤ X' ∧ U ≤ 5*T ∧ (T:ℝ) ≤ U := by
  have hT0 : (0:ℝ) < T := by linarith
  have hX0 : (0:ℝ) < X := by linarith [show (1:ℝ) ≤ X by exact_mod_cast hX1]
  have hj1r : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hj2r : (j:ℝ) ≤ 2 := by exact_mod_cast hj2
  have hj0 : (0:ℝ) < j := by linarith
  have hs18 : Real.sqrt 18 ^ 2 = 18 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 ≤ Real.sqrt 18 := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs5 : Real.sqrt 18 ≤ 5 := by
    rw [show (5:ℝ) = Real.sqrt 25 by rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hj2sq : (j:ℝ)^2 ≤ 4 := by nlinarith
  have hj1sq : 1 ≤ (j:ℝ)^2 := by nlinarith
  have hBsqr : (B:ℝ)^2 = 18*(T:ℝ)^2 + (j:ℝ)^2 - X := by exact_mod_cast hBsq
  refine ⟨X / j^2, Real.sqrt 18 * T / j, B / j, by field_simp, ?_, by field_simp, ?_,
    by positivity, div_nonneg (by exact_mod_cast hB0) hj0.le, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, hs18]; push_cast; field_simp
  · rw [div_pow, div_pow, mul_pow, hs18, hBsqr]; field_simp
  · rw [div_le_iff₀ (by positivity)]; exact le_mul_of_one_le_right hX0.le hj1sq
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left hj2sq hX0.le
  · rw [div_le_iff₀ hj0]
    calc Real.sqrt 18 * T ≤ 5 * T := mul_le_mul_of_nonneg_right hs5 hT0.le
      _ = 5 * T * 1 := by ring
      _ ≤ 5 * T * j := mul_le_mul_of_nonneg_left hj1r (by positivity)
  · rw [le_div_iff₀ hj0]
    calc (T:ℝ) * j ≤ T * 2 := mul_le_mul_of_nonneg_left hj2r hT0.le
      _ ≤ T * 4 := by linarith
      _ = 4 * T := by ring
      _ ≤ Real.sqrt 18 * T := mul_le_mul_of_nonneg_right hs4 hT0.le

/-- `e^(r t log 2) ≥ 2^k` once `k ≤ r t`, with `r = n/m`. -/
theorem exp_bits (n m k t : ℕ) (hm : 0 < m) (hk : k * m ≤ t * n) :
    (2:ℝ)^k ≤ Real.exp ((n / m : ℝ) * (t * Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e2 : (2:ℝ)^k = Real.exp ((k:ℝ) * Real.log 2) := by
    rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]
  rw [e2]
  apply Real.exp_le_exp.mpr
  have hk' : (k:ℝ) * m ≤ t * n := by exact_mod_cast hk
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have : (k:ℝ) ≤ n / m * t := by rw [div_mul_eq_mul_div, le_div_iff₀ hmr]; linarith
  nlinarith

theorem two_pow_exp (n : ℕ) : (2:ℝ)^n = Real.exp ((n:ℝ) * Real.log 2) := by
  rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]

/-- The margin arithmetic of one cell. -/
theorem margin_num (A Bb c4 E eT eg k2r : ℝ) (hA : 0 ≤ A) (hBb : 0 ≤ Bb) (hE : 0 < E)
    (_hk2r : 0 < k2r) (_heT : 0 ≤ eT) (heT' : eT ≤ 1 / k2r) (_heg : 0 ≤ eg) (heg' : eg ≤ 1 / k2r)
    (hkey : A / k2r + Bb / k2r < c4) :
    eT * (A * E) < c4 * E - Bb * (E * eg) := by
  have s1 : eT * (A * E) ≤ A / k2r * E := by
    have := mul_le_mul_of_nonneg_right heT' (by positivity : 0 ≤ A * E)
    calc _ ≤ 1 / k2r * (A * E) := this
      _ = _ := by ring
  have s2 : Bb * (E * eg) ≤ Bb / k2r * E := by
    have := mul_le_mul_of_nonneg_left heg' (by positivity : 0 ≤ Bb * E)
    calc _ = Bb * E * eg := by ring
      _ ≤ Bb * E * (1 / k2r) := this
      _ = _ := by ring
  have s3 := mul_lt_mul_of_pos_right hkey hE
  nlinarith

/-- The size arithmetic of one cell. -/
theorem size_num (jJ tJ wa wq E eT k1 F : ℝ) (hjJ0 : 0 ≤ jJ) (hjJ : jJ ≤ tJ) (hwa : 0 ≤ wa)
    (hwq : 0 ≤ wq) (hE : 0 < E) (heT : 0 ≤ eT) (heT1 : eT ≤ 1) (hk1 : tJ * (wa + wq) < k1)
    (hF : E * k1 ≤ F) : jJ * (wa * E + eT * (wq * E)) < F := by
  have h1 : wa * E + eT * (wq * E) ≤ (wa + wq) * E := by nlinarith [mul_nonneg hwq hE.le]
  have h2 : jJ * (wa * E + eT * (wq * E)) ≤ tJ * ((wa + wq) * E) :=
    mul_le_mul hjJ h1 (by positivity) (by linarith)
  nlinarith

/-- Raw-scale version of a polynomial leader bound (`X' ≥ X/4`, `U ≥ T`). -/
theorem lead_lower_gen (G : Terms) (X' U X T : ℝ) (hX : 0 < X) (hX' : X/4 ≤ X') (hT : 0 < T)
    (hUT : T ≤ U) (lead : ℤ × ℕ × ℕ)
    (hg : |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval G X' U|) :
    (|(lead.1:ℝ)| / 4^lead.2.1) *
      Real.exp (lead.2.1 * Real.log X + lead.2.2 * Real.log T) ≤ |sval G X' U| := by
  have e : Real.exp (lead.2.1 * Real.log X + lead.2.2 * Real.log T) =
      X^lead.2.1 * T^lead.2.2 := by
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  rw [e]
  have hX'0 : 0 < X' := by linarith [div_pos hX (by norm_num : (0:ℝ) < 4)]
  calc |(lead.1:ℝ)| / 4^lead.2.1 * (X^lead.2.1 * T^lead.2.2)
      = |(lead.1:ℝ)| * (X/4)^lead.2.1 * T^lead.2.2 := by rw [div_pow]; ring
    _ ≤ |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 := by gcongr
    _ ≤ _ := hg

/-- **One cell, localized good group** (2026-11-23).  As `cell_sound_gen`, but the good-group lower
bound is needed only on the instance box `X/4 ≤ X' ≤ X`, `T ≤ U ≤ 5T` (what `inst_facts` produces),
so a resonant `(s, ρ)` band, where the face is bounded below only on a band of `X'^q / U^p`, can
supply it.  The good group is selected by `p`; its lower bound
`|c_lead| X'^a U^b ≤ |Σ_good|` is a hypothesis (`good_lower` gives it for a one-sign group, see
`cell_sound`).  All the integer data checks (homogeneity, `e ≤ 1`, leader domination, bad
gap `gn/gd`, adic gap `an/ad` for each Pareto point, the Pareto cover of `expandForm f`, and the
bit-count margins `k1`, `k2` against `τ`) together with the real instance (`B² = 18T² + j² − X`,
`T = 2^t ≥ 2^τ`, `2^h ∣ B − j`, the region `(2d+1) log H ≥ d log X + log T` and the cell) are
contradictory. -/
theorem cell_sound_loc (f : Form) (J d : ℕ) (c : CellData) (p : ℤ × ℕ × ℕ → Bool)
    (lead : ℤ × ℕ × ℕ)
    (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : ∀ t ∈ f, 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 = J) (he : ∀ t ∈ f, t.2.2.1 ≤ 1)
    (hq : 0 < c.ql) (hQ : 0 < c.qr) (hpr : c.pr ≤ c.qr)
    (hdom : ∀ t ∈ projRaw f, domOK c lead.2.1 lead.2.2 t = true)
    (hbad : ∀ t ∈ projRaw f, p t = true ∨ badOK c lead.2.1 lead.2.2 gn gd t = true)
    (hadic : ∀ q ∈ P, adicOK c d lead.2.1 lead.2.2 an ad q = true) (_hP : P ≠ [])
    (hfloor : DyadicFloor f P) (hgd : 0 < gd) (had : 0 < ad) (hτ : 0 < τ)
    (hk1 : 2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1) (hk1τ : k1 * ad ≤ τ * an)
    (hk2 : (wabs (projQ f) + wabs ((projRaw f).filter fun t => !p t)) * 4^lead.2.1
      < lead.1.natAbs * 2^k2) (hk2τ : k2 * gd ≤ τ * gn) (hk2τ' : k2 ≤ τ)
    (j X B T : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hX1 : 1 ≤ X) (hB0 : 0 ≤ B)
    (hBsq : B^2 = 18*T^2 + j^2 - X) (t h : ℕ) (hT : T = 2^t) (U0 : ℤ) (hu : B - j = 2^h * U0)
    (hr : (d:ℝ) * Real.log X + Real.log T ≤ (2*d+1) * (h * Real.log 2))
    (hcl : (c.pl:ℝ) * Real.log T ≤ c.ql * Real.log X)
    (hcr : (c.qr:ℝ) * Real.log X ≤ c.pr * Real.log T) (ht : τ ≤ t)
    (hgoodloc : ∀ X' U : ℝ, 0 < X' → 0 < U → (X:ℝ)/4 ≤ X' → X' ≤ X → (T:ℝ) ≤ U → U ≤ 5*T →
      |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval ((projRaw f).filter p) X' U|) : False := by
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log X := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Real.log T := ⟨_, rfl⟩
  rw [← hx, ← hℓdef] at hr hcl hcr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTr : (T:ℝ) = 2^t := by rw [hT]; push_cast; ring
  have hℓ : ℓ = t * Real.log 2 := by rw [hℓdef, hTr, Real.log_pow]
  have htpos : (0:ℝ) < t := by exact_mod_cast (lt_of_lt_of_le hτ ht)
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hT1 : (1:ℝ) ≤ T := by rw [hTr]; exact one_le_pow₀ (by norm_num)
  have hT0 : (0:ℝ) < T := by linarith
  have hX1r : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0:ℝ) < X := by linarith
  have hxℓ : x ≤ ℓ := by
    have hQr : (0:ℝ) < c.qr := by exact_mod_cast hQ
    have hprr : (c.pr:ℝ) ≤ c.qr := by exact_mod_cast hpr
    have : (c.qr:ℝ) * x ≤ c.qr * ℓ := hcr.trans (mul_le_mul_of_nonneg_right hprr hℓ0.le)
    exact le_of_mul_le_mul_left this hQr
  have hXT : (X:ℝ) ≤ T := by
    rw [hx, hℓdef] at hxℓ; exact (Real.log_le_log_iff hX0 hT0).mp hxℓ
  -- the real instance
  obtain ⟨X', U, W, hXe, hYe, hBe, hsq, hU0, hW0, hX'0, hX'X, hX'4, hUT5, hTU⟩ :=
    inst_facts j X B T hj1 hj2 hX1 hB0 hBsq hT1
  have hj0 : (0:ℝ) < j := by linarith [show (1:ℝ) ≤ j by exact_mod_cast hj1]
  have hj2r : (j:ℝ) ≤ 2 := by exact_mod_cast hj2
  -- sizes on the raw scale
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = lead.2.1 * x + lead.2.2 * ℓ := ⟨_, rfl⟩
  have hsz : ∀ t ∈ projRaw f, (t.2.1:ℝ) * Real.log X + t.2.2 * Real.log T ≤ Λ := by
    intro t ht; rw [← hx, ← hℓdef, hΛ]
    exact dom_real c hq hQ _ _ t (hdom t ht) x ℓ hℓ0 hcl hcr
  have hall := weighted_upper (projRaw f) X' U X T Λ hX'0 hX'X hU0 hUT5 hsz
  have hQb := weighted_upper (projQ f) X' U X T Λ hX'0 hX'X hU0 hUT5
    (fun t ht => hsz t (projQ_sub f t ht))
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (gn / gd : ℝ) := ⟨_, rfl⟩
  have hBd := weighted_upper ((projRaw f).filter fun t => !p t) X' U X T (Λ - g * ℓ)
    hX'0 hX'X hU0 hUT5 (by
      intro t ht
      obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
      have hb : badOK c lead.2.1 lead.2.2 gn gd t = true := by
        rcases hbad t ht1 with h1 | h1
        · simp [h1] at ht2
        · exact h1
      rw [← hx, ← hℓdef, hΛ, hg]
      exact bad_real c hq hQ _ _ gn gd hgd t hb x ℓ hℓ0 hcl hcr)
  have hG := lead_lower_gen ((projRaw f).filter p) X' U X T hX0 hX'4 hT0 hTU lead
    (hgoodloc X' U hX'0 hU0 hX'4 hX'X hTU hUT5)
  rw [← hx, ← hℓdef, ← hΛ] at hG
  have hlo := split_filter_lower (projRaw f) p X' U _ _ hG hBd
  -- dyadic floor
  obtain ⟨q, hqP, hdq⟩ := hfloor h t U0 9 j
  have hev : (expandForm f).eval (2^h * U0) (2^(2*t+1) * 9) j = f.eval X (18*T^2) B j := by
    rw [← hu, eval_expandForm]
    have e1 : (2:ℤ)^(2*t+1) * 9 = 18*T^2 := by rw [hT, pow_succ, pow_mul']; ring
    have e2 : 18*T^2 - 2*j*(B - j) - (B - j)^2 = X := by linear_combination -hBsq
    rw [e1, e2, show j + (B - j) = B by ring]
  rw [hev] at hdq
  obtain ⟨gA, hgA⟩ : ∃ gA : ℝ, gA = (an / ad : ℝ) := ⟨_, rfl⟩
  have hF : Λ + gA * ℓ ≤ ((h*q.1 + (2*t+1)*q.2 : ℕ) : ℝ) * Real.log 2 := by
    have := adic_real c hq hQ d lead.2.1 lead.2.2 an ad had q (hadic q hqP) x ℓ (h * Real.log 2)
      hℓ0 hcl hcr hr
    rw [hΛ, hgA]; push_cast
    have : (q.1:ℝ) * (h * Real.log 2) + 2 * q.2 * ℓ ≤
        ((h:ℝ) * q.1 + (2 * t + 1) * q.2) * Real.log 2 := by
      rw [hℓ]; nlinarith [hlog2, (by positivity : (0:ℝ) ≤ q.2)]
    linarith
  -- numerics
  have h2F : Real.exp Λ * 2^k1 ≤ (2:ℝ)^(h*q.1 + (2*t+1)*q.2) := by
    rw [two_pow_exp (h*q.1 + (2*t+1)*q.2)]
    have hb := exp_bits an ad k1 t had (hk1τ.trans (Nat.mul_le_mul_right _ ht))
    rw [← hgA, ← hℓ] at hb
    calc Real.exp Λ * 2^k1 ≤ Real.exp Λ * Real.exp (gA * ℓ) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos Λ).le
      _ = Real.exp (Λ + gA * ℓ) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hF
  have hk2r : Real.exp (-(g * ℓ)) ≤ 1 / 2^k2 := by
    have hb := exp_bits gn gd k2 t hgd (hk2τ.trans (Nat.mul_le_mul_right _ ht))
    rw [← hg, ← hℓ] at hb
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hb
  have hTk2 : 1 / (T:ℝ) ≤ 1 / 2^k2 := by
    rw [hTr]; apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hk2τ'.trans ht)
  have hEΛ : 0 < Real.exp Λ := Real.exp_pos Λ
  have hproj : |1 - X'| / U^2 ≤ 1 / (T:ℝ) := by
    have h1 : |1 - X'| ≤ T := by rw [abs_le]; constructor <;> linarith
    have h2 : (T:ℝ)^2 ≤ U^2 := pow_le_pow_left₀ hT0.le hTU 2
    calc |1 - X'| / U^2 ≤ (T:ℝ) / (T:ℝ)^2 := by
          apply div_le_div₀ hT0.le h1 (by positivity) h2
      _ = 1 / (T:ℝ) := by field_simp
  refine cell_core f J hhom he X (18*T^2) B j X' U W (by exact_mod_cast hj0) hU0 hW0 hXe hYe hBe
    hsq _ _ _ (1 / (T:ℝ)) (by positivity) hlo hall hQb hproj ?_ _ hdq ?_
  · -- margin
    have hk2c : ((wabs (projQ f) : ℝ) + wabs ((projRaw f).filter fun t => !p t)) *
        4^lead.2.1 < |(lead.1:ℝ)| * 2^k2 := by
      have : |(lead.1:ℝ)| = (lead.1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]; exact_mod_cast hk2
    have e : Real.exp (Λ - g * ℓ) = Real.exp Λ * Real.exp (-(g * ℓ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have h4 : (0:ℝ) < 4^lead.2.1 := by positivity
    have h2k : (0:ℝ) < 2^k2 := by positivity
    have key : (wabs (projQ f) : ℝ) / 2^k2 + (wabs ((projRaw f).filter fun t => !p t) : ℝ) / 2^k2
        < |(lead.1:ℝ)| / 4^lead.2.1 := by
      rw [← add_div, div_lt_div_iff₀ h2k h4]; linarith
    have := margin_num _ _ _ (Real.exp Λ) (1 / (T:ℝ)) (Real.exp (-(g * ℓ))) _ (by positivity)
      (by positivity) hEΛ h2k (by positivity) hTk2 (Real.exp_pos _).le hk2r key
    linarith
  · -- size
    have hk1c : (2:ℝ)^J * ((wabs (projRaw f) : ℝ) + wabs (projQ f)) < 2^k1 := by
      exact_mod_cast hk1
    have hinv : 1 / (T:ℝ) ≤ 1 := by rw [div_le_one hT0]; exact hT1
    have hjJ0 : (0:ℝ) ≤ (j:ℝ)^J := pow_nonneg hj0.le J
    have hwa : (0:ℝ) ≤ (wabs (projRaw f) : ℝ) := Nat.cast_nonneg _
    have hwq : (0:ℝ) ≤ (wabs (projQ f) : ℝ) := Nat.cast_nonneg _
    have heT : (0:ℝ) ≤ 1 / (T:ℝ) := by positivity
    exact size_num ((j:ℝ)^J) ((2:ℝ)^J) (wabs (projRaw f) : ℝ) (wabs (projQ f) : ℝ) (Real.exp Λ)
      (1 / (T:ℝ)) ((2:ℝ)^k1) ((2:ℝ)^(h*q.1 + (2*t+1)*q.2)) hjJ0 (pow_le_pow_left₀ hj0.le hj2r J)
      hwa hwq hEΛ heT hinv hk1c h2F

/-- **One cell, general good group.**  The good group is selected by `p`; its lower bound
`|c_lead| X'^a U^b ≤ |Σ_good|` is a hypothesis (`good_lower` gives it for a one-sign group, see
`cell_sound`).  All the integer data checks (homogeneity, `e ≤ 1`, leader domination, bad
gap `gn/gd`, adic gap `an/ad` for each Pareto point, the Pareto cover of `expandForm f`, and the
bit-count margins `k1`, `k2` against `τ`) together with the real instance (`B² = 18T² + j² − X`,
`T = 2^t ≥ 2^τ`, `2^h ∣ B − j`, the region `(2d+1) log H ≥ d log X + log T` and the cell) are
contradictory. -/
theorem cell_sound_gen (f : Form) (J d : ℕ) (c : CellData) (p : ℤ × ℕ × ℕ → Bool)
    (lead : ℤ × ℕ × ℕ)
    (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : ∀ t ∈ f, 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 = J) (he : ∀ t ∈ f, t.2.2.1 ≤ 1)
    (hq : 0 < c.ql) (hQ : 0 < c.qr) (hpr : c.pr ≤ c.qr)
    (hgoodpoly : ∀ X' U : ℝ, 0 < X' → 0 < U →
      |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval ((projRaw f).filter p) X' U|)
    (hdom : ∀ t ∈ projRaw f, domOK c lead.2.1 lead.2.2 t = true)
    (hbad : ∀ t ∈ projRaw f, p t = true ∨ badOK c lead.2.1 lead.2.2 gn gd t = true)
    (hadic : ∀ q ∈ P, adicOK c d lead.2.1 lead.2.2 an ad q = true) (_hP : P ≠ [])
    (hfloor : DyadicFloor f P) (hgd : 0 < gd) (had : 0 < ad) (hτ : 0 < τ)
    (hk1 : 2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1) (hk1τ : k1 * ad ≤ τ * an)
    (hk2 : (wabs (projQ f) + wabs ((projRaw f).filter fun t => !p t)) * 4^lead.2.1
      < lead.1.natAbs * 2^k2) (hk2τ : k2 * gd ≤ τ * gn) (hk2τ' : k2 ≤ τ)
    (j X B T : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hX1 : 1 ≤ X) (hB0 : 0 ≤ B)
    (hBsq : B^2 = 18*T^2 + j^2 - X) (t h : ℕ) (hT : T = 2^t) (U0 : ℤ) (hu : B - j = 2^h * U0)
    (hr : (d:ℝ) * Real.log X + Real.log T ≤ (2*d+1) * (h * Real.log 2))
    (hcl : (c.pl:ℝ) * Real.log T ≤ c.ql * Real.log X)
    (hcr : (c.qr:ℝ) * Real.log X ≤ c.pr * Real.log T) (ht : τ ≤ t) : False := by
  exact cell_sound_loc f J d c p lead P gn gd an ad τ k1 k2 hhom he hq hQ hpr hdom hbad hadic _hP
    hfloor hgd had hτ hk1 hk1τ hk2 hk2τ hk2τ' j X B T hj1 hj2 hX1 hB0 hBsq t h hT U0 hu hr hcl hcr ht
    (fun X' U h0 h1 _ _ _ _ => hgoodpoly X' U h0 h1)

/-- **One cell.**  `cell_sound_gen` with the leader's sign as the good group.  All the integer
data checks and the real instance (see `CellRegion`) are contradictory. -/
theorem cell_sound (f : Form) (J d : ℕ) (c : CellData) (σ : ℤ) (lead : ℤ × ℕ × ℕ)
    (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : ∀ t ∈ f, 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 = J) (he : ∀ t ∈ f, t.2.2.1 ≤ 1)
    (hq : 0 < c.ql) (hQ : 0 < c.qr) (hpr : c.pr ≤ c.qr)
    (hσ : σ = 1 ∨ σ = -1) (hl : lead ∈ projRaw f) (hlσ : 0 ≤ σ * lead.1)
    (hdom : ∀ t ∈ projRaw f, domOK c lead.2.1 lead.2.2 t = true)
    (hbad : ∀ t ∈ projRaw f, goodP σ t = true ∨ badOK c lead.2.1 lead.2.2 gn gd t = true)
    (hadic : ∀ q ∈ P, adicOK c d lead.2.1 lead.2.2 an ad q = true) (hP : P ≠ [])
    (hcov : coverOK f P = true) (hgd : 0 < gd) (had : 0 < ad) (hτ : 0 < τ)
    (hk1 : 2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1) (hk1τ : k1 * ad ≤ τ * an)
    (hk2 : (wabs (projQ f) + wabs ((projRaw f).filter fun t => !goodP σ t)) * 4^lead.2.1
      < lead.1.natAbs * 2^k2) (hk2τ : k2 * gd ≤ τ * gn) (hk2τ' : k2 ≤ τ)
    (j X B T : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hX1 : 1 ≤ X) (hB0 : 0 ≤ B)
    (hBsq : B^2 = 18*T^2 + j^2 - X) (t h : ℕ) (hT : T = 2^t) (U0 : ℤ) (hu : B - j = 2^h * U0)
    (hr : (d:ℝ) * Real.log X + Real.log T ≤ (2*d+1) * (h * Real.log 2))
    (hcl : (c.pl:ℝ) * Real.log T ≤ c.ql * Real.log X)
    (hcr : (c.qr:ℝ) * Real.log X ≤ c.pr * Real.log T) (ht : τ ≤ t) : False :=
  cell_sound_gen f J d c (goodP σ) lead P gn gd an ad τ k1 k2 hhom he hq hQ hpr
    (fun X' U hX' hU => good_lower _ σ hσ X' U hX' hU
      (by intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this)
      lead (List.mem_filter.mpr ⟨hl, by simpa [goodP] using hlσ⟩))
    hdom hbad hadic hP (fun h t U0 V0 j => dyadic_floor f P hP hcov h t U0 V0 j) hgd had hτ hk1 hk1τ hk2 hk2τ hk2τ' j X B T hj1 hj2 hX1 hB0 hBsq t h hT
    U0 hu hr hcl hcr ht

/-- The real instance of one cell: `B² = 18T² + j² − X`, `T = 2^t ≥ 2^τ`, `2^h ∣ B − j`, the
region `(2d+1) log H ≥ d log X + log T` (`H = 2^h`), and the cell in `s = log X / log T`. -/
def CellRegion (d : ℕ) (c : CellData) (τ : ℕ) (j X B T : ℤ) (t h : ℕ) (U0 : ℤ) : Prop :=
  1 ≤ j ∧ j ≤ 2 ∧ 1 ≤ X ∧ 0 ≤ B ∧ B^2 = 18*T^2 + j^2 - X ∧ T = 2^t ∧ B - j = 2^h * U0 ∧
    (d:ℝ) * Real.log X + Real.log T ≤ (2*d+1) * (h * Real.log 2) ∧
    (c.pl:ℝ) * Real.log T ≤ c.ql * Real.log X ∧ (c.qr:ℝ) * Real.log X ≤ c.pr * Real.log T ∧ τ ≤ t

/-- `cell_sound` with the data checks as Booleans (for `decide +kernel`) and the real instance
packaged as `CellRegion`. -/
theorem cell_of_region (f : Form) (J d : ℕ) (c : CellData) (σ : ℤ) (lead : ℤ × ℕ × ℕ)
    (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : f.all (fun t => 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 == J) = true)
    (he : f.all (fun t => decide (t.2.2.1 ≤ 1)) = true)
    (hcd : decide (0 < c.ql ∧ 0 < c.qr ∧ c.pr ≤ c.qr) = true)
    (hσ : decide (σ = 1 ∨ σ = -1) = true) (hl : (projRaw f).contains lead = true)
    (hlσ : decide (0 ≤ σ * lead.1) = true)
    (hdom : (projRaw f).all (domOK c lead.2.1 lead.2.2) = true)
    (hbad : (projRaw f).all (fun t => goodP σ t || badOK c lead.2.1 lead.2.2 gn gd t) = true)
    (hadic : P.all (adicOK c d lead.2.1 lead.2.2 an ad) = true) (hP : P.isEmpty = false)
    (hcov : coverOK f P = true)
    (hnum : decide (0 < gd ∧ 0 < ad ∧ 0 < τ ∧
      2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1 ∧ k1 * ad ≤ τ * an ∧
      (wabs (projQ f) + wabs ((projRaw f).filter fun t => !goodP σ t)) * 4^lead.2.1
        < lead.1.natAbs * 2^k2 ∧ k2 * gd ≤ τ * gn ∧ k2 ≤ τ) = true)
    (j X B T : ℤ) (t h : ℕ) (U0 : ℤ) (hR : CellRegion d c τ j X B T t h U0) : False := by
  obtain ⟨hj1, hj2, hX1, hB0, hBsq, hT, hu, hr, hcl, hcr, ht⟩ := hR
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem, List.isEmpty_eq_false_iff] at hhom he hcd hσ hl hlσ hdom hbad hadic hP hnum
  obtain ⟨hq, hQ, hpr⟩ := hcd
  obtain ⟨hgd, had, hτ, hk1, hk1τ, hk2, hk2τ, hk2τ'⟩ := hnum
  exact cell_sound f J d c σ lead P gn gd an ad τ k1 k2 hhom he hq hQ hpr hσ hl hlσ hdom hbad
    hadic hP hcov hgd had hτ hk1 hk1τ hk2 hk2τ hk2τ' j X B T hj1 hj2 hX1 hB0 hBsq t h hT U0 hu
    hr hcl hcr ht

/-- `cell_of_region` with a general good group `p` and its polynomial lower bound. -/
theorem cell_of_region_gen (f : Form) (J d : ℕ) (c : CellData) (p : ℤ × ℕ × ℕ → Bool)
    (lead : ℤ × ℕ × ℕ) (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : f.all (fun t => 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 == J) = true)
    (he : f.all (fun t => decide (t.2.2.1 ≤ 1)) = true)
    (hcd : decide (0 < c.ql ∧ 0 < c.qr ∧ c.pr ≤ c.qr) = true)
    (hgoodpoly : ∀ X' U : ℝ, 0 < X' → 0 < U →
      |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval ((projRaw f).filter p) X' U|)
    (hdom : (projRaw f).all (domOK c lead.2.1 lead.2.2) = true)
    (hbad : (projRaw f).all (fun t => p t || badOK c lead.2.1 lead.2.2 gn gd t) = true)
    (hadic : P.all (adicOK c d lead.2.1 lead.2.2 an ad) = true) (hP : P.isEmpty = false)
    (hcov : coverOK f P = true)
    (hnum : decide (0 < gd ∧ 0 < ad ∧ 0 < τ ∧
      2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1 ∧ k1 * ad ≤ τ * an ∧
      (wabs (projQ f) + wabs ((projRaw f).filter fun t => !p t)) * 4^lead.2.1
        < lead.1.natAbs * 2^k2 ∧ k2 * gd ≤ τ * gn ∧ k2 ≤ τ) = true)
    (j X B T : ℤ) (t h : ℕ) (U0 : ℤ) (hR : CellRegion d c τ j X B T t h U0) : False := by
  obtain ⟨hj1, hj2, hX1, hB0, hBsq, hT, hu, hr, hcl, hcr, ht⟩ := hR
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_eq_false_iff] at hhom he hcd hdom hbad hadic hP hnum
  obtain ⟨hq, hQ, hpr⟩ := hcd
  obtain ⟨hgd, had, hτ, hk1, hk1τ, hk2, hk2τ, hk2τ'⟩ := hnum
  exact cell_sound_gen f J d c p lead P gn gd an ad τ k1 k2 hhom he hq hQ hpr hgoodpoly hdom hbad
    hadic hP (fun h t U0 V0 j => dyadic_floor f P hP hcov h t U0 V0 j) hgd had hτ hk1 hk1τ hk2 hk2τ hk2τ' j X B T hj1 hj2 hX1 hB0 hBsq t h hT U0 hu
    hr hcl hcr ht

/-- `cell_of_region_gen` with an abstract dyadic floor (e.g. `dyadicFloor_of_coverC`). -/
theorem cell_of_region_genF (f : Form) (J d : ℕ) (c : CellData) (p : ℤ × ℕ × ℕ → Bool)
    (lead : ℤ × ℕ × ℕ) (P : List (ℕ × ℕ)) (gn gd an ad τ k1 k2 : ℕ)
    (hhom : f.all (fun t => 2*t.1 + 2*t.2.1 + t.2.2.1 + t.2.2.2.1 == J) = true)
    (he : f.all (fun t => decide (t.2.2.1 ≤ 1)) = true)
    (hcd : decide (0 < c.ql ∧ 0 < c.qr ∧ c.pr ≤ c.qr) = true)
    (hgoodpoly : ∀ X' U : ℝ, 0 < X' → 0 < U →
      |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval ((projRaw f).filter p) X' U|)
    (hdom : (projRaw f).all (domOK c lead.2.1 lead.2.2) = true)
    (hbad : (projRaw f).all (fun t => p t || badOK c lead.2.1 lead.2.2 gn gd t) = true)
    (hadic : P.all (adicOK c d lead.2.1 lead.2.2 an ad) = true) (hP : P.isEmpty = false)
    (hfloor : DyadicFloor f P)
    (hnum : decide (0 < gd ∧ 0 < ad ∧ 0 < τ ∧
      2^J * (wabs (projRaw f) + wabs (projQ f)) < 2^k1 ∧ k1 * ad ≤ τ * an ∧
      (wabs (projQ f) + wabs ((projRaw f).filter fun t => !p t)) * 4^lead.2.1
        < lead.1.natAbs * 2^k2 ∧ k2 * gd ≤ τ * gn ∧ k2 ≤ τ) = true)
    (j X B T : ℤ) (t h : ℕ) (U0 : ℤ) (hR : CellRegion d c τ j X B T t h U0) : False := by
  obtain ⟨hj1, hj2, hX1, hB0, hBsq, hT, hu, hr, hcl, hcr, ht⟩ := hR
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_eq_false_iff] at hhom he hcd hdom hbad hadic hP hnum
  obtain ⟨hq, hQ, hpr⟩ := hcd
  obtain ⟨hgd, had, hτ, hk1, hk1τ, hk2, hk2τ, hk2τ'⟩ := hnum
  exact cell_sound_gen f J d c p lead P gn gd an ad τ k1 k2 hhom he hq hQ hpr hgoodpoly hdom hbad
    hadic hP hfloor hgd had hτ hk1 hk1τ hk2 hk2τ hk2τ' j X B T hj1 hj2 hX1 hB0 hBsq t h hT U0 hu
    hr hcl hcr ht

/-- The one-sign good group's polynomial lower bound, from Boolean data. -/
theorem good_std (ts : Terms) (σ : ℤ) (lead : ℤ × ℕ × ℕ) (hσ : decide (σ = 1 ∨ σ = -1) = true)
    (hl : ts.contains lead = true) (hlσ : decide (0 ≤ σ * lead.1) = true) (X' U : ℝ)
    (hX : 0 < X') (hU : 0 < U) :
    |(lead.1:ℝ)| * X'^lead.2.1 * U^lead.2.2 ≤ |sval (ts.filter (goodP σ)) X' U| := by
  simp only [decide_eq_true_eq, List.contains_iff_mem] at hσ hl hlσ
  exact good_lower _ σ hσ X' U hX hU
    (by intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this)
    lead (List.mem_filter.mpr ⟨hl, by simpa [goodP] using hlσ⟩)

/-- A one-sign list dominates any sublist: `σ · Σ_S ≤ σ · Σ_G`. -/
theorem sign_sublist (G S : Terms) (σ : ℤ) (X U : ℝ) (hX : 0 < X) (hU : 0 < U)
    (hsign : ∀ t ∈ G, 0 ≤ σ * t.1) (hS : S.Sublist G) :
    (σ:ℝ) * sval S X U ≤ (σ:ℝ) * sval G X U := by
  induction hS with
  | slnil => simp [sval]
  | cons t _ ih =>
    rw [sval_cons, mul_add]
    have h1 := ih (fun s hs => hsign s (List.mem_cons_of_mem _ hs))
    have ht : 0 ≤ (σ:ℝ) * tval t X U := by
      unfold tval
      have : (0:ℝ) ≤ σ * t.1 := by exact_mod_cast hsign t List.mem_cons_self
      have := mul_nonneg this (by positivity : (0:ℝ) ≤ X^t.2.1 * U^t.2.2)
      linarith [show (σ:ℝ) * (t.1 * X^t.2.1 * U^t.2.2) = σ * t.1 * (X^t.2.1 * U^t.2.2) by ring]
    linarith
  | cons_cons t _ ih =>
    rw [sval_cons, sval_cons, mul_add, mul_add]
    have := ih (fun s hs => hsign s (List.mem_cons_of_mem _ hs))
    linarith

/-- A mixed-sign middle term is absorbed by its two neighbours when the exponents are
balanced and `e² ≤ 4ab`. -/
theorem absorb_middle {a b e p q m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hcoeff : e^2 ≤ 4*a*b) (hmid : m^2 = p*q) :
    e*m ≤ a*p+b*q := by
  have cmp := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg m)
  rw [hmid] at cmp
  by_contra! larger
  have pos := mul_pos (sub_pos.mpr larger) (show 0 < e*m+(a*p+b*q) by
    linarith [mul_nonneg ha hp, mul_nonneg hb hq])
  have sq : (e*m)^2 ≤ (a*p+b*q)^2 := by
    rw [mul_pow,hmid]
    nlinarith only [cmp,sq_nonneg (a*p-b*q)]
  nlinarith only [pos,sq]

/-- **Good group with one absorbed triple.**  The good group is the leader-sign terms plus one
middle term `m`; `S` is a sublist of the leader-sign terms that is a permutation of
`[lead, g1, g2]`, the exponents of `g1, g2` average to those of `m`, and `c_m² ≤ 4 c_1 c_2`.
Then `|Σ_good| ≥ |c_lead| X^a U^b`. -/
theorem triple_lower (ts : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (p : ℤ × ℕ × ℕ → Bool)
    (lead g1 m g2 : ℤ × ℕ × ℕ) (S : Terms)
    (hf1 : (ts.filter p).filter (goodP σ) = ts.filter (goodP σ))
    (hf2 : (ts.filter p).filter (fun t => !goodP σ t) = [m])
    (hS : S.Sublist (ts.filter (goodP σ))) (hperm : S.Perm [lead, g1, g2])
    (hexp : g1.2.1 + g2.2.1 = 2 * m.2.1 ∧ g1.2.2 + g2.2.2 = 2 * m.2.2)
    (hcoef : m.1^2 ≤ 4 * g1.1 * g2.1)
    (X U : ℝ) (hX : 0 < X) (hU : 0 < U) :
    |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2 ≤ |sval (ts.filter p) X U| := by
  have hsplit := sval_filter (ts.filter p) (goodP σ) X U
  rw [hf1, hf2] at hsplit
  have hsignG : ∀ t ∈ ts.filter (goodP σ), 0 ≤ σ * t.1 := by
    intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this
  have hsub := sign_sublist _ _ σ X U hX hU hsignG hS
  have hSeq : sval S X U = tval lead X U + tval g1 X U + tval g2 X U := by
    have : sval S X U = sval [lead, g1, g2] X U := by
      unfold sval; exact (hperm.map _).sum_eq
    rw [this]; simp [sval]; ring
  have hmem : ∀ t ∈ [lead, g1, g2], 0 ≤ σ * t.1 := fun t ht => hsignG t (hS.subset (hperm.symm.subset ht))
  have hl := hmem lead (by simp)
  have h1 := hmem g1 (by simp)
  have h2 := hmem g2 (by simp)
  have hσ2 : (σ:ℝ)^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the absorbed triple is sign-definite
  have htrip : 0 ≤ (σ:ℝ) * (tval g1 X U + tval m X U + tval g2 X U) := by
    unfold tval
    have hab := absorb_middle (a := (σ:ℝ) * g1.1) (b := (σ:ℝ) * g2.1) (e := -((σ:ℝ) * m.1))
      (p := X^g1.2.1 * U^g1.2.2) (q := X^g2.2.1 * U^g2.2.2) (m := X^m.2.1 * U^m.2.2)
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by positivity) (by positivity)
      (by
        have : ((m.1:ℝ))^2 ≤ 4 * g1.1 * g2.1 := by exact_mod_cast hcoef
        calc (-((σ:ℝ) * m.1))^2 = (σ:ℝ)^2 * (m.1:ℝ)^2 := by ring
          _ = (m.1:ℝ)^2 := by rw [hσ2, one_mul]
          _ ≤ 4 * g1.1 * g2.1 := this
          _ = 4 * ((σ:ℝ) * g1.1) * ((σ:ℝ) * g2.1) := by
            rw [show 4 * ((σ:ℝ) * g1.1) * ((σ:ℝ) * g2.1) = (σ:ℝ)^2 * (4 * g1.1 * g2.1) by ring,
              hσ2, one_mul])
      (by
        have e1 : m.2.1 * 2 = g1.2.1 + g2.2.1 := by omega
        have e2 : m.2.2 * 2 = g1.2.2 + g2.2.2 := by omega
        rw [mul_pow, ← pow_mul, ← pow_mul, e1, e2, pow_add, pow_add]; ring)
    nlinarith [hab]
  have hlead : (σ:ℝ) * tval lead X U = |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2 := by
    unfold tval
    have : |(lead.1:ℝ)| = (σ:ℝ) * lead.1 := by
      rcases hσ with rfl | rfl
      · simp only [Int.cast_one, one_mul]; exact abs_of_nonneg (by exact_mod_cast (by simpa using hl))
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
        exact abs_of_nonpos (by have : (0:ℤ) ≤ -lead.1 := by simpa using hl
                                have : (lead.1:ℝ) ≤ 0 := by exact_mod_cast (by omega : lead.1 ≤ 0)
                                exact this)
    rw [this]; ring
  have hmval : sval [m] X U = tval m X U := by simp [sval]
  have hσabs : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  calc |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2
      ≤ (σ:ℝ) * sval (ts.filter p) X U := by
        rw [hsplit, mul_add, hmval]; rw [hSeq] at hsub; nlinarith [htrip, hsub, hlead]
    _ ≤ |(σ:ℝ) * sval (ts.filter p) X U| := le_abs_self _
    _ = _ := by rw [abs_mul, hσabs, one_mul]

end NormalNumbers.SqrtTwoRoutes.PairCert
