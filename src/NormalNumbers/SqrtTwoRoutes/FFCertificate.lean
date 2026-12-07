/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FieldSpecialization

/-!
# Kernel-checkable first-minimum certificates for the function-field lattice

Read `FieldSpecialization.lean`.  Generator `experiments/menu_upper/ff_lean_cert.py`, data in
`FFCertificate888.lean`.

A `Cert` is finite integer data: `Y = N X^J y(1/X)` (the walk's polynomial in `w = 1/X`), a basis
`(aᵢ, bᵢ, cᵢ)` of `ℚ[X]³` cleared to integers, row degrees `δᵢ`, a column choice `sel`, the
constant `D`, and a claimed minimum `μ`.  The row is `X^(2J) (aᵢ, bᵢ, cᵢ, N² X^T Fᵢ(y))` with
`Fᵢ = aᵢ Z² + bᵢ Z + cᵢ`, a genuine polynomial.  `Valid` (decidable, checked by `decide +kernel`):

* every row coordinate vanishes above degree `δᵢ + 2J` (the `Fᵢ(y)` column cancels to there);
* the leading vectors (degree `δᵢ + 2J` coefficients) have a nonzero `3 × 3` minor on `sel`,
  i.e. the basis is Mahler reduced;
* `det(aᵢ, bᵢ, cᵢ) = D`, a nonzero constant: the basis is unimodular up to `D`, so it spans the
  lattice of all `(a, b, c)` once denominators `1/D` are allowed;
* `N ≠ 0` and `μ ≤ δᵢ` for all `i`.

**`Cert.first_min`** (`Valid → FirstMin`): there are `κ > 0`, `X₁` such that at every integer
`X₀ ≥ X₁`, every nonzero integer form `F = v₀ Z² + v₁ Z + v₂` of height `H < κ X₀^μ` has
`κ X₀^μ ≤ N² X₀^T |F(y(X₀))|`.  Proof: the integer vector is `Σ rᵢ Bᵢ(X₀)` with `rᵢ` read off
the integer adjugate, so `D rᵢ ∈ ℤ` and some `|rᵢ| ≥ 1/|D|`; `specialization_lower` gives
`(κ₀/2)|rᵢ| X₀^(δᵢ+2J)` below the norm; the `(a, b, c)` coordinates are at most `H`, so the
bound lands on the `F(y)` coordinate.

**Dependencies.**  `y(X₀) = Y(X₀)/(N X₀^J)` is the polynomial in `2^(-I/4)` that
`exact_splice.py` fits to the walk value (exact on the tested `I`; equality for every `I` is
OPEN, item (4)).  `κ` exists but is not computed (OPEN: explicit `κ` per `T`).  `X₀ = 2^(I/4)`
is an integer when `4 ∣ I`.
-/

open Polynomial Finset
open scoped Matrix

namespace NormalNumbers.SqrtTwoRoutes.FFCertificate

/-- Integer polynomials as coefficient lists, lowest degree first. -/
abbrev IP := List ℤ

def padd : IP → IP → IP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def psmul (c : ℤ) (p : IP) : IP := p.map (c * ·)

def pmul : IP → IP → IP
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

def psub (p q : IP) : IP := padd p (psmul (-1) q)

def pshift (k : ℕ) (p : IP) : IP := List.replicate k 0 ++ p

/-- Evaluation at a real point (Horner). -/
def peval : IP → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * peval p x

/-- Evaluation at an integer point. -/
def pevalZ : IP → ℤ → ℤ
  | [], _ => 0
  | a :: p, x => a + x * pevalZ p x

@[simp] theorem peval_nil (x : ℝ) : peval [] x = 0 := rfl
@[simp] theorem peval_cons (a : ℤ) (p : IP) (x : ℝ) : peval (a :: p) x = a + x * peval p x := rfl

theorem peval_padd (p q : IP) (x : ℝ) : peval (padd p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp [padd, ih]; ring

theorem peval_psmul (c : ℤ) (p : IP) (x : ℝ) : peval (psmul c p) x = c * peval p x := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih => simp only [psmul, List.map_cons] at ih ⊢; simp [ih]; ring

theorem peval_pmul (p q : IP) (x : ℝ) : peval (pmul p q) x = peval p x * peval q x := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => simp [pmul, peval_padd, peval_psmul, ih]; ring

theorem peval_psub (p q : IP) (x : ℝ) : peval (psub p q) x = peval p x - peval q x := by
  simp [psub, peval_padd, peval_psmul]; ring

theorem peval_pshift (k : ℕ) (p : IP) (x : ℝ) : peval (pshift k p) x = x ^ k * peval p x := by
  induction k with
  | zero => simp [pshift]
  | succ k ih =>
    simp only [pshift, List.replicate_succ, List.cons_append] at ih ⊢
    simp [ih]; ring

theorem peval_intCast (p : IP) (n : ℤ) : peval p (n : ℝ) = (pevalZ p n : ℝ) := by
  induction p with
  | nil => simp [pevalZ]
  | cons a p ih => simp [pevalZ, ih]

/-- The polynomial with coefficient list `p`. -/
noncomputable def toPoly (p : IP) : ℝ[X] := ∑ j ∈ range p.length, C ((p.getD j 0 : ℤ) : ℝ) * X ^ j

theorem eval_toPoly (p : IP) (x : ℝ) : (toPoly p).eval x = peval p x := by
  induction p with
  | nil => simp [toPoly]
  | cons a p ih =>
    rw [toPoly, List.length_cons, sum_range_succ', eval_add, eval_finsetSum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, eval_mul, eval_C, eval_pow, eval_X,
      pow_zero, mul_one, peval_cons]
    rw [← ih, toPoly, eval_finsetSum, mul_sum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [add_comm]; congr 1
    refine sum_congr rfl fun j _ => ?_
    ring

theorem natDegree_toPoly (p : IP) {d : ℕ} (h : p.length ≤ d + 1) : (toPoly p).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.mp hj; omega

theorem coeff_toPoly (p : IP) (d : ℕ) : (toPoly p).coeff d = ((p.getD d 0 : ℤ) : ℝ) := by
  rw [toPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp

theorem getD_of_drop {p : IP} {d j : ℕ} (h : (p.drop (d + 1)).all (· == 0) = true) (hj : d < j) :
    p.getD j 0 = 0 := by
  by_cases hl : j < p.length
  · rw [List.getD_eq_getElem _ _ hl]
    have mem : p[j] ∈ p.drop (d + 1) := by
      rw [List.mem_iff_getElem]
      exact ⟨j - (d + 1), by simp; omega, by simp only [List.getElem_drop]; congr 1; omega⟩
    simpa using List.all_eq_true.mp h _ mem
  · exact List.getD_eq_default _ _ (by omega)

theorem natDegree_toPoly' (p : IP) {d : ℕ} (h : (p.drop (d + 1)).all (· == 0) = true) :
    (toPoly p).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases hj : j ≤ d
  · exact (natDegree_C_mul_X_pow_le _ _).trans hj
  · rw [getD_of_drop h (by omega)]; simp

/-- `3 × 3` determinant, in the order of `Matrix.det_fin_three`. -/
def det3 {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) : R :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
    A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

/-- The same determinant on coefficient lists. -/
def det3P (A : Fin 3 → Fin 3 → IP) : IP :=
  psub (padd (padd (psub (psub (pmul (pmul (A 0 0) (A 1 1)) (A 2 2))
    (pmul (pmul (A 0 0) (A 1 2)) (A 2 1))) (pmul (pmul (A 0 1) (A 1 0)) (A 2 2)))
    (pmul (pmul (A 0 1) (A 1 2)) (A 2 0))) (pmul (pmul (A 0 2) (A 1 0)) (A 2 1)))
    (pmul (pmul (A 0 2) (A 1 1)) (A 2 0))

theorem peval_det3P (A : Fin 3 → Fin 3 → IP) (x : ℝ) :
    peval (det3P A) x = det3 (fun i j => peval (A i j) x) := by
  simp only [det3P, det3, peval_padd, peval_psub, peval_pmul]

/-- A first-minimum certificate for the function-field lattice at level `T`.  `Y` is
`N X^J y(1/X)`; rows `abc i` are the `ℚ[X]`-basis cleared to integers; `δ i` the row degrees. -/
structure Cert where
  T : ℕ
  J : ℕ
  N : ℤ
  Y : IP
  abc : Fin 3 → Fin 3 → IP
  δ : Fin 3 → ℕ
  sel : Fin 3 → Fin 4
  D : ℤ
  μ : ℕ

namespace Cert

variable (c : Cert)

/-- `X^T (a Y² + N b Y X^J + N² c X^(2J))` = `X^(T+2J) N² F(y)`. -/
def fourth (i : Fin 3) : IP :=
  pshift c.T (padd (padd (pmul (c.abc i 0) (pmul c.Y c.Y))
    (psmul c.N (pmul (c.abc i 1) (pshift c.J c.Y))))
    (psmul (c.N * c.N) (pshift (2 * c.J) (c.abc i 2))))

def row (i : Fin 3) : Fin 4 → IP :=
  ![pshift (2 * c.J) (c.abc i 0), pshift (2 * c.J) (c.abc i 1), pshift (2 * c.J) (c.abc i 2),
    c.fourth i]

def lead (i : Fin 3) (k : Fin 4) : ℤ := (c.row i k).getD (c.δ i + 2 * c.J) 0

/-- The checks, all decidable on the data. -/
def Valid : Prop :=
  (∀ i k, ((c.row i k).drop (c.δ i + 2 * c.J + 1)).all (· == 0) = true) ∧
  det3 (fun i j => c.lead i (c.sel j)) ≠ 0 ∧
  (psub (det3P c.abc) [c.D]).all (· == 0) = true ∧
  c.D ≠ 0 ∧ c.N ≠ 0 ∧ (∀ i, c.μ ≤ c.δ i)

instance : Decidable c.Valid := by unfold Valid; infer_instance

/-- The specialized walk value. -/
noncomputable def yval (x : ℝ) : ℝ := peval c.Y x / (c.N * x ^ c.J)

end Cert

theorem peval_allzero (p : IP) (h : p.all (· == 0) = true) (x : ℝ) : peval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

namespace Cert

variable (c : Cert)

theorem det_eval (hdet : (psub (det3P c.abc) [c.D]).all (· == 0) = true) (x : ℝ) :
    det3 (fun i k => peval (c.abc i k) x) = c.D := by
  have := peval_allzero _ hdet x
  rw [peval_psub, peval_det3P] at this
  simp only [peval_cons, peval_nil, mul_zero, add_zero] at this
  linarith

theorem peval_fourth (hN : c.N ≠ 0) {x : ℝ} (hx : x ≠ 0) (i : Fin 3) :
    peval (c.fourth i) x = x ^ c.T * (c.N : ℝ) ^ 2 * x ^ (2 * c.J) *
      (peval (c.abc i 0) x * c.yval x ^ 2 + peval (c.abc i 1) x * c.yval x +
        peval (c.abc i 2) x) := by
  have hY : peval c.Y x = c.N * x ^ c.J * c.yval x := by
    have : (c.N : ℝ) * x ^ c.J ≠ 0 := mul_ne_zero (by exact_mod_cast hN) (pow_ne_zero _ hx)
    rw [yval]; field_simp
  simp only [fourth, peval_pshift, peval_padd, peval_pmul, peval_psmul, hY]
  push_cast; ring

theorem lead_indep (hminor : det3 (fun i j => c.lead i (c.sel j)) ≠ 0) :
    LinearIndependent ℝ (fun i (k : Fin 4) => ((c.lead i k : ℤ) : ℝ)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ c.sel)
  have hM : ((LinearMap.funLeft ℝ ℝ c.sel) ∘ fun i (k : Fin 4) => ((c.lead i k : ℤ) : ℝ)) =
      fun i => (Matrix.of fun i j => ((c.lead i (c.sel j) : ℤ) : ℝ)) i := by
    funext i j; rfl
  rw [hM]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  unfold det3 at hminor
  exact_mod_cast hminor

/-- The first-minimum conclusion: small forms are far from vanishing at `y(X₀)`. -/
def FirstMin : Prop :=
  ∃ κ > 0, ∃ X₁ : ℝ, ∀ n : ℕ, X₁ ≤ n → ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ,
    (∀ k, |(v k : ℝ)| ≤ H) → H < κ * (n : ℝ) ^ c.μ →
    κ * (n : ℝ) ^ c.μ ≤ (c.N : ℝ) ^ 2 * (n : ℝ) ^ c.T * |v 0 * c.yval n ^ 2 + v 1 * c.yval n + v 2|

/-- **First-minimum certificate.**  For a valid certificate there are `κ > 0`, `X₁` such that at
every integer `X₀ ≥ X₁` every nonzero integer form `F = v₀ Z² + v₁ Z + v₂` of height
`H < κ X₀^μ` satisfies `κ X₀^μ ≤ N² X₀^T |F(y(X₀))|`, i.e. `|F(y)| ≥ (κ/N²) X₀^(μ−T)`. -/
theorem first_min (hc : c.Valid) : c.FirstMin := by
  obtain ⟨hdeg, hminor, hdet, hD, hN, hμ⟩ := hc
  set B : Fin 3 → Fin 4 → ℝ[X] := fun i k => toPoly (c.row i k)
  have hd : ∀ i k, (B i k).natDegree ≤ c.δ i + 2 * c.J := fun i k => natDegree_toPoly' _ (hdeg i k)
  have hind : LinearIndependent ℝ (fun i k => (B i k).coeff (c.δ i + 2 * c.J)) := by
    have : (fun i k => (B i k).coeff (c.δ i + 2 * c.J)) = fun i k => ((c.lead i k : ℤ) : ℝ) := by
      funext i k; simp only [B, coeff_toPoly, lead]
    rw [this]; exact c.lead_indep hminor
  obtain ⟨κ0, κ0pos, X1, X1ge, hspec⟩ :=
    FieldSpecialization.specialization_lower B (fun i => c.δ i + 2 * c.J) hd hind
  have Dpos : (0 : ℝ) < |(c.D : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  refine ⟨κ0 / (2 * |(c.D : ℝ)|), by positivity, X1, fun n hn v hv H hH hHlt => ?_⟩
  set x : ℝ := (n : ℝ) with hxdef
  have x1 : 1 ≤ x := X1ge.trans hn
  have x0 : 0 < x := by linarith
  -- the integer matrix and its real image
  set MZ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i k => pevalZ (c.abc i k) n
  set MR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => peval (c.abc i k) x
  have hMR : ∀ i k, MR i k = (MZ i k : ℝ) := by
    intro i k; simp only [MR, MZ, Matrix.of_apply, hxdef]
    rw [← peval_intCast]; norm_cast
  have hdetZ : MZ.det = c.D := by
    have h1 := c.det_eval hdet x
    have h2 : MR.det = det3 (fun i k => peval (c.abc i k) x) := by
      rw [Matrix.det_fin_three]; rfl
    have h3 : MR.det = (MZ.det : ℝ) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp only [hMR]; push_cast; ring
    exact_mod_cast h3.symm.trans (h2.trans h1)
  set wZ : Fin 3 → ℤ := v ᵥ* MZ.adjugate
  set r : Fin 3 → ℝ := fun j => (wZ j : ℝ) / c.D
  have castvec : ∀ (u : Fin 3 → ℤ) k, ((u ᵥ* MZ) k : ℝ) = ((fun j => (u j : ℝ)) ᵥ* MR) k := by
    intro u k; simp only [Matrix.vecMul, dotProduct, hMR]; push_cast; rfl
  have hr : ∀ k, ∑ i, r i * MR i k = v k := by
    intro k
    have e1 : (wZ ᵥ* MZ) = c.D • v := by
      simp only [wZ, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hdetZ, Matrix.vecMul_smul,
        Matrix.vecMul_one]
    have e2 := castvec wZ k
    rw [e1] at e2
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at e2
    have : ∑ i, r i * MR i k = ((fun j => (wZ j : ℝ)) ᵥ* MR) k / c.D := by
      simp only [Matrix.vecMul, dotProduct, r, sum_div]
      refine sum_congr rfl fun i _ => ?_; ring
    rw [this, ← e2]; field_simp
  have hr0 : r ≠ 0 := by
    intro h; apply hv; funext k
    have := hr k; simp only [h, Pi.zero_apply, zero_mul, sum_const_zero] at this
    exact_mod_cast this.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hr0
  have hrj : 1 ≤ |(c.D : ℝ)| * |r j| := by
    have hz : wZ j ≠ 0 := by
      intro h; apply hj; simp [r, h]
    have : |(c.D : ℝ)| * |r j| = |(wZ j : ℝ)| := by
      rw [← abs_mul]; simp only [r]; congr 1; field_simp
    rw [this]; exact_mod_cast Int.one_le_abs hz
  -- the specialized combination
  set y := c.yval x
  set Q : ℝ := (c.N : ℝ) ^ 2 * x ^ c.T * |v 0 * y ^ 2 + v 1 * y + v 2|
  set w : Fin 4 → ℝ := ![v 0, v 1, v 2, (c.N : ℝ) ^ 2 * x ^ c.T * (v 0 * y ^ 2 + v 1 * y + v 2)]
  have wc : ∀ k : Fin 3, w (Fin.castSucc k) = v k := by intro k; fin_cases k <;> rfl
  have wl : w (Fin.last 3) = (c.N : ℝ) ^ 2 * x ^ c.T * (v 0 * y ^ 2 + v 1 * y + v 2) := rfl
  have rc : ∀ i (k : Fin 3), c.row i (Fin.castSucc k) = pshift (2 * c.J) (c.abc i k) := by
    intro i k; fin_cases k <;> rfl
  have rl : ∀ i, c.row i (Fin.last 3) = c.fourth i := fun i => rfl
  have hsum : ∑ i, r i • FieldSpecialization.spec (B i) x = x ^ (2 * c.J) • w := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FieldSpecialization.spec, B,
      eval_toPoly]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [rl, wl, c.peval_fourth hN x0.ne']
      rw [← hr 0, ← hr 1, ← hr 2]
      simp only [MR, Matrix.of_apply, sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_; ring
    · simp only [rc, wc, peval_pshift]
      rw [← hr k]; simp only [MR, Matrix.of_apply, mul_sum]
      refine sum_congr rfl fun i _ => ?_; ring
  have hlow := hspec x hn r
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos x0 _)] at hlow
  have hw : ‖w‖ ≤ max H Q := by
    refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans ((hH 0).trans (le_max_left _ _)))).mpr
      fun k => ?_
    rw [Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      rw [wl, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos x0 _)]
    · rw [wc]; exact (hH k).trans (le_max_left _ _)
  have hnormr : |r j| * x ^ (c.δ j + 2 * c.J) ≤ ‖fun i => r i * x ^ (c.δ i + 2 * c.J)‖ := by
    have := norm_le_pi_norm (fun i => r i * x ^ (c.δ i + 2 * c.J)) j
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos x0 _)] at this
  have hpow : x ^ c.μ * x ^ (2 * c.J) ≤ x ^ (c.δ j + 2 * c.J) := by
    rw [← pow_add]; exact pow_le_pow_right₀ x1 (by have := hμ j; omega)
  have key : κ0 / (2 * |(c.D : ℝ)|) * x ^ c.μ * x ^ (2 * c.J) ≤ x ^ (2 * c.J) * max H Q := by
    have hx2 : 0 < x ^ (2 * c.J) := pow_pos x0 _
    have hxm : 0 < x ^ c.μ := pow_pos x0 _
    have h1 : κ0 / (2 * |(c.D : ℝ)|) * x ^ c.μ * x ^ (2 * c.J) ≤
        κ0 / 2 * (|r j| * x ^ (c.δ j + 2 * c.J)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hpow (le_of_lt κ0pos)
      nlinarith [mul_le_mul_of_nonneg_left hrj
        (le_of_lt (mul_pos κ0pos (pow_pos x0 (c.δ j + 2 * c.J)))),
        abs_nonneg (r j), pow_pos x0 (c.δ j + 2 * c.J)]
    calc _ ≤ κ0 / 2 * (|r j| * x ^ (c.δ j + 2 * c.J)) := h1
      _ ≤ κ0 / 2 * ‖fun i => r i * x ^ (c.δ i + 2 * c.J)‖ :=
          mul_le_mul_of_nonneg_left hnormr (by positivity)
      _ ≤ x ^ (2 * c.J) * ‖w‖ := hlow
      _ ≤ x ^ (2 * c.J) * max H Q := mul_le_mul_of_nonneg_left hw hx2.le
  have key2 : κ0 / (2 * |(c.D : ℝ)|) * x ^ c.μ ≤ max H Q := by
    have hx2 : 0 < x ^ (2 * c.J) := pow_pos x0 _
    nlinarith
  rcases le_max_iff.mp key2 with h | h
  · exact absurd hHlt (not_lt.mpr h)
  · exact h

end Cert

end NormalNumbers.SqrtTwoRoutes.FFCertificate
