/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FFCertificate888

/-!
# The (8,8,8) walk value is exactly the specialization: certificates apply to the walk

Read `FFCertificate.lean` (numerics
`experiments/rigid_height/splice_blocks.py`).

The five-stage walk for the menu `{43, 55, 67}`, shape `(8,8,8)`, at scale `I = 52 p` is the
binary word `u₄^(13p) c₃ u₃^(8p) c₂ u₂^(52p) c₁ u₁^(8p) c₀` (most significant digit first; the
deepest stage is the zero cycle, so there is no tail).  `splice_blocks.py` reads the blocks off
the automaton path of `h2_lll.path_real` and checks this word against `path_y` exactly at
`I = 208, 416, 624`.

* `bval_append`, `bval_rep`: the value of a concatenation, and the geometric sum for a block.
* **`walk_eq`**: for every `p`, `walk p = Y(X₀) / (N X₀^28)` at `X₀ = 2^(13 p) = 2^(I/4)`, i.e.
  the walk value is exactly the specialization `y(2^(−I/4))` of the certificates' `Y`.  Teeth:
  flipping the last digit of `c₀` breaks the proof (checked by hand, not kept in the file).
* **`walk_cert`**: so every valid `(8,8,8)` certificate applies to the walk itself: at every
  large `p`, nonzero integer forms of height `H < κ X₀^μ` have `κ X₀^μ ≤ N² X₀^T |F(walk p)|`.
* `walk_first_min48`: the level `T = 48`, `μ = 16`: heights `H < κ 2^(4I)` have
  `|F(walk)| ≥ (κ/N²) 2^(−8I)`.

**Dependencies.**  That the block words are the walk (legal carry-automaton path, entry states,
dwells) is the Python automaton of `h2_lll.py` / `survey.py`, not re-checked in Lean here.
`κ` is not explicit (OPEN).  Scales are `I ≡ 0 mod 52`, where the dwells are whole laps.
-/

namespace NormalNumbers.SqrtTwoRoutes.SpliceWalk888

open NormalNumbers.SqrtTwoRoutes.FFCertificate

/-- The real `0.b₁b₂…` of a finite binary word, most significant digit first. -/
noncomputable def bval : List ℕ → ℝ
  | [] => 0
  | b :: bs => (b + bval bs) / 2

theorem bval_append (A B : List ℕ) : bval (A ++ B) = bval A + bval B / 2 ^ A.length := by
  induction A with
  | nil => simp [bval]
  | cons a A ih => simp only [List.cons_append, bval, ih, List.length_cons, pow_succ]; ring

/-- `u` repeated `r` times. -/
def rep (r : ℕ) (u : List ℕ) : List ℕ := (List.replicate r u).flatten

theorem length_rep (r : ℕ) (u : List ℕ) : (rep r u).length = u.length * r := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih]; ring

/-- Geometric sum for a repeated block, denominators cleared. -/
theorem bval_rep (u : List ℕ) (r : ℕ) :
    bval (rep r u) * (2 ^ u.length - 1) * (2 ^ u.length) ^ r =
      bval u * 2 ^ u.length * ((2 ^ u.length) ^ r - 1) := by
  induction r with
  | zero => simp [rep, bval]
  | succ r ih =>
    have h : rep (r + 1) u = u ++ rep r u := by simp [rep, List.replicate_succ]
    rw [h, bval_append, pow_succ]
    have a0 : (2 : ℝ) ^ u.length ≠ 0 := by positivity
    have : (bval u + bval (rep r u) / 2 ^ u.length) * (2 ^ u.length - 1) *
        ((2 ^ u.length) ^ r * 2 ^ u.length) =
        bval u * (2 ^ u.length - 1) * ((2 ^ u.length) ^ r * 2 ^ u.length) +
        bval (rep r u) * (2 ^ u.length - 1) * (2 ^ u.length) ^ r := by
      field_simp
    rw [this, ih]; ring

theorem bval_rep' (u : List ℕ) (r : ℕ) (hu : u ≠ []) :
    bval (rep r u) = bval u * 2 ^ u.length * ((2 ^ u.length) ^ r - 1) /
      ((2 ^ u.length - 1) * (2 ^ u.length) ^ r) := by
  have h1 : (2 : ℝ) ^ u.length - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ 2 ^ u.length := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ u.length := pow_le_pow_right₀ (by norm_num) (List.length_pos_iff.mpr hu)
    linarith
  rw [eq_div_iff (mul_ne_zero h1 (by positivity)), ← mul_assoc]
  exact bval_rep u r

/-- Stage words of the (8,8,8) path (`splice_blocks.py 43,55,67 5 8,8,8 208`), most significant
digit first: cycle words `uₖ` read backwards from their entry states, connectors `cₖ` reversed. -/
def u1 : List ℕ := [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0]
def u2 : List ℕ := [1, 0]
def u3 : List ℕ := [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0]
def u4 : List ℕ := [1, 1, 1, 0]
def c0 : List ℕ := [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1]
def c1 : List ℕ := [1, 0, 1, 0, 1, 0]
def c2 : List ℕ := [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0]
def c3 : List ℕ :=
  [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0]

/-- The walk word at scale `I = 52 p` (dwells `I, 2I, 2I, 2I` in stages 4, 3, 2, 1); the deepest
stage is the zero cycle, so the tail contributes nothing. -/
def word (p : ℕ) : List ℕ :=
  rep (13 * p) u4 ++ c3 ++ rep (8 * p) u3 ++ c2 ++ rep (52 * p) u2 ++ c1 ++ rep (8 * p) u1 ++ c0

/-- The walk value at scale `I = 52 p`. -/
noncomputable def walk (p : ℕ) : ℝ := bval (word p)

/-- **The walk value is the specialization.**  At `X₀ = 2^(13 p) = 2^(I/4)`, the walk value equals
`Y(X₀) / (N X₀^28)`, the `y` of every `(8,8,8)` first-minimum certificate. -/
theorem walk_eq (p : ℕ) : walk p = Cert.c888_12.yval ((2 : ℝ) ^ (13 * p)) := by
  set z : ℝ := (2 : ℝ) ^ (13 * p) with hz
  have z0 : z ≠ 0 := by positivity
  have zp : ∀ k : ℕ, (2 : ℝ) ^ (13 * k * p) = z ^ k := fun k => by
    rw [hz, ← pow_mul]; ring_nf
  have l4 : (2 : ℝ) ^ (rep (13 * p) u4).length = z ^ 4 := by
    rw [length_rep, show u4.length * (13 * p) = 13 * 4 * p by simp [u4]; ring, zp]
  have l3 : (2 : ℝ) ^ (rep (8 * p) u3).length = z ^ 8 := by
    rw [length_rep, show u3.length * (8 * p) = 13 * 8 * p by simp [u3]; ring, zp]
  have l2 : (2 : ℝ) ^ (rep (52 * p) u2).length = z ^ 8 := by
    rw [length_rep, show u2.length * (52 * p) = 13 * 8 * p by simp [u2]; ring, zp]
  have l1 : (2 : ℝ) ^ (rep (8 * p) u1).length = z ^ 8 := by
    rw [length_rep, show u1.length * (8 * p) = 13 * 8 * p by simp [u1]; ring, zp]
  have e4 : bval (rep (13 * p) u4) = bval u4 * 2 ^ 4 * (z ^ 4 - 1) / ((2 ^ 4 - 1) * z ^ 4) := by
    rw [bval_rep' _ _ (by simp [u4]), ← pow_mul, ← length_rep, l4]; simp [u4]
  have e3 : bval (rep (8 * p) u3) = bval u3 * 2 ^ 13 * (z ^ 8 - 1) / ((2 ^ 13 - 1) * z ^ 8) := by
    rw [bval_rep' _ _ (by simp [u3]), ← pow_mul, ← length_rep, l3]; simp [u3]
  have e2 : bval (rep (52 * p) u2) = bval u2 * 2 ^ 2 * (z ^ 8 - 1) / ((2 ^ 2 - 1) * z ^ 8) := by
    rw [bval_rep' _ _ (by simp [u2]), ← pow_mul, ← length_rep, l2]; simp [u2]
  have e1 : bval (rep (8 * p) u1) = bval u1 * 2 ^ 13 * (z ^ 8 - 1) / ((2 ^ 13 - 1) * z ^ 8) := by
    rw [bval_rep' _ _ (by simp [u1]), ← pow_mul, ← length_rep, l1]; simp [u1]
  simp only [walk, word, bval_append, List.length_append, pow_add, l4, l3, l2, l1, e4, e3, e2, e1]
  simp only [Cert.yval, Cert.c888_12, Cert.c888_Y, Cert.c888_N, peval, u1, u2, u3, u4, c0, c1, c2,
    c3, bval, List.length_cons, List.length_nil]
  field_simp
  push_cast
  ring

/-- **Certificates apply to the walk.**  Any valid certificate on the `(8,8,8)` data (`Y`, `N`,
`J = 28`) gives, at every large scale `I = 52 p`, `X₀ = 2^(I/4)`: nonzero integer forms of height
`H < κ X₀^μ` have `κ X₀^μ ≤ N² X₀^T |F(walk p)|`. -/
theorem walk_cert (c : Cert) (hc : c.Valid) (hY : c.Y = Cert.c888_Y) (hN : c.N = Cert.c888_N)
    (hJ : c.J = 28) :
    ∃ κ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ, (∀ k, |(v k : ℝ)| ≤ H) →
      H < κ * ((2 : ℝ) ^ (13 * p)) ^ c.μ →
      κ * ((2 : ℝ) ^ (13 * p)) ^ c.μ ≤ (c.N : ℝ) ^ 2 * ((2 : ℝ) ^ (13 * p)) ^ c.T *
        |v 0 * walk p ^ 2 + v 1 * walk p + v 2| := by
  obtain ⟨κ, κ0, X₁, hX⟩ := c.first_min hc
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt X₁ (by norm_num : (1 : ℝ) < 2)
  refine ⟨κ, κ0, p₀, fun p hp v hv H hH hHlt => ?_⟩
  have hy : c.yval ((2 : ℝ) ^ (13 * p)) = walk p := by
    rw [walk_eq]; simp only [Cert.yval, hY, hN, hJ]; rfl
  have hn : X₁ ≤ ((2 ^ (13 * p) : ℕ) : ℝ) := by
    push_cast
    refine hp₀.le.trans (pow_le_pow_right₀ (by norm_num) ?_)
    omega
  have := hX (2 ^ (13 * p)) hn v hv H hH (by push_cast; exact hHlt)
  push_cast at this
  rwa [hy] at this

/-- The deepest certified level: `T = 48`, `μ = 16`.  Heights `H < κ 2^(4I)` give
`|F(walk)| ≥ (κ/N²) 2^(−8I)`. -/
theorem walk_first_min48 :
    ∃ κ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ, (∀ k, |(v k : ℝ)| ≤ H) →
      H < κ * ((2 : ℝ) ^ (13 * p)) ^ 16 →
      κ * ((2 : ℝ) ^ (13 * p)) ^ 16 ≤ (Cert.c888_N : ℝ) ^ 2 * ((2 : ℝ) ^ (13 * p)) ^ 48 *
        |v 0 * walk p ^ 2 + v 1 * walk p + v 2| :=
  walk_cert Cert.c888_48 Cert.c888_valid48 rfl rfl rfl

end NormalNumbers.SqrtTwoRoutes.SpliceWalk888
