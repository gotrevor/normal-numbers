/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FFCertificate13133
import NormalNumbers.SqrtTwoRoutes.SpliceWalk888

/-!
# The {1, 31, 33} four-cycle walk value is exactly the specialization

Read `SpliceWalk888.lean` (whose `bval`, `rep` this file reuses).  Numerics
`experiments/rigid_height/splice_blocks.py 1,31,33 4 4,4 40`.

The single four-cycle chain of the menu `{1, 31, 33}` (cycle lengths `2, 5, 5, 1`, deepest
first), shape `(4, 4)`, at scale `I = 20 p` is the binary word
`u₃^(20p) c₂ u₂^(4p) c₁ u₁^(4p) c₀` (most significant digit first) followed by the periodic tail
`(10)^∞ = 2/3` of the deepest cycle.  `splice_blocks.py` checks this against `path_y` exactly.

* **`walk_eq`**: `walk p = Y(X₀) / (N X₀^12)` at `X₀ = 2^(5 p) = 2^(I/4)`, with
  `Y = 1 + 192 X₀^4 + 24576 X₀^8`, `N = 3047424` (the `FFCertificate13133` data).  Teeth: flipping
  the last digit of `c₀` breaks the identity (checked in Python, not kept in the file).
* **`walk_cert`**: every valid certificate on that data applies to the walk.
* `sharp_walk`: with `Sharp13133`, exponent `5` is attained at the walk itself.

**Dependencies.**  That the block word is a legal path of the `{1, 31, 33}` carry automaton (so
that `walk, 31 walk, 33 walk` avoid `11` over its length) is the Python automaton of
`h2_lll.py`, not re-checked in Lean (for `{43, 55, 67}` it is `SpliceAutomaton`).
-/

namespace NormalNumbers.SqrtTwoRoutes.SpliceWalk13133

open NormalNumbers.SqrtTwoRoutes.FFCertificate
open NormalNumbers.SqrtTwoRoutes.SpliceWalk888 (bval bval_append rep length_rep bval_rep')

/-- Stage words (`splice_blocks.py 1,31,33 4 4,4 40`), most significant digit first: cycle words
read backwards from their entry states, connectors reversed. -/
def u1 : List ℕ := [0, 1, 0, 1, 0]
def u2 : List ℕ := [0, 1, 0, 0, 0]
def u3 : List ℕ := [0]
def c0 : List ℕ := [0, 1, 0, 1, 0, 0]
def c1 : List ℕ := [0, 1, 0, 0, 0]
def c2 : List ℕ := [0, 0, 0, 0, 0]

/-- The finite part of the walk word at scale `I = 20 p` (dwells `I, I, I` in stages 3, 2, 1). -/
def word (p : ℕ) : List ℕ :=
  rep (20 * p) u3 ++ c2 ++ rep (4 * p) u2 ++ c1 ++ rep (4 * p) u1 ++ c0

/-- The walk value: the word, then the periodic tail `(10)^∞ = 2/3`. -/
noncomputable def walk (p : ℕ) : ℝ := bval (word p) + (2 / 3) / 2 ^ (word p).length

/-- **The walk value is the specialization** at `X₀ = 2^(5 p)`. -/
theorem walk_eq (p : ℕ) : walk p = Cert.c13133_1.yval ((2 : ℝ) ^ (5 * p)) := by
  set z : ℝ := (2 : ℝ) ^ (5 * p) with hz
  have z0 : z ≠ 0 := by positivity
  have zp : ∀ k : ℕ, (2 : ℝ) ^ (5 * k * p) = z ^ k := fun k => by
    rw [hz, ← pow_mul]; ring_nf
  have l3 : (2 : ℝ) ^ (rep (20 * p) u3).length = z ^ 4 := by
    rw [length_rep, show u3.length * (20 * p) = 5 * 4 * p by simp [u3], zp]
  have l2 : (2 : ℝ) ^ (rep (4 * p) u2).length = z ^ 4 := by
    rw [length_rep, show u2.length * (4 * p) = 5 * 4 * p by simp [u2]; ring, zp]
  have l1 : (2 : ℝ) ^ (rep (4 * p) u1).length = z ^ 4 := by
    rw [length_rep, show u1.length * (4 * p) = 5 * 4 * p by simp [u1]; ring, zp]
  have e3 : bval (rep (20 * p) u3) = bval u3 * 2 ^ 1 * (z ^ 4 - 1) / ((2 ^ 1 - 1) * z ^ 4) := by
    rw [bval_rep' _ _ (by simp [u3]), ← pow_mul, ← length_rep, l3]; simp [u3]
  have e2 : bval (rep (4 * p) u2) = bval u2 * 2 ^ 5 * (z ^ 4 - 1) / ((2 ^ 5 - 1) * z ^ 4) := by
    rw [bval_rep' _ _ (by simp [u2]), ← pow_mul, ← length_rep, l2]; simp [u2]
  have e1 : bval (rep (4 * p) u1) = bval u1 * 2 ^ 5 * (z ^ 4 - 1) / ((2 ^ 5 - 1) * z ^ 4) := by
    rw [bval_rep' _ _ (by simp [u1]), ← pow_mul, ← length_rep, l1]; simp [u1]
  simp only [walk, word, bval_append, List.length_append, pow_add, l3, l2, l1, e3, e2, e1]
  simp only [Cert.yval, Cert.c13133_1, Cert.c13133_Y, Cert.c13133_N, peval, u1, u2, u3, c0, c1,
    c2, bval, List.length_cons, List.length_nil]
  field_simp
  push_cast
  ring

/-- **Certificates apply to the walk.** -/
theorem walk_cert (c : Cert) (hc : c.Valid) (hY : c.Y = Cert.c13133_Y)
    (hN : c.N = Cert.c13133_N) (hJ : c.J = 12) :
    ∃ κ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ, (∀ k, |(v k : ℝ)| ≤ H) →
      H < κ * ((2 : ℝ) ^ (5 * p)) ^ c.μ →
      κ * ((2 : ℝ) ^ (5 * p)) ^ c.μ ≤ (c.N : ℝ) ^ 2 * ((2 : ℝ) ^ (5 * p)) ^ c.T *
        |v 0 * walk p ^ 2 + v 1 * walk p + v 2| := by
  obtain ⟨κ, κ0, X₁, hX⟩ := c.first_min hc
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt X₁ (by norm_num : (1 : ℝ) < 2)
  refine ⟨κ, κ0, p₀, fun p hp v hv H hH hHlt => ?_⟩
  have hy : c.yval ((2 : ℝ) ^ (5 * p)) = walk p := by
    rw [walk_eq]; simp only [Cert.yval, hY, hN, hJ]; rfl
  have hn : X₁ ≤ ((2 ^ (5 * p) : ℕ) : ℝ) := by
    push_cast
    refine hp₀.le.trans (pow_le_pow_right₀ (by norm_num) ?_)
    omega
  have := hX (2 ^ (5 * p)) hn v hv H hH (by push_cast; exact hHlt)
  push_cast at this
  rwa [hy] at this

end NormalNumbers.SqrtTwoRoutes.SpliceWalk13133
