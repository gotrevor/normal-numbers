/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib


/-!
# A computable list-polynomial core for pair-window certificates

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

Layers 1-2 of the generic checker: forms as integer
data, the `(u, Y)` expansion, and its soundness, so a certificate's dyadic floor is checked by
`decide +kernel` instead of a hand-written identity per form.

Monomials `k · u^α Y^β j^γ` as tuples `(α, β, γ, k)`.  A form is a list of
`(a, c, e, γ, k)` meaning `k · X^a Y^c B^e j^γ`.  `expandForm` substitutes `X = Y − 2ju − u²`,
`B = j + u` and normalizes; `eval_expandForm` is its soundness; `dvd_of_support` is the generic
dyadic floor.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

abbrev Poly := List (ℕ × ℕ × ℕ × ℤ)

def Poly.eval (p : Poly) (u Y j : ℤ) : ℤ :=
  (p.map fun m => m.2.2.2 * u^m.1 * Y^m.2.1 * j^m.2.2.1).sum

def Poly.mulRaw (p q : Poly) : Poly :=
  p.flatMap fun m => q.map fun n => (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 * n.2.2.2)


/-- Insert a monomial, merging with an equal exponent. -/
def Poly.ins (m : ℕ × ℕ × ℕ × ℤ) : Poly → Poly
  | [] => [m]
  | n :: ns => if (n.1, n.2.1, n.2.2.1) = (m.1, m.2.1, m.2.2.1) then
      (n.1, n.2.1, n.2.2.1, n.2.2.2 + m.2.2.2) :: ns else n :: Poly.ins m ns

def Poly.normalize (p : Poly) : Poly := p.foldr Poly.ins []

/-- Multiplication, normalized after every product (keeps powers small). -/
def Poly.mul (p q : Poly) : Poly := Poly.normalize (Poly.mulRaw p q)

def Poly.one : Poly := [(0, 0, 0, 1)]

def Poly.pow (p : Poly) : ℕ → Poly
  | 0 => Poly.one
  | n + 1 => Poly.mul (Poly.pow p n) p

theorem eval_cons (m : ℕ × ℕ × ℕ × ℤ) (p : Poly) (u Y j : ℤ) :
    Poly.eval (m :: p) u Y j = m.2.2.2 * u^m.1 * Y^m.2.1 * j^m.2.2.1 + Poly.eval p u Y j := by
  simp [Poly.eval]

theorem eval_nil (u Y j : ℤ) : Poly.eval [] u Y j = 0 := by simp [Poly.eval]

theorem eval_append (p q : Poly) (u Y j : ℤ) :
    Poly.eval (p ++ q) u Y j = Poly.eval p u Y j + Poly.eval q u Y j := by
  simp [Poly.eval]

theorem eval_map_shift (m : ℕ × ℕ × ℕ × ℤ) (q : Poly) (u Y j : ℤ) :
    Poly.eval (q.map fun n => (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 * n.2.2.2)) u Y j =
      (m.2.2.2 * u^m.1 * Y^m.2.1 * j^m.2.2.1) * Poly.eval q u Y j := by
  induction q with
  | nil => simp [Poly.eval]
  | cons n q ih => rw [List.map_cons, eval_cons, ih, eval_cons]; ring

theorem eval_mulRaw (p q : Poly) (u Y j : ℤ) :
    Poly.eval (Poly.mulRaw p q) u Y j = Poly.eval p u Y j * Poly.eval q u Y j := by
  induction p with
  | nil => simp [Poly.mulRaw, Poly.eval]
  | cons m p ih =>
    have e : Poly.mulRaw (m :: p) q = (q.map fun n => (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1,
        m.2.2.2 * n.2.2.2)) ++ Poly.mulRaw p q := by simp [Poly.mulRaw]
    rw [e, eval_append, ih, eval_map_shift, eval_cons]; ring


theorem eval_ins (m : ℕ × ℕ × ℕ × ℤ) (p : Poly) (u Y j : ℤ) :
    Poly.eval (Poly.ins m p) u Y j = Poly.eval (m :: p) u Y j := by
  induction p with
  | nil => rfl
  | cons n ns ih =>
    unfold Poly.ins
    split_ifs with h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [eval_cons, h1, h2, h3]; ring
    · rw [eval_cons, ih, eval_cons, eval_cons, eval_cons]; ring

theorem eval_normalize (p : Poly) (u Y j : ℤ) :
    Poly.eval (Poly.normalize p) u Y j = Poly.eval p u Y j := by
  unfold Poly.normalize
  induction p with
  | nil => rfl
  | cons m q ih => rw [List.foldr_cons, eval_ins, eval_cons, ih, eval_cons]

theorem eval_mul (p q : Poly) (u Y j : ℤ) :
    Poly.eval (Poly.mul p q) u Y j = Poly.eval p u Y j * Poly.eval q u Y j := by
  rw [Poly.mul, eval_normalize, eval_mulRaw]

theorem eval_pow (p : Poly) (n : ℕ) (u Y j : ℤ) :
    Poly.eval (Poly.pow p n) u Y j = (Poly.eval p u Y j)^n := by
  induction n with
  | zero => simp [Poly.pow, Poly.one, Poly.eval]
  | succ n ih => rw [Poly.pow, eval_mul, ih, pow_succ]

/-- A form: `(a, c, e, γ, k)` is `k · X^a Y^c B^e j^γ`. -/
abbrev Form := List (ℕ × ℕ × ℕ × ℕ × ℤ)

def Form.eval (f : Form) (X Y B j : ℤ) : ℤ :=
  (f.map fun t => t.2.2.2.2 * X^t.1 * Y^t.2.1 * B^t.2.2.1 * j^t.2.2.2.1).sum

def Xp : Poly := [(0, 1, 0, 1), (1, 0, 1, -2), (2, 0, 0, -1)]
def Yp : Poly := [(0, 1, 0, 1)]
def Bp : Poly := [(0, 0, 1, 1), (1, 0, 0, 1)]
def jp : Poly := [(0, 0, 1, 1)]

def termPoly (t : ℕ × ℕ × ℕ × ℕ × ℤ) : Poly :=
  Poly.mul [(0, 0, 0, t.2.2.2.2)] (Poly.mul (Poly.pow Xp t.1) (Poly.mul (Poly.pow Yp t.2.1)
    (Poly.mul (Poly.pow Bp t.2.2.1) (Poly.pow jp t.2.2.2.1))))

def expandForm (f : Form) : Poly := Poly.normalize (f.flatMap termPoly)

theorem eval_expandForm (f : Form) (u Y j : ℤ) :
    (expandForm f).eval u Y j = f.eval (Y - 2*j*u - u^2) Y (j + u) j := by
  unfold expandForm
  rw [eval_normalize]
  induction f with
  | nil => simp [Poly.eval, Form.eval]
  | cons t f ih =>
    rw [List.flatMap_cons, eval_append, ih]
    simp only [Form.eval, List.map_cons, List.sum_cons]
    congr 1
    rw [termPoly, eval_mul, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, eval_pow]
    simp only [Poly.eval, Xp, Yp, Bp, jp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- **Generic dyadic floor.**  With `u = 2^a · U` and `Y = 2^(2i+1) · V`, if every monomial of
`p` has `E ≤ aα + (2i+1)β`, then `2^E ∣ p(u, Y, j)`. -/
theorem dvd_of_support (p : Poly) (a i E : ℕ) (U V j : ℤ)
    (h : ∀ m ∈ p, m.2.2.2 ≠ 0 → E ≤ a * m.1 + (2*i+1) * m.2.1) :
    (2:ℤ)^E ∣ p.eval (2^a * U) (2^(2*i+1) * V) j := by
  induction p with
  | nil => simp [Poly.eval]
  | cons m p ih =>
    rw [eval_cons]
    refine dvd_add ?_ (ih (fun n hn => h n (List.mem_cons_of_mem _ hn)))
    by_cases h0 : m.2.2.2 = 0
    · rw [h0]; simp
    have hm := h m List.mem_cons_self h0
    have e : m.2.2.2 * (2^a * U)^m.1 * (2^(2*i+1) * V)^m.2.1 * j^m.2.2.1 =
        (2:ℤ)^(a * m.1 + (2*i+1) * m.2.1) * (m.2.2.2 * U^m.1 * V^m.2.1 * j^m.2.2.1) := by
      have e2 : (2:ℤ)^(a * m.1 + (2*i+1) * m.2.1) = (2^a)^m.1 * (2^(2*i+1))^m.2.1 := by
        rw [pow_add, pow_mul, pow_mul]
      rw [e2]; ring
    rw [e]
    exact (pow_dvd_pow 2 hm).trans (dvd_mul_right _ _)

end NormalNumbers.SqrtTwoRoutes.PairCert


namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- Control 1: the small form `PairPadeEleven.valueS` (j symbolic).  Its dyadic floor is
`min(6h, h + 2t + 1, 2(2t + 1))`, matching `PairPadeEleven.identityS`. -/
def smallForm : Form :=
  [(0,0,0,6,-32), (1,0,0,4,48), (2,0,0,2,-18), (3,0,0,0,1), (0,1,0,4,-16),
   (0,0,1,5,32), (1,0,1,3,-32), (2,0,1,1,6)]

example : ∀ m ∈ expandForm smallForm, m.2.2.2 ≠ 0 →
    (6 ≤ m.1 ∨ (1 ≤ m.1 ∧ 1 ≤ m.2.1) ∨ 2 ≤ m.2.1) := by decide

/-- Control 2: piece 3 of the `δ = 1/8` certificate (`experiments/pair_uniform_cert_1_8.json`, box
`(12, 2)`, 43 terms, 43-bit coefficients); Pareto dyadic floor `(0,3), (5,2), (14,1), (23,0)`.  A
false stronger claim (`24` for `23`) is rejected by the kernel. -/
def eighthPiece3 : Form := [(0,0,0,24,8396996608), (0,1,0,22,-2230193225728), (0,2,0,20,-1906141298688), (1,0,0,22,-48091889664), (1,1,0,20,6936288296960), (1,2,0,18,2758732152832), (2,0,0,20,119657201664), (2,1,0,18,-8068423745536), (2,2,0,16,-1600926515200), (3,0,0,18,-169514369024), (3,1,0,16,4250297827328), (3,2,0,14,508560932864), (4,0,0,16,150555525120), (4,1,0,14,-934436651008), (5,0,0,14,-86987636736), (5,1,0,12,40502411264), (6,0,0,12,32833568768), (6,1,0,10,5646548992), (7,0,0,10,-7915235328), (7,1,0,8,-329959424), (8,0,0,8,1154305152), (8,1,0,6,65147008), (9,0,0,6,-91611520), (10,0,0,4,3171168), (11,0,0,2,-24024), (12,0,0,0,-91), (0,0,1,23,-8396996608), (0,1,1,21,2234391724032), (0,2,1,19,787895812096), (1,0,1,21,43893391360), (1,1,1,19,-5838939881472), (2,0,1,19,-98760130560), (2,1,1,17,5468233924608), (3,0,1,17,125096165376), (3,1,1,15,-2151174897664), (4,0,1,15,-97937129472), (4,1,1,13,295227359232), (5,0,1,13,48968564736), (6,0,1,11,-15602728960), (7,0,1,9,3064821760), (8,0,1,7,-344792448), (9,0,1,5,19155136), (10,0,1,3,-368368)]

set_option maxRecDepth 100000 in
example : ∀ m ∈ expandForm eighthPiece3, m.2.2.2 ≠ 0 → (0 ≤ m.1 ∧ 3 ≤ m.2.1) ∨ (5 ≤ m.1 ∧ 2 ≤ m.2.1) ∨ (14 ≤ m.1 ∧ 1 ≤ m.2.1) ∨ (23 ≤ m.1 ∧ 0 ≤ m.2.1) := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.PairCert
