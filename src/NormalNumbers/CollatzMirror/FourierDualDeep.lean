/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualRound
import NormalNumbers.CollatzMirror.FourierDualCount
import NormalNumbers.CollatzMirror.FourierDualLaw

/-!
# Assembly of the deep-run decay: the bound for given parameters

Lane G, lap 4.  Step (6) of the plan for `DeepDecay`, without the asymptotics.  For a phase
`θ ≠ 0`, rounds `R`, gap cap `G`, Chebyshev margin `y`, times `k1 ≤ k2 ≤ n` and levels
`L i = 2^{ℓ i} ε` with depths `η i = 2^{-(G + ℓ i + 4 + D i)}`:

`cosF_le_params`:
`cosF n θ ≤ (1 - γ/4)^R + n P(b > G) + 20 k1 / y² + 20 k2 / (y - 1)²
   + Σ_{i<R} (G + ℓ i + 5)² (12 (k2 - k1) / D i + 1) / (2 √(2 (k1 + 1)))`.

The five terms: the rounds (`valK_rounds`), the jump cap, leaving the initial run too early
(time `k1`) or too late (time `k2`) (Chebyshev, `lawE_cheb`), and meeting a deep point in the
window (`card_deep_le` times the anti-concentration `lawE_point_le`).  The kill set is
`killSet`; `cosF_le_cosK_add_hitK` and `hitK_le_occupation` turn it into the sum.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

theorem epsD_eq : epsD = epsW := rfl

/-! ## Shift invariance of the walk -/

theorem realWgt_add_int (x : ℝ) (k : ℤ) (b : ℕ) : realWgt (x + k) b = realWgt x b := by
  unfold realWgt
  split_ifs
  · -- v4.36 port: `congr 1` unfolds the real arithmetic; name the congruence instead
    refine congrArg (2 * ·) ?_
    rw [show Real.pi * (x + k) = Real.pi * x + k * Real.pi by ring, Real.cos_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  · rfl

theorem cosF_add_int : ∀ (t : ℕ) (x : ℝ) (k : ℤ), cosF t (x + k) = cosF t x := by
  intro t
  induction t with
  | zero => intro x k; rw [cosF_zero, cosF_zero]
  | succ t ih =>
    intro x k
    rw [cosF_succ, cosF_succ]
    refine tsum_congr fun b => ?_
    have h : 9 * 2 ^ b * (x + k) = 9 * 2 ^ b * x + ((9 * 2 ^ b * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [realWgt_add_int, h, ih]

theorem cosF_sub_round (t : ℕ) (x : ℝ) : cosF t (x - round x) = cosF t x := by
  have := cosF_add_int t (x - round x) (round x)
  rw [sub_add_cancel] at this
  exact this.symm

/-! ## Linearity of the capped law -/

theorem lawE_zero_fun (G j : ℕ) : lawE G j (fun _ => 0) = 0 := by
  have := lawE_const_mul G j 0 (fun _ => 0)
  simpa using this

theorem lawE_finset_sum (G j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    lawE G j (fun m => ∑ i ∈ s, f i m) = ∑ i ∈ s, lawE G j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lawE_zero_fun G j
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lawE_add G j (f a) (fun m => ∑ i ∈ s, f i m), ih]

/-- Only the time `p.1` sees the lattice point `p`. -/
theorem sum_lawE_point (G n : ℕ) (p : ℕ × ℕ) (hp : p.1 ≤ n) :
    ∑ j ∈ range (n + 1), lawE G j (fun m => if j = p.1 ∧ m = p.2 then 1 else 0) =
      lawE G p.1 (fun m => if m = p.2 then 1 else 0) := by
  rw [Finset.sum_eq_single p.1]
  · simp only [true_and]
  · intro j _ hj
    have : (fun m => if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0) = fun _ => 0 := by
      funext m; rw [if_neg (fun h => hj h.1)]
    rw [this, lawE_zero_fun]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ## Exponent bookkeeping -/

theorem abs_conePhase (θ : ℝ) (k B : ℕ) : |conePhase θ k B| = |θ| * 9 ^ k * 2 ^ B := by
  unfold conePhase
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 ^ k),
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ B)]

theorem pow144 (k y : ℕ) : 144 ^ k * 2 ^ y = 9 ^ k * 2 ^ (4 * k + y) := by
  rw [show (144 : ℕ) = 9 * 2 ^ 4 by norm_num, mul_pow, ← pow_mul, pow_add]; ring

theorem pow144' (k : ℕ) : 144 ^ k = 9 ^ k * 2 ^ (4 * k) := by
  rw [show (144 : ℕ) = 9 * 2 ^ 4 by norm_num, mul_pow, ← pow_mul]

/-- Cancel `|θ|` and read off an inequality of naturals. -/
theorem nat_lt_of_theta {θ : ℝ} (hθ : θ ≠ 0) {a b : ℕ} (h : |θ| * (a : ℝ) < |θ| * b) : a < b := by
  have := lt_of_mul_lt_mul_left h (abs_nonneg θ)
  exact_mod_cast this

/-- Leaving the initial run before time `k1` puts the gap sum high. -/
theorem e1_point {θ : ℝ} (hθ : θ ≠ 0) {k1 y m : ℕ} (h1 : |θ| * 144 ^ k1 * 2 ^ y < epsW)
    (hm : epsW ≤ |conePhase θ k1 m|) : 4 * k1 + y < m := by
  rw [abs_conePhase] at hm
  have hlt : |θ| * ((144 ^ k1 * 2 ^ y : ℕ) : ℝ) < |θ| * ((9 ^ k1 * 2 ^ m : ℕ) : ℝ) := by
    push_cast; rw [← mul_assoc, ← mul_assoc]; exact lt_of_lt_of_le h1 hm
  have hN := nat_lt_of_theta hθ hlt
  rw [pow144] at hN
  have := Nat.lt_of_mul_lt_mul_left hN
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this

/-- Still in the initial run at time `k2` puts the gap sum low. -/
theorem e2_point {θ : ℝ} (hθ : θ ≠ 0) {k2 y m : ℕ} {LR : ℝ} (h2 : LR * 2 ^ y ≤ |θ| * 144 ^ k2)
    (hm : |conePhase θ k2 m| < LR) : m + y < 4 * k2 := by
  rw [abs_conePhase] at hm
  have hlt : |θ| * ((9 ^ k2 * 2 ^ (m + y) : ℕ) : ℝ) < |θ| * ((144 ^ k2 : ℕ) : ℝ) := by
    push_cast
    have h2y : (0 : ℝ) < 2 ^ y := by positivity
    calc |θ| * (9 ^ k2 * 2 ^ (m + y)) = (|θ| * 9 ^ k2 * 2 ^ m) * 2 ^ y := by ring
      _ < LR * 2 ^ y := mul_lt_mul_of_pos_right hm h2y
      _ ≤ |θ| * 144 ^ k2 := h2
  have hN := nat_lt_of_theta hθ hlt
  rw [pow144'] at hN
  have := Nat.lt_of_mul_lt_mul_left hN
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this

/-- A point of the window `(k1, k2)` in the shell `[ε, LR)` has its gap sum in a window of
width `12 (k2 - k1)`. -/
theorem window_point {θ : ℝ} (hθ : θ ≠ 0) {k1 k2 y j m : ℕ} {LR : ℝ}
    (h1 : |θ| * 144 ^ k1 * 2 ^ y < epsW) (h2 : LR * 2 ^ y ≤ |θ| * 144 ^ k2)
    (hj1 : k1 < j) (hj2 : j < k2) (hlo : epsW ≤ |conePhase θ j m|)
    (hhi : |conePhase θ j m| < LR) :
    4 * k1 + y < 4 * (k2 - k1) + m ∧ m + y + 4 * k1 < 8 * k2 := by
  rw [abs_conePhase] at hlo hhi
  have h9 : 9 ^ j ≤ 9 ^ k1 * 2 ^ (4 * (k2 - k1)) := by
    have e : 9 ^ j = 9 ^ k1 * 9 ^ (j - k1) := by rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_le_mul_left _ ?_
    calc 9 ^ (j - k1) ≤ 16 ^ (j - k1) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 16 ^ (k2 - k1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (4 * (k2 - k1)) := by rw [pow_mul]; norm_num
  constructor
  · have hlt : |θ| * ((144 ^ k1 * 2 ^ y : ℕ) : ℝ) < |θ| * ((9 ^ j * 2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [← mul_assoc, ← mul_assoc]; exact lt_of_lt_of_le h1 hlo
    have hN := nat_lt_of_theta hθ hlt
    rw [pow144] at hN
    have hN2 : 9 ^ k1 * 2 ^ (4 * k1 + y) < 9 ^ k1 * 2 ^ (4 * (k2 - k1) + m) := by
      calc 9 ^ k1 * 2 ^ (4 * k1 + y) < 9 ^ j * 2 ^ m := hN
        _ ≤ 9 ^ k1 * 2 ^ (4 * (k2 - k1)) * 2 ^ m := Nat.mul_le_mul_right _ h9
        _ = 9 ^ k1 * 2 ^ (4 * (k2 - k1) + m) := by ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (Nat.lt_of_mul_lt_mul_left hN2)
  · have hlt : |θ| * ((9 ^ j * 2 ^ (m + y) : ℕ) : ℝ) < |θ| * ((144 ^ k2 : ℕ) : ℝ) := by
      push_cast
      have h2y : (0 : ℝ) < 2 ^ y := by positivity
      calc |θ| * (9 ^ j * 2 ^ (m + y)) = (|θ| * 9 ^ j * 2 ^ m) * 2 ^ y := by ring
        _ < LR * 2 ^ y := mul_lt_mul_of_pos_right hhi h2y
        _ ≤ |θ| * 144 ^ k2 := h2
    have hN := nat_lt_of_theta hθ hlt
    rw [pow144'] at hN
    have hk : 9 ^ k1 ≤ 9 ^ j := Nat.pow_le_pow_right (by norm_num) hj1.le
    have e : 9 ^ k2 = 9 ^ k1 * 9 ^ (k2 - k1) := by rw [← pow_add]; congr 1; omega
    have h16 : 9 ^ (k2 - k1) ≤ 2 ^ (4 * (k2 - k1)) := by
      calc 9 ^ (k2 - k1) ≤ 16 ^ (k2 - k1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (4 * (k2 - k1)) := by rw [pow_mul]; norm_num
    have hN2 : 9 ^ k1 * 2 ^ (m + y) < 9 ^ k1 * 2 ^ (4 * (k2 - k1) + 4 * k2) := by
      calc 9 ^ k1 * 2 ^ (m + y) ≤ 9 ^ j * 2 ^ (m + y) := Nat.mul_le_mul_right _ hk
        _ < 9 ^ k2 * 2 ^ (4 * k2) := hN
        _ = 9 ^ k1 * 9 ^ (k2 - k1) * 2 ^ (4 * k2) := by rw [e]
        _ ≤ 9 ^ k1 * 2 ^ (4 * (k2 - k1)) * 2 ^ (4 * k2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16)
        _ = 9 ^ k1 * 2 ^ (4 * (k2 - k1) + 4 * k2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (Nat.lt_of_mul_lt_mul_left hN2)
    omega

/-! ## Levels, depths and the kill set -/

/-- The levels `L i = 2^{ℓ i} ε`. -/
noncomputable def levL (ℓ : ℕ → ℕ) (i : ℕ) : ℝ := 2 ^ ℓ i * epsW

/-- The depths `η i = 2^{-(G + ℓ i + 4 + D i)}`. -/
noncomputable def depη (G : ℕ) (ℓ D : ℕ → ℕ) (i : ℕ) : ℝ := (1 / 2) ^ (G + ℓ i + 4 + D i)

/-- **The kill set**: early exits at `k1`, late exits at `k2`, deep round starts between. -/
def killSet (θ : ℝ) (G k1 k2 R : ℕ) (ℓ D : ℕ → ℕ) (k B : ℕ) : Prop :=
  (k = k1 ∧ epsW ≤ |conePhase θ k B|) ∨ (k = k2 ∧ |conePhase θ k B| < levL ℓ R) ∨
    (k1 < k ∧ k < k2 ∧ ∃ i < R, DeepIn θ (jumpR G * levL ℓ i) (depη G ℓ D i) (k, B))

theorem levL_pos (ℓ : ℕ → ℕ) (i : ℕ) : 0 < levL ℓ i := by
  unfold levL; have := epsW_pos; positivity

theorem levL_mono {ℓ : ℕ → ℕ} (hℓ : Monotone ℓ) {i j : ℕ} (h : i ≤ j) : levL ℓ i ≤ levL ℓ j := by
  unfold levL
  have := epsW_pos
  have : (2 : ℝ) ^ ℓ i ≤ 2 ^ ℓ j := pow_le_pow_right₀ (by norm_num) (hℓ h)
  gcongr

theorem depη_pos (G : ℕ) (ℓ D : ℕ → ℕ) (i : ℕ) : 0 < depη G ℓ D i := by
  unfold depη; positivity

theorem depη_lt {G : ℕ} (hG : 6 ≤ G) (ℓ : ℕ → ℕ) {D : ℕ → ℕ} (hD : ∀ i, 1 ≤ D i) (i : ℕ) :
    depη G ℓ D i < epsW := by
  unfold depη epsW
  have : (1 / 2 : ℝ) ^ (G + ℓ i + 4 + D i) ≤ (1 / 2) ^ 11 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hD i; omega)
  have h11 : (1 / 2 : ℝ) ^ 11 < 1 / 2 ^ 10 := by norm_num
  linarith

/-- The level step: `g³ L i ε ≤ L (i+1) η i` when `ℓ (i+1) = 4G + 2ℓ i + D i + 4`. -/
theorem levL_grow {G : ℕ} {ℓ D : ℕ → ℕ} (i : ℕ) (hℓ : ℓ (i + 1) = 4 * G + 2 * ℓ i + D i + 4) :
    jumpR G ^ 3 * levL ℓ i * epsW ≤ levL ℓ (i + 1) * depη G ℓ D i := by
  have hε := epsW_pos
  have e1 : (2 : ℝ) ^ ℓ (i + 1) * (1 / 2) ^ (G + ℓ i + 4 + D i) = 2 ^ (3 * G + ℓ i) := by
    rw [hℓ, show 4 * G + 2 * ℓ i + D i + 4 = (3 * G + ℓ i) + (G + ℓ i + 4 + D i) by ring,
      pow_add (2 : ℝ) (3 * G + ℓ i), mul_assoc, ← mul_pow]
    norm_num
  have h729 : 729 * epsW ≤ 1 := by unfold epsW; norm_num
  calc jumpR G ^ 3 * levL ℓ i * epsW = (729 * epsW) * (epsW * 2 ^ (3 * G + ℓ i)) := by
        unfold jumpR levL; ring
    _ ≤ 1 * (epsW * 2 ^ (3 * G + ℓ i)) :=
        mul_le_mul_of_nonneg_right h729 (by positivity)
    _ = levL ℓ (i + 1) * depη G ℓ D i := by
        unfold levL depη
        rw [one_mul, show (2 : ℝ) ^ ℓ (i + 1) * epsW * (1 / 2) ^ (G + ℓ i + 4 + D i) =
          epsW * ((2 : ℝ) ^ ℓ (i + 1) * (1 / 2) ^ (G + ℓ i + 4 + D i)) by ring, e1]

/-- The shell bound `X = g L i ≤ 2^{G + ℓ i + 4}`. -/
theorem jumpR_levL_le (G : ℕ) (ℓ : ℕ → ℕ) (i : ℕ) :
    jumpR G * levL ℓ i ≤ ((2 ^ (G + ℓ i + 4) : ℕ) : ℝ) := by
  unfold jumpR levL epsW
  have hP : (0 : ℝ) < 2 ^ G * 2 ^ ℓ i := by positivity
  have e : ((2 ^ (G + ℓ i + 4) : ℕ) : ℝ) = 16 * (2 ^ G * 2 ^ ℓ i) := by
    push_cast; rw [pow_add, pow_add]; ring
  rw [e]
  have e2 : (9 : ℝ) * 2 ^ G * (2 ^ ℓ i * (1 / 2 ^ 10)) = (9 / 1024) * (2 ^ G * 2 ^ ℓ i) := by ring
  rw [e2]
  linarith

/-- The separation condition of `card_deep_le`. -/
theorem sep_cond (G : ℕ) (ℓ D : ℕ → ℕ) (i : ℕ) :
    (jumpR G * levL ℓ i / epsD + 1) * depη G ℓ D i * 2 ^ D i ≤ 1 := by
  have hε : (0 : ℝ) < epsD := by unfold epsD; positivity
  have e : jumpR G * levL ℓ i / epsD = 9 * 2 ^ (G + ℓ i) := by
    unfold jumpR levL; rw [← epsD_eq, pow_add, div_eq_iff hε.ne']; ring
  rw [e]
  have h1 : (9 : ℝ) * 2 ^ (G + ℓ i) + 1 ≤ 2 ^ (G + ℓ i + 4) := by
    rw [pow_add (2 : ℝ) (G + ℓ i) 4]
    have : (1 : ℝ) ≤ 2 ^ (G + ℓ i) := one_le_pow₀ (by norm_num)
    linarith
  have h2 : depη G ℓ D i * 2 ^ D i = (1 / 2) ^ (G + ℓ i + 4) := by
    unfold depη
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [mul_assoc, h2]
  calc ((9 : ℝ) * 2 ^ (G + ℓ i) + 1) * (1 / 2) ^ (G + ℓ i + 4)
      ≤ 2 ^ (G + ℓ i + 4) * (1 / 2) ^ (G + ℓ i + 4) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-! ## The bound for given parameters -/

/-- **The deep-run decay for given parameters.** -/
theorem cosF_le_params {θ : ℝ} (hθ : θ ≠ 0) {n G R y k1 k2 : ℕ} {ℓ D : ℕ → ℕ}
    (hG : 6 ≤ G) (hD : ∀ i, 1 ≤ D i) (hℓ0 : ℓ 0 = 0)
    (hℓ : ∀ i, ℓ (i + 1) = 4 * G + 2 * ℓ i + D i + 4)
    (hθε : |θ| < epsW)
    (h1 : |θ| * 144 ^ k1 * 2 ^ y < epsW)
    (h2 : levL ℓ R * 2 ^ y ≤ |θ| * 144 ^ k2)
    (h12 : k1 ≤ k2) (h2n : k2 ≤ n) (hy : 2 ≤ y)
    (hμ : 2 * (G : ℝ) ^ 2 * (1 / 2) ^ G * k2 ≤ 1) :
    cosF n θ ≤ (1 - gamW / 4) ^ R + n * tailP G + 20 * k1 / (y : ℝ) ^ 2 +
      20 * k2 / ((y : ℝ) - 1) ^ 2 +
      ∑ i ∈ range R, (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) /
        (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) := by
  classical
  have hε := epsW_pos
  have hℓmono : Monotone ℓ := monotone_nat_of_le_succ fun i => by rw [hℓ i]; omega
  set S := killSet θ G k1 k2 R ℓ D with hS
  -- the killed walk
  have hK : cosK θ S G n 0 0 ≤ (1 - gamW / 4) ^ R := by
    have hr := valK_rounds (θ := θ) (S := S) (G := G) (N := n) (k1 := k1) (k2 := k2) (R := R)
      (L := levL ℓ) (η := depη G ℓ D) h12 h2n
      (by unfold levL; rw [hℓ0, pow_zero, one_mul])
      (depη_pos G ℓ D) (fun i => (depη_lt hG ℓ hD i).le)
      (fun i _ => levL_grow i (hℓ i))
      (fun B hB => Or.inl ⟨rfl, hB⟩)
      (fun i hi B hB => Or.inr (Or.inl ⟨rfl, lt_of_lt_of_le hB (levL_mono hℓmono hi)⟩))
      (by
        intro i hi k hk1 hk2 B hlo hhi hnS
        by_contra hη
        push_neg at hη
        apply hnS
        refine Or.inr (Or.inr ⟨hk1, hk2, i, hi, ?_, hhi, hη⟩)
        rw [epsD_eq]
        have : epsW ≤ levL ℓ i := by
          unfold levL
          exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
        exact this.trans hlo)
      0 (Nat.zero_le _) 0
      (by
        have : conePhase θ 0 0 = θ := by unfold conePhase; simp
        rw [this]
        unfold levL; rw [hℓ0, pow_zero, one_mul]; exact hθε)
    unfold valK at hr
    simpa using hr
  -- the kill probability
  have hH := hitK_le_occupation S G n 0 0
  simp only [zero_add] at hH
  have hF := cosF_le_cosK_add_hitK θ S G n 0 0
  have hφ0 : conePhase θ 0 0 = θ := by unfold conePhase; simp
  rw [hφ0] at hF
  -- split the occupation into the three kill causes
  set A : ℕ → ℕ → ℝ := fun j m => if j = k1 ∧ epsW ≤ |conePhase θ j m| then 1 else 0
  set B' : ℕ → ℕ → ℝ := fun j m => if j = k2 ∧ |conePhase θ j m| < levL ℓ R then 1 else 0
  set T : ℕ → Finset (ℕ × ℕ) := fun i => ((Finset.Ioo k1 k2) ×ˢ (range (8 * k2))).filter
    (fun p => DeepIn θ (jumpR G * levL ℓ i) (depη G ℓ D i) p)
  set C : ℕ → ℕ → ℕ → ℝ := fun i j m => ∑ p ∈ T i, if j = p.1 ∧ m = p.2 then 1 else 0
  have hpt : ∀ j m, (if S j m then (1 : ℝ) else 0) ≤ A j m + B' j m + ∑ i ∈ range R, C i j m := by
    intro j m
    have hA0 : 0 ≤ A j m := by simp only [A]; split_ifs <;> norm_num
    have hB0 : 0 ≤ B' j m := by simp only [B']; split_ifs <;> norm_num
    have hC0 : ∀ i, 0 ≤ C i j m := fun i => Finset.sum_nonneg fun p _ => by
      split_ifs <;> norm_num
    have hCs : 0 ≤ ∑ i ∈ range R, C i j m := Finset.sum_nonneg fun i _ => hC0 i
    split_ifs with hSjm
    · rcases hSjm with ⟨hj, hm⟩ | ⟨hj, hm⟩ | ⟨hj1, hj2, i, hi, hdeep⟩
      · have : A j m = 1 := by simp only [A]; rw [if_pos ⟨hj, hm⟩]
        linarith
      · have : B' j m = 1 := by simp only [B']; rw [if_pos ⟨hj, hm⟩]
        linarith
      · -- the deep point lies in `T i`
        have hmem : (j, m) ∈ T i := by
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_range]
          refine ⟨⟨⟨hj1, hj2⟩, ?_⟩, hdeep⟩
          have hlo : epsW ≤ |conePhase θ j m| := by rw [← epsD_eq]; exact hdeep.1
          have hhi : |conePhase θ j m| < levL ℓ R := by
            refine lt_of_lt_of_le hdeep.2.1 ?_
            calc jumpR G * levL ℓ i ≤ jumpR G ^ 2 * levL ℓ i :=
                  jumpR_mul_le_sq G (levL_pos ℓ i).le
              _ ≤ jumpR G ^ 3 * levL ℓ i * epsW / depη G ℓ D i := by
                  rw [le_div_iff₀ (depη_pos G ℓ D i)]
                  have := depη_lt hG ℓ hD i
                  have h3 := jumpR_sq_mul_le_cube G (levL_pos ℓ i).le
                  calc jumpR G ^ 2 * levL ℓ i * depη G ℓ D i
                      ≤ jumpR G ^ 2 * levL ℓ i * epsW :=
                        mul_le_mul_of_nonneg_left this.le
                          (mul_nonneg (sq_nonneg _) (levL_pos ℓ i).le)
                    _ ≤ jumpR G ^ 3 * levL ℓ i * epsW := mul_le_mul_of_nonneg_right h3 hε.le
              _ ≤ levL ℓ (i + 1) := by
                  rw [div_le_iff₀ (depη_pos G ℓ D i)]; exact levL_grow i (hℓ i)
              _ ≤ levL ℓ R := levL_mono hℓmono (by omega)
          have := (window_point hθ h1 h2 hj1 hj2 hlo hhi).2
          omega
        have : 1 ≤ C i j m := by
          simp only [C]
          have := Finset.single_le_sum (f := fun p : ℕ × ℕ =>
            if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) hmem
          simpa using this
        have : C i j m ≤ ∑ i ∈ range R, C i j m :=
          Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.mpr hi)
        linarith
    · linarith
  have hocc : ∑ j ∈ range (n + 1), lawE G j (fun m => if S j m then 1 else 0) ≤
      ∑ j ∈ range (n + 1), lawE G j (A j) + ∑ j ∈ range (n + 1), lawE G j (B' j) +
        ∑ i ∈ range R, ∑ j ∈ range (n + 1), lawE G j (C i j) := by
    rw [Finset.sum_comm (s := range R), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    calc lawE G j (fun m => if S j m then 1 else 0)
        ≤ lawE G j (fun m => A j m + B' j m + ∑ i ∈ range R, C i j m) := lawE_mono G j _ _ (hpt j)
      _ = lawE G j (A j) + lawE G j (B' j) + ∑ i ∈ range R, lawE G j (C i j) := by
          rw [lawE_add, lawE_add, lawE_finset_sum]
  -- early exits
  have hA : ∑ j ∈ range (n + 1), lawE G j (A j) ≤ 20 * k1 / (y : ℝ) ^ 2 := by
    rw [Finset.sum_eq_single k1]
    · calc lawE G k1 (A k1) ≤ lawE G k1
            (fun m => if (y : ℝ) ≤ |(m : ℝ) - muG G * k1| then 1 else 0) := by
            refine lawE_mono G k1 _ _ fun m => ?_
            simp only [A, true_and]
            split_ifs with hm hy'
            · exact le_rfl
            · exfalso; apply hy'
              have hlt := e1_point hθ h1 hm
              have hlt' : ((4 * k1 + y : ℕ) : ℝ) < m := by exact_mod_cast hlt
              push_cast at hlt'
              have hmu := muG_le (show 3 ≤ G by omega)
              have hk : (0 : ℝ) ≤ k1 := Nat.cast_nonneg k1
              have hmk : muG G * k1 ≤ 4 * k1 := mul_le_mul_of_nonneg_right hmu hk
              rw [abs_of_nonneg (by linarith)]
              linarith
            · norm_num
            · exact le_rfl
        _ ≤ 20 * k1 / (y : ℝ) ^ 2 := lawE_cheb (by omega) k1 (by
            have : (2 : ℝ) ≤ y := by exact_mod_cast hy
            linarith)
    · intro j _ hj
      have : A j = fun _ => 0 := by funext m; simp only [A]; rw [if_neg (fun h => hj h.1)]
      rw [this, lawE_zero_fun]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- late exits
  have hB : ∑ j ∈ range (n + 1), lawE G j (B' j) ≤ 20 * k2 / ((y : ℝ) - 1) ^ 2 := by
    rw [Finset.sum_eq_single k2]
    · calc lawE G k2 (B' k2) ≤ lawE G k2
            (fun m => if (y : ℝ) - 1 ≤ |(m : ℝ) - muG G * k2| then 1 else 0) := by
            refine lawE_mono G k2 _ _ fun m => ?_
            simp only [B', true_and]
            split_ifs with hm hy'
            · exact le_rfl
            · exfalso; apply hy'
              have hlt := e2_point hθ h2 hm
              have hlt2 : m + y + 1 ≤ 4 * k2 := hlt
              have hlt' : ((m + y : ℕ) : ℝ) + 1 ≤ ((4 * k2 : ℕ) : ℝ) := by exact_mod_cast hlt2
              push_cast at hlt'
              have hmu := le_muG (show 3 ≤ G by omega)
              have hk : (0 : ℝ) ≤ k2 := Nat.cast_nonneg k2
              have h4 : muG G * k2 ≥ 4 * k2 - 1 := by
                have := mul_le_mul_of_nonneg_right hmu hk
                linarith
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith
            · norm_num
            · exact le_rfl
        _ ≤ 20 * k2 / ((y : ℝ) - 1) ^ 2 := by
            refine lawE_cheb (by omega) k2 ?_
            have : (2 : ℝ) ≤ y := by exact_mod_cast hy
            linarith
    · intro j _ hj
      have : B' j = fun _ => 0 := by funext m; simp only [B']; rw [if_neg (fun h => hj h.1)]
      rw [this, lawE_zero_fun]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- deep points
  have hC : ∀ i ∈ range R, ∑ j ∈ range (n + 1), lawE G j (C i j) ≤
      (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) /
        (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) := by
    intro i _
    have hsw : ∑ j ∈ range (n + 1), lawE G j (C i j) =
        ∑ p ∈ T i, lawE G p.1 (fun m => if m = p.2 then 1 else 0) := by
      calc ∑ j ∈ range (n + 1), lawE G j (C i j)
          = ∑ j ∈ range (n + 1), ∑ p ∈ T i,
              lawE G j (fun m => if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ => lawE_finset_sum G j (T i)
              (fun p m => if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0)
        _ = ∑ p ∈ T i, ∑ j ∈ range (n + 1),
              lawE G j (fun m => if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ p ∈ T i, lawE G p.1 (fun m => if m = p.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp1 : p.1 < k2 := by
              simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hp
              exact hp.1.1.2
            exact sum_lawE_point G n p (by omega)
    rw [hsw]
    have hpt' : ∀ p ∈ T i, lawE G p.1 (fun m => if m = p.2 then 1 else 0) ≤
        1 / (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) := by
      intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hp
      have hp1 : k1 + 1 ≤ p.1 := hp.1.1.1
      refine (lawE_point_le G p.1 p.2 (by omega)).trans ?_
      have hle : ((k1 + 1 : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast hp1
      have hpos : 0 < √(2 * ((k1 + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have : √(2 * ((k1 + 1 : ℕ) : ℝ)) ≤ √(2 * (p.1 : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      gcongr
    have hcard : (T i).card ≤ (G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) := by
      have := card_deep_le (θ := θ) (X := jumpR G * levL ℓ i) (η := depη G ℓ D i)
        (Xn := 2 ^ (G + ℓ i + 4)) (D := D i) (W := 12 * (k2 - k1))
        (a₀ := 4 * k1 + y - 4 * (k2 - k1)) (depη_pos G ℓ D i)
        (by rw [epsD_eq]; exact depη_lt hG ℓ hD i) (jumpR_levL_le G ℓ i) (hD i) (sep_cond G ℓ D i)
        (T i) (by
          intro p hp
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo,
            Finset.mem_range] at hp
          refine ⟨hp.2, ?_⟩
          have hlo : epsW ≤ |conePhase θ p.1 p.2| := by rw [← epsD_eq]; exact hp.2.1
          have hhi : |conePhase θ p.1 p.2| < levL ℓ R := by
            refine lt_of_lt_of_le hp.2.2.1 ?_
            calc jumpR G * levL ℓ i ≤ jumpR G ^ 3 * levL ℓ i * epsW / depη G ℓ D i := by
                  rw [le_div_iff₀ (depη_pos G ℓ D i)]
                  have h1' := depη_lt hG ℓ hD i
                  have h3 := jumpR_sq_mul_le_cube G (levL_pos ℓ i).le
                  have h2' := jumpR_mul_le_sq G (levL_pos ℓ i).le
                  have hL := levL_pos ℓ i
                  calc jumpR G * levL ℓ i * depη G ℓ D i
                      ≤ jumpR G * levL ℓ i * epsW :=
                        mul_le_mul_of_nonneg_left h1'.le
                          (mul_nonneg (by linarith [one_le_jumpR G]) hL.le)
                    _ ≤ jumpR G ^ 3 * levL ℓ i * epsW :=
                        mul_le_mul_of_nonneg_right (h2'.trans h3) hε.le
              _ ≤ levL ℓ (i + 1) := by
                  rw [div_le_iff₀ (depη_pos G ℓ D i)]; exact levL_grow i (hℓ i)
              _ ≤ levL ℓ R := levL_mono hℓmono (by
                  have := Finset.mem_range.mp ‹i ∈ range R›; omega)
          have hw := window_point hθ h1 h2 hp.1.1.1 hp.1.1.2 hlo hhi
          obtain ⟨hw1, hw2⟩ := hw
          constructor <;> omega)
      rw [Nat.log_pow (by norm_num), show G + ℓ i + 4 + 1 = G + ℓ i + 5 by omega] at this
      exact this
    calc ∑ p ∈ T i, lawE G p.1 (fun m => if m = p.2 then 1 else 0)
        ≤ ∑ p ∈ T i, 1 / (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hpt'
      _ = (T i).card * (1 / (2 * √(2 * ((k1 + 1 : ℕ) : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) *
            (1 / (2 * √(2 * ((k1 + 1 : ℕ) : ℝ)))) := by
          gcongr
      _ = (((G + ℓ i + 5) ^ 2 * (12 * (k2 - k1) / D i + 1) : ℕ) : ℝ) /
            (2 * √(2 * ((k1 + 1 : ℕ) : ℝ))) := by ring
  have hCsum := Finset.sum_le_sum hC
  -- assemble
  calc cosF n θ ≤ cosK θ S G n 0 0 + hitK S G n 0 0 := hF
    _ ≤ (1 - gamW / 4) ^ R + (n * tailP G +
          ∑ j ∈ range (n + 1), lawE G j (fun m => if S j m then 1 else 0)) := by
        gcongr
    _ ≤ _ := by linarith

end NormalNumbers.ConjecturePoolCollatzFourier
