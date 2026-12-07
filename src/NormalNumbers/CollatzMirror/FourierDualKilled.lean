/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualWalk
import NormalNumbers.CollatzMirror.FourierDualApex

/-!
# The killed dual walk on the lattice

Lane G, lap 4.  Ingredient (1) of the plan for `DeepDecay` (`FourierDualWalk.lean`), in the
form actually used: no path expansion.  The walk `cosF` started at the phase `θ` visits the
lattice points `(k, B)` (time `k`, accumulated gap `B`), with phase `conePhase θ k B = θ 9^k 2^B`
(`conePhase_succ`).  For a set `S` of lattice points and a jump cap `G`:

* `cosK θ S G t k B`: the walk from `(k, B)` for `t` steps, killed (value `0`) on entering `S`
  and on any gap `b > G`.  The gap sum is finite.
* `hitK S G t k B`: the probability of being killed.

`cosF_le_cosK_add_hitK`: `cosF t (conePhase θ k B) ≤ cosK + hitK`.  So `cosF` is small once the
killed walk is small and the kill probability is small.

`lawE G j f` is the expectation of `f(b₁ + ⋯ + b_j)` over `j` capped Pascal gaps (a
sub-probability, finite sums), and `hitK_le_occupation` is the union bound
`hitK t k B ≤ t·P(b > G) + Σ_{j ≤ t} P(the walk is in S at time k + j)`.

`cosK_mono`: the killed walk decreases in `t`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-- The Pascal law `P(b) = (b - 1) 2^{-b}` of a gap. -/
noncomputable def pasP (b : ℕ) : ℝ := (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ)

theorem pasP_nonneg (b : ℕ) : 0 ≤ pasP b := by unfold pasP; positivity

/-- The tail `P(b > G) = (G + 1) 2^{-G}`. -/
noncomputable def tailP (G : ℕ) : ℝ := ((G : ℝ) + 1) * (1 / 2 : ℝ) ^ G

theorem tailP_nonneg (G : ℕ) : 0 ≤ tailP G := by unfold tailP; positivity

/-- The one-step weight of the walk at phase `x` (the cosine at `b = 3`). -/
noncomputable def stepW (x : ℝ) (b : ℕ) : ℝ := (1 / 2 : ℝ) ^ b * realWgt x b

theorem stepW_nonneg (x : ℝ) (b : ℕ) : 0 ≤ stepW x b :=
  mul_nonneg (by positivity) (realWgt_nonneg x b)

theorem stepW_le (x : ℝ) (b : ℕ) : stepW x b ≤ pasP b :=
  mul_le_mul_of_nonneg_left (realWgt_le x b) (by positivity)

theorem summable_pasP : Summable pasP := summable_pascal

/-- The capped Pascal mass is at most `1`. -/
theorem sum_pasP_le_one (G : ℕ) : ∑ b ∈ range (G + 1), pasP b ≤ 1 := by
  have := summable_pasP.sum_le_tsum (range (G + 1)) (fun b _ => pasP_nonneg b)
  unfold pasP at this ⊢
  rw [tsum_pascal] at this
  exact this

/-- The tail of the Pascal law past the cap. -/
theorem tsum_pasP_tail (G : ℕ) : ∑' b : ℕ, pasP (b + (G + 1)) = tailP G := by
  have h := tsum_pascal_tail G
  rw [← (summable_pascal_ind (G + 1)).sum_add_tsum_nat_add (G + 1)] at h
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [Finset.mem_range] at hi
    simp [show ¬ (G + 1 ≤ i) by omega])] at h
  rw [zero_add] at h
  unfold tailP pasP
  rw [← h]
  exact tsum_congr fun b => by rw [if_pos (by omega), mul_one]

/-- The lattice phase moves by `9·2^b`. -/
theorem conePhase_succ (θ : ℝ) (k B b : ℕ) :
    conePhase θ (k + 1) (B + b) = 9 * 2 ^ b * conePhase θ k B := by
  unfold conePhase
  rw [pow_succ, pow_add]
  ring

open Classical in
/-- **The killed walk.**  Value `0` on `S` and on gaps `b > G`. -/
noncomputable def cosK (θ : ℝ) (S : ℕ → ℕ → Prop) (G : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, B => if S k B then 0 else 1
  | t + 1, k, B => if S k B then 0 else
      ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * cosK θ S G t (k + 1) (B + b)

open Classical in
/-- **The kill probability.** -/
noncomputable def hitK (S : ℕ → ℕ → Prop) (G : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, B => if S k B then 1 else 0
  | t + 1, k, B => if S k B then 1 else
      ∑ b ∈ range (G + 1), pasP b * hitK S G t (k + 1) (B + b) + tailP G

theorem cosK_of_mem {θ : ℝ} {S : ℕ → ℕ → Prop} {G : ℕ} (t : ℕ) {k B : ℕ} (h : S k B) :
    cosK θ S G t k B = 0 := by
  rcases t with _ | t <;> simp [cosK, h]

theorem cosK_succ_of_not_mem {θ : ℝ} {S : ℕ → ℕ → Prop} {G : ℕ} (t : ℕ) {k B : ℕ}
    (h : ¬ S k B) : cosK θ S G (t + 1) k B =
      ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * cosK θ S G t (k + 1) (B + b) := by
  simp [cosK, h]

theorem cosK_zero_of_not_mem {θ : ℝ} {S : ℕ → ℕ → Prop} {G : ℕ} {k B : ℕ}
    (h : ¬ S k B) : cosK θ S G 0 k B = 1 := by
  simp [cosK, h]

theorem hitK_of_mem {S : ℕ → ℕ → Prop} {G : ℕ} (t : ℕ) {k B : ℕ} (h : S k B) :
    hitK S G t k B = 1 := by
  rcases t with _ | t <;> simp [hitK, h]

theorem hitK_succ_of_not_mem {S : ℕ → ℕ → Prop} {G : ℕ} (t : ℕ) {k B : ℕ} (h : ¬ S k B) :
    hitK S G (t + 1) k B =
      ∑ b ∈ range (G + 1), pasP b * hitK S G t (k + 1) (B + b) + tailP G := by
  simp [hitK, h]

theorem hitK_zero_of_not_mem {S : ℕ → ℕ → Prop} {G : ℕ} {k B : ℕ} (h : ¬ S k B) :
    hitK S G 0 k B = 0 := by
  simp [hitK, h]

/-- `0 ≤ cosK ≤ 1`. -/
theorem cosK_bounds (θ : ℝ) (S : ℕ → ℕ → Prop) (G : ℕ) :
    ∀ t k B, 0 ≤ cosK θ S G t k B ∧ cosK θ S G t k B ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro k B
    by_cases h : S k B
    · rw [cosK_of_mem 0 h]; exact ⟨le_rfl, zero_le_one⟩
    · rw [cosK_zero_of_not_mem h]; exact ⟨zero_le_one, le_rfl⟩
  | succ t ih =>
    intro k B
    by_cases h : S k B
    · rw [cosK_of_mem _ h]; exact ⟨le_rfl, zero_le_one⟩
    · rw [cosK_succ_of_not_mem t h]
      refine ⟨Finset.sum_nonneg fun b _ => mul_nonneg (stepW_nonneg _ _) (ih _ _).1, ?_⟩
      calc ∑ b ∈ range (G + 1), stepW (conePhase θ k B) b * cosK θ S G t (k + 1) (B + b)
          ≤ ∑ b ∈ range (G + 1), pasP b := by
            refine Finset.sum_le_sum fun b _ => ?_
            calc stepW (conePhase θ k B) b * cosK θ S G t (k + 1) (B + b)
                ≤ pasP b * 1 := mul_le_mul (stepW_le _ _) (ih _ _).2 (ih _ _).1
                  (pasP_nonneg b)
              _ = pasP b := mul_one _
        _ ≤ 1 := sum_pasP_le_one G

theorem cosK_nonneg (θ : ℝ) (S : ℕ → ℕ → Prop) (G t k B : ℕ) : 0 ≤ cosK θ S G t k B :=
  (cosK_bounds θ S G t k B).1

theorem cosK_le_one (θ : ℝ) (S : ℕ → ℕ → Prop) (G t k B : ℕ) : cosK θ S G t k B ≤ 1 :=
  (cosK_bounds θ S G t k B).2

theorem hitK_nonneg (S : ℕ → ℕ → Prop) (G : ℕ) : ∀ t k B, 0 ≤ hitK S G t k B := by
  intro t
  induction t with
  | zero =>
    intro k B
    by_cases h : S k B
    · rw [hitK_of_mem 0 h]; exact zero_le_one
    · rw [hitK_zero_of_not_mem h]
  | succ t ih =>
    intro k B
    by_cases h : S k B
    · rw [hitK_of_mem _ h]; exact zero_le_one
    · rw [hitK_succ_of_not_mem t h]
      exact add_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b) (ih _ _))
        (tailP_nonneg G)

/-- **The killed walk is monotone in time.** -/
theorem cosK_mono (θ : ℝ) (S : ℕ → ℕ → Prop) (G : ℕ) :
    ∀ t k B, cosK θ S G (t + 1) k B ≤ cosK θ S G t k B := by
  intro t
  induction t with
  | zero =>
    intro k B
    by_cases h : S k B
    · rw [cosK_of_mem _ h, cosK_of_mem _ h]
    · rw [cosK_zero_of_not_mem h]; exact cosK_le_one θ S G 1 k B
  | succ t ih =>
    intro k B
    by_cases h : S k B
    · rw [cosK_of_mem _ h, cosK_of_mem _ h]
    · rw [cosK_succ_of_not_mem _ h, cosK_succ_of_not_mem _ h]
      exact Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (ih _ _) (stepW_nonneg _ _)

theorem cosK_anti (θ : ℝ) (S : ℕ → ℕ → Prop) (G : ℕ) {t t' : ℕ} (h : t ≤ t') (k B : ℕ) :
    cosK θ S G t' k B ≤ cosK θ S G t k B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (cosK_mono θ S G (t + d) k B).trans (ih (by omega))

/-- **Killing costs at most the kill probability.** -/
theorem cosF_le_cosK_add_hitK (θ : ℝ) (S : ℕ → ℕ → Prop) (G : ℕ) :
    ∀ t k B, cosF t (conePhase θ k B) ≤ cosK θ S G t k B + hitK S G t k B := by
  intro t
  induction t with
  | zero =>
    intro k B
    rw [cosF_zero]
    by_cases h : S k B
    · rw [cosK_of_mem 0 h, hitK_of_mem 0 h]; norm_num
    · rw [cosK_zero_of_not_mem h, hitK_zero_of_not_mem h]; norm_num
  | succ t ih =>
    intro k B
    by_cases h : S k B
    · rw [cosK_of_mem _ h, hitK_of_mem _ h, zero_add]; exact cosF_le_one _ _
    rw [cosK_succ_of_not_mem t h, hitK_succ_of_not_mem t h, cosF_succ]
    set x := conePhase θ k B with hx
    have hsum := (cosF_bounds t x).2.2
    rw [← hsum.sum_add_tsum_nat_add (G + 1)]
    have hhead : ∑ b ∈ range (G + 1), (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x) ≤
        ∑ b ∈ range (G + 1), stepW x b * cosK θ S G t (k + 1) (B + b) +
          ∑ b ∈ range (G + 1), pasP b * hitK S G t (k + 1) (B + b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := ih (k + 1) (B + b)
      rw [conePhase_succ] at h1
      have hs := stepW_nonneg x b
      have hp := stepW_le x b
      have hh := hitK_nonneg S G t (k + 1) (B + b)
      calc (1 / 2 : ℝ) ^ b * realWgt x b * cosF t (9 * 2 ^ b * x)
          = stepW x b * cosF t (9 * 2 ^ b * x) := rfl
        _ ≤ stepW x b * (cosK θ S G t (k + 1) (B + b) + hitK S G t (k + 1) (B + b)) :=
            mul_le_mul_of_nonneg_left h1 hs
        _ ≤ stepW x b * cosK θ S G t (k + 1) (B + b) + pasP b * hitK S G t (k + 1) (B + b) := by
            rw [mul_add]; gcongr
    have htail : ∑' b : ℕ, (1 / 2 : ℝ) ^ (b + (G + 1)) * realWgt x (b + (G + 1)) *
        cosF t (9 * 2 ^ (b + (G + 1)) * x) ≤ tailP G := by
      rw [← tsum_pasP_tail G]
      refine ((summable_nat_add_iff (G + 1)).mpr hsum).tsum_le_tsum (fun b => ?_)
        ((summable_nat_add_iff (G + 1)).mpr summable_pasP)
      have hs := stepW_nonneg x (b + (G + 1))
      have hp := stepW_le x (b + (G + 1))
      calc (1 / 2 : ℝ) ^ (b + (G + 1)) * realWgt x (b + (G + 1)) *
            cosF t (9 * 2 ^ (b + (G + 1)) * x)
          = stepW x (b + (G + 1)) * cosF t (9 * 2 ^ (b + (G + 1)) * x) := rfl
        _ ≤ pasP (b + (G + 1)) * 1 := mul_le_mul hp (cosF_le_one _ _) (cosF_nonneg _ _)
            (pasP_nonneg _)
        _ = pasP (b + (G + 1)) := mul_one _
    linarith

/-! ## The capped gap law and the union bound -/

/-- The expectation of `f(b₁ + ⋯ + b_j)` over `j` capped Pascal gaps (sub-probability). -/
noncomputable def lawE (G : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | j + 1, f => ∑ b ∈ range (G + 1), pasP b * lawE G j (fun m => f (b + m))

theorem lawE_zero (G : ℕ) (f : ℕ → ℝ) : lawE G 0 f = f 0 := by rw [lawE]

theorem lawE_succ (G j : ℕ) (f : ℕ → ℝ) :
    lawE G (j + 1) f = ∑ b ∈ range (G + 1), pasP b * lawE G j (fun m => f (b + m)) := by
  rw [lawE]

theorem lawE_nonneg (G : ℕ) : ∀ j (f : ℕ → ℝ), (∀ m, 0 ≤ f m) → 0 ≤ lawE G j f := by
  intro j
  induction j with
  | zero => intro f hf; rw [lawE_zero]; exact hf 0
  | succ j ih =>
    intro f hf
    rw [lawE_succ]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b) (ih _ fun m => hf _)

theorem lawE_mono (G : ℕ) : ∀ j (f g : ℕ → ℝ), (∀ m, f m ≤ g m) → lawE G j f ≤ lawE G j g := by
  intro j
  induction j with
  | zero => intro f g h; rw [lawE_zero, lawE_zero]; exact h 0
  | succ j ih =>
    intro f g h
    rw [lawE_succ, lawE_succ]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih _ _ fun m => h _) (pasP_nonneg b)

theorem lawE_add (G : ℕ) : ∀ j (f g : ℕ → ℝ), lawE G j (fun m => f m + g m) =
    lawE G j f + lawE G j g := by
  intro j
  induction j with
  | zero => intro f g; simp [lawE_zero]
  | succ j ih =>
    intro f g
    simp only [lawE_succ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (fun m => f (b + m)) (fun m => g (b + m)), mul_add]

theorem lawE_const_mul (G : ℕ) : ∀ j (c : ℝ) (f : ℕ → ℝ), lawE G j (fun m => c * f m) =
    c * lawE G j f := by
  intro j
  induction j with
  | zero => intro c f; simp [lawE_zero]
  | succ j ih =>
    intro c f
    simp only [lawE_succ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih c (fun m => f (b + m))]
    ring

/-- The capped law has mass at most `1`. -/
theorem lawE_one_le (G : ℕ) : ∀ j, lawE G j (fun _ => 1) ≤ 1 := by
  intro j
  induction j with
  | zero => rw [lawE_zero]
  | succ j ih =>
    rw [lawE_succ]
    calc ∑ b ∈ range (G + 1), pasP b * lawE G j (fun _ => 1)
        ≤ ∑ b ∈ range (G + 1), pasP b * 1 :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ih (pasP_nonneg b)
      _ ≤ 1 := by simpa using sum_pasP_le_one G

open Classical in
/-- **The union bound**: the kill probability is at most the capped-jump tail per step plus the
expected number of visits to `S`. -/
theorem hitK_le_occupation (S : ℕ → ℕ → Prop) (G : ℕ) : ∀ t k B,
    hitK S G t k B ≤ t * tailP G +
      ∑ j ∈ range (t + 1), lawE G j (fun m => if S (k + j) (B + m) then 1 else 0) := by
  intro t
  induction t with
  | zero =>
    intro k B
    simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_range_one, lawE_zero, add_zero]
    by_cases h : S k B
    · rw [hitK_of_mem 0 h, if_pos h]
    · rw [hitK_zero_of_not_mem h, if_neg h]
  | succ t ih =>
    intro k B
    have hocc : ∀ j, 0 ≤ lawE G j (fun m => if S (k + j) (B + m) then (1 : ℝ) else 0) :=
      fun j => lawE_nonneg G j _ fun m => by split_ifs <;> norm_num
    by_cases h : S k B
    · rw [hitK_of_mem _ h, Finset.sum_range_succ', lawE_zero]
      simp only [add_zero, if_pos h]
      have := Finset.sum_nonneg fun j (_ : j ∈ range (t + 1)) => hocc (j + 1)
      have := tailP_nonneg G
      have : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * tailP G := by positivity
      linarith
    rw [hitK_succ_of_not_mem t h, Finset.sum_range_succ' _ (t + 1), lawE_zero]
    simp only [add_zero, if_neg h]
    -- the inner occupation sums assemble into the next time step
    have hstep : ∑ b ∈ range (G + 1), pasP b * hitK S G t (k + 1) (B + b) ≤
        t * tailP G + ∑ j ∈ range (t + 1),
          lawE G (j + 1) (fun m => if S (k + (j + 1)) (B + m) then 1 else 0) := by
      calc ∑ b ∈ range (G + 1), pasP b * hitK S G t (k + 1) (B + b)
          ≤ ∑ b ∈ range (G + 1), pasP b * (t * tailP G + ∑ j ∈ range (t + 1),
              lawE G j (fun m => if S (k + 1 + j) (B + b + m) then 1 else 0)) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _ _) (pasP_nonneg b)
        _ = (∑ b ∈ range (G + 1), pasP b) * (t * tailP G) + ∑ j ∈ range (t + 1),
              ∑ b ∈ range (G + 1), pasP b *
                lawE G j (fun m => if S (k + 1 + j) (B + b + m) then 1 else 0) := by
            rw [Finset.sum_mul]
            simp only [mul_add, Finset.mul_sum]
            rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ ≤ 1 * (t * tailP G) + ∑ j ∈ range (t + 1),
              lawE G (j + 1) (fun m => if S (k + (j + 1)) (B + m) then 1 else 0) := by
            gcongr
            · have := tailP_nonneg G; positivity
            · exact sum_pasP_le_one G
            · rw [lawE_succ]
              refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
              congr 2
              funext m
              rw [show k + 1 + j = k + (j + 1) by omega, add_assoc]
        _ = t * tailP G + ∑ j ∈ range (t + 1),
              lawE G (j + 1) (fun m => if S (k + (j + 1)) (B + m) then 1 else 0) := by
            rw [one_mul]
    push_cast
    linarith

end NormalNumbers.ConjecturePoolCollatzFourier
