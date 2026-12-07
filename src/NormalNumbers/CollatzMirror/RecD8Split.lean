/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.RecDeepSplit

/-!
# The residue `RecD8`: its simple-root rung (lane G, lap 41)

A **height-generic simple-root count** (`card_roots_le_of_simpleAt`): if `c_1 = l·3^α` with
`3 ∤ l`, `3^{α+1} ∣ c_2`, `3^α ∣ c_3` and `3^{α+1} ∣ c_k` for `k ≥ 4`, then in each class mod 3 the
roots mod `3^{n+1}` are congruent mod `3^{n+1−α}`.  Only coefficient divisibilities are used, so
the lemma serves every simple-root rung of every stratum tower (`Lin6` at `α = M + 6`, `Lin7` at
`α = M + 7`, …).

Applied to the residue `RecD8` (shifted `Deep8`, `M = L + 1`): its pairs with `v_3 c_1 = M + 7`
(`RecD8Lin7`; the most frequent Newton type, `h = 7` at `k = 1`, in `zoom12.py`) carry `≤ 19683`
per level (`diskCollOf_recD8Lin7_le`).  The rest, `RecD8Deep` (`3^{M+8} ∣ c_1, c_2`,
`3^{M+7} ∣ c_3`), is the node `RecD8DeepBounded`; edge `recDeep8Bounded_of_deep`.

Probe `zoom13.py` (lap 41, `e = 27, 81`, 3.2M `eq` pairs each at `L = v − 2`): `c_3` cancels
(`v_3 c_3 ≥ M + 7`) on exactly half of `eq` (a sign condition on two unit parts mod 3); the
excess of `(c_4, c_5, c_6)` over the shape, `min(v_3 c_4 − M − 8, v_3 c_5 − M − 10,
v_3 c_6 − M − 12)`, is `≥ 1, ≥ 2, ≥ 3, ≥ 4` with frequencies about `5·10^{-2}`, `1.5·10^{-3}`,
`10^{-5}`–`10^{-4}`, `10^{-6}`: no deterministic cap, but each height step costs far less than the
`1/3` a count factor `3` allows.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### Height-generic simple-root count -/

theorem hasse_eval_dvd_of_coeff {F : ℤ[X]} {k t : ℕ} (h : ∀ j, k ≤ j → (3 : ℤ) ^ t ∣ F.coeff j)
    (s : ℤ) : (3 : ℤ) ^ t ∣ (hasseDeriv k F).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (h (n + k) (by omega)) _

/-- **Simple roots at height `α`, from coefficient divisibilities only.** -/
theorem card_roots_le_of_simpleAt {α : ℕ} {F : ℤ[X]} {l : ℤ} (hl : ¬ (3 : ℤ) ∣ l)
    (h1 : F.coeff 1 = l * 3 ^ α) (h2 : (3 : ℤ) ^ (α + 1) ∣ F.coeff 2)
    (h3 : (3 : ℤ) ^ α ∣ F.coeff 3) (hk : ∀ k, 4 ≤ k → (3 : ℤ) ^ (α + 1) ∣ F.coeff k) (n : ℕ) :
    ((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ))).card ≤
      3 * 3 ^ (n - (n + 1 - α)) := by
  -- `F' ≡ c_1` and `F^{[2]} ≡ c_2 mod 3^{α+1}` on the disk
  have hder : ∀ s : ℤ, (3 : ℤ) ^ (α + 1) ∣ F.derivative.eval s - F.coeff 1 := by
    intro s
    have : C ((3 : ℤ) ^ (α + 1)) ∣ F.derivative - C (F.coeff 1) := by
      refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
      rw [coeff_sub, coeff_derivative, coeff_C]
      rcases n with _ | n
      · simp
      · rw [if_neg (by omega), sub_zero]
        rcases n with _ | n
        · exact dvd_mul_of_dvd_left h2 _
        · rcases n with _ | n
          · have h3' : (3 : ℤ) ∣ ((((0 + 1 + 1 : ℕ)) : ℤ) + 1) := ⟨1, by norm_num⟩
            have := mul_dvd_mul h3 h3'
            rwa [← pow_succ] at this
          · exact dvd_mul_of_dvd_left (hk _ (by omega)) _
    have h := C_dvd_eval this s
    simpa using h
  have hh2 : ∀ s : ℤ, (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv 2 F).eval s - F.coeff 2 := by
    intro s
    have : C ((3 : ℤ) ^ (α + 1)) ∣ hasseDeriv 2 F - C (F.coeff 2) := by
      refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
      rw [coeff_sub, hasseDeriv_coeff, coeff_C]
      rcases n with _ | n
      · simp
      · rw [if_neg (by omega), sub_zero]
        rcases n with _ | n
        · have h3' : (3 : ℤ) ∣ (((0 + 1 + 2).choose 2 : ℕ) : ℤ) := ⟨1, by norm_num⟩
          have := mul_dvd_mul h3' h3
          rw [← pow_succ'] at this
          exact this
        · exact dvd_mul_of_dvd_right (hk _ (by omega)) _
    have h := C_dvd_eval this s
    simpa using h
  have hh3 : ∀ s : ℤ, (3 : ℤ) ^ α ∣ (hasseDeriv 3 F).eval s := by
    intro s
    refine hasse_eval_dvd_of_coeff (fun j hj => ?_) s
    rcases Nat.lt_or_ge j 4 with h | h
    · obtain rfl : j = 3 := by omega
      exact h3
    · exact dvd_trans (pow_dvd_pow 3 (by omega)) (hk j h)
  have hh4 : ∀ k, 4 ≤ k → ∀ s : ℤ, (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv k F).eval s :=
    fun k hk4 s => hasse_eval_dvd_of_coeff (fun j hj => hk j (by omega)) s
  have hclass : ∀ s s' : ℕ, (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ) →
      (3 : ℤ) ^ (n + 1) ∣ F.eval (s' : ℤ) → s % 3 = s' % 3 →
      s % 3 ^ (n + 1 - α) = s' % 3 ^ (n + 1 - α) := by
    intro s s' hs hs' hmod
    rcases Nat.lt_or_ge (n + 1) α with hn | hn
    · rw [show n + 1 - α = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one]
    obtain ⟨m, hm⟩ := hh2 (s : ℤ)
    obtain ⟨c', hc'⟩ := h2
    have h2' : (hasseDeriv 2 F).eval (s : ℤ) = 3 ^ α * (3 * (m + c')) := by
      linear_combination hm + hc'
    obtain ⟨w₃, hw₃⟩ := hh3 (s : ℤ)
    obtain ⟨H, hH⟩ := localCub_of_taylor F (s : ℤ) h2' hw₃ fun k hk4 => hh4 k hk4 (s : ℤ)
    obtain ⟨z, hz⟩ := hder (s : ℤ)
    have hlam : F.derivative.eval (s : ℤ) = 3 ^ α * (l + 3 * z) := by
      linear_combination hz + h1
    have hx : (3 : ℤ) ∣ (s' : ℤ) - s := ⟨((s' / 3 : ℕ) : ℤ) - ((s / 3 : ℕ) : ℤ), by omega⟩
    have hd := dvd_sub_of_linear_class hH ⟨m + c', rfl⟩ hlam (three_not_dvd_unit_add hl)
      hn hs hs' hx
    have : s ≡ s' [MOD 3 ^ (n + 1 - α)] := by
      rw [Nat.modEq_iff_dvd]
      have e : ((3 ^ (n + 1 - α) : ℕ) : ℤ) = (3 : ℤ) ^ (n + 1 - α) := by push_cast; rfl
      rw [e]; exact hd
    exact this
  refine (card_filter_le_three_classes _ n).trans ?_
  have hcl : ∀ ρ : ℕ, ((range (3 ^ n)).filter (fun s : ℕ => s % 3 = ρ ∧
      (3 : ℤ) ^ (n + 1) ∣ F.eval (s : ℤ))).card ≤ 3 ^ (n - (n + 1 - α)) := by
    intro ρ
    refine card_le_of_modEq_pow (fun s hs => (mem_filter.1 hs).1) ?_
    intro s hs s' hs'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hs'
    exact hclass s s' h2 h2' (h1.trans h1'.symm)
  have := hcl 0; have := hcl 1; have := hcl 2
  omega

/-! ### The residue split -/

/-- `RecD8` with `v_3 c_1 = M + 7` (the simple-root rung). -/
def RecD8Lin7 (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8 L e w w' ∧ ¬ (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e w w').coeff 1

/-- `RecD8` with `3^{M+8} ∣ c_1` (`M = L + 1`). -/
def RecD8Deep (L e : ℕ) (w w' : List ℕ) : Prop :=
  RecD8 L e w w' ∧ (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e w w').coeff 1

/-- The `Lin7` rung: at most `3^{M+7}` roots. -/
theorem diskCount_le_of_recD8Lin7 {L e n : ℕ} (he : 3 ^ (L + 2) ∣ e) {w w' : List ℕ}
    (hw : w.length = n) (hw' : w'.length = n) (h : RecD8Lin7 L e w w') :
    diskCount e n w w' ≤ 3 ^ (L + 8) := by
  obtain ⟨⟨hz, h17, h28, h37⟩, h18⟩ := h
  obtain ⟨hgen, -⟩ := rec_shape_of_zoomRec he hw hw' hz
  obtain ⟨l, hl, hl1⟩ := exists_unit_of_val h17 h18
  rw [diskCount_eq_card_pairPolyS]
  refine (card_roots_le_of_simpleAt (α := L + 1 + 7) hl hl1
    (dvd_trans (pow_dvd_pow 3 (by omega)) h28) h37 (fun k hk => ?_) n).trans ?_
  · have hm : 8 ≤ min (2 * k) (k + 7) := le_min (by omega) (by omega)
    exact dvd_trans (pow_dvd_pow 3 (by omega)) (hgen k)
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
/-- **The residue's simple-root rung carries at most `19683` per level.** -/
@[blueprint (title := "Zoom sub-recursion residue RecD8: its simple-root rung (v_3 c_1 = M + 7) carries at most 19683 per level")]
theorem diskCollOf_recD8Lin7_le {e L : ℕ} (he : 3 ^ (L + 2) ∣ e) (n : ℕ) :
    diskCollOf (RecD8Lin7 L) e n ≤ 19683 := by
  rcases le_or_gt n L with hnL | hLn
  · unfold diskCollOf
    rw [tsum_congr fun p => by
      rw [if_neg (fun h => by
        have := (zoomLevel_decomp (n := n) (by simp) (by simp) h.1.1.1).1; omega), mul_zero],
      tsum_zero]
    norm_num
  have hterm : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      wt p.1 * wt p.2 * (if RecD8Lin7 L e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      (3 : ℝ) ^ (L + 9) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hP : RecD8Lin7 L e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hP, if_pos (prefixEv_of_take_eq le_rfl hP.1.1.1.1), mul_one]
      have hc : (diskCount e n (List.ofFn p.1) (List.ofFn p.2) : ℝ) ≤ 3 ^ (L + 8) := by
        have := diskCount_le_of_recD8Lin7 (n := n) he (by simp) (by simp) hP
        exact_mod_cast this
      have h3 : (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n ≤
          3 ^ (L + 9) := by
        rw [div_le_iff₀ (by positivity), pow_succ, show L + 9 = L + 8 + 1 by ring, pow_succ]
        have : (0 : ℝ) < 3 ^ n := by positivity
        nlinarith
      calc wt p.1 * wt p.2 * ((3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) /
            3 ^ n) ≤ wt p.1 * wt p.2 * 3 ^ (L + 9) := mul_le_mul_of_nonneg_left h3 hw
        _ = _ := by ring
    · rw [if_neg hP, mul_zero]
      positivity
  unfold diskCollOf
  have hs2 : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (3 : ℝ) ^ (L + 9) * (wt p.1 * wt p.2 *
      (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))) :=
    (summable_wt_ite 1 (by norm_num) _).mul_left _
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (L + 9) * (wt p.1 * wt p.2 *
        (if PrefixEv AgreeStep 0 L (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)) :=
        Summable.tsum_le_tsum hterm (summable_stratum_term (RecD8Lin7 L e) e n) hs2
    _ = 3 ^ (L + 9) * prefixMass AgreeStep 0 L n := by rw [tsum_mul_left]; rfl
    _ ≤ 3 ^ (L + 9) * (1 / 3) ^ (L - 0) := by
        gcongr
        exact prefixMass_le AgreeStep 0 (by norm_num)
          (fun k _ l l' hl hl' => agreeStep_weight k l l' hl hl') n L hLn.le
    _ = 19683 := by
        rw [Nat.sub_zero, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num

open Classical in
theorem diskCollOf_recD8_le_split (L e n : ℕ) :
    diskCollOf (RecD8 L) e n ≤ diskCollOf (RecD8Lin7 L) e n + diskCollOf (RecD8Deep L) e n := by
  unfold diskCollOf
  have s1 := summable_stratum_term (RecD8Lin7 L e) e n
  have s2 := summable_stratum_term (RecD8Deep L e) e n
  rw [← Summable.tsum_add s1 s2]
  refine Summable.tsum_le_tsum (fun p => ?_) (summable_stratum_term (RecD8 L e) e n) (s1.add s2)
  have n1 := stratum_term_nonneg (RecD8Lin7 L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  have n2 := stratum_term_nonneg (RecD8Deep L e (List.ofFn p.1) (List.ofFn p.2)) e n p
  by_cases hz : RecD8 L e (List.ofFn p.1) (List.ofFn p.2)
  · rw [if_pos hz]
    by_cases h8 : (3 : ℤ) ^ (L + 1 + 8) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).coeff 1
    · rw [if_pos (show RecD8Deep L e _ _ from ⟨hz, h8⟩)]; linarith
    · rw [if_pos (show RecD8Lin7 L e _ _ from ⟨hz, h8⟩)]; linarith
  · rw [if_neg hz, mul_zero]; linarith

/-- **Open node (lap 41): the residue above its simple-root rung.**  `RecD8Deep`: sub-recursion
pairs with `3^{M+8} ∣ c_1, c_2`, `3^{M+7} ∣ c_3` (`M = L + 1`).  Newton types seen (`zoom12.py`):
`h = 7` at `k = 3` (`v_3 c_3 = M + 7`, a `Cubic8` rung: the `Cubic7` engine one height up, with
`c_4 ≥ M + 8` one above instead of two), `h = 8` at `k ≤ 4`, `h = 9` rare.  The tower has no
deterministic cap but decays fast (`zoom13.py`). -/
def RecD8DeepBounded : Prop :=
  ∃ C : ℝ, ∀ e n L : ℕ, 9 ∣ e → L + 2 ≤ e.factorization 3 →
    diskCollOf (RecD8Deep L) e n ≤ C * 3 ^ L

/-- **Edge (lap 41): the residue rests on its part above the simple-root rung.** -/
@[blueprint (title := "Zoom sub-recursion residue: RecDeep8Bounded follows from the bound above its simple-root rung")]
theorem recDeep8Bounded_of_deep (h : RecD8DeepBounded) : RecDeep8Bounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨19683 + |C|, fun e n L h9 hL => ?_⟩
  have he : 3 ^ (L + 2) ∣ e := (pow_dvd_pow 3 hL).trans (Nat.ordProj_dvd e 3)
  have h3L : (1 : ℝ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
  have h1 := diskCollOf_recD8_le_split L e n
  have h2 := diskCollOf_recD8Lin7_le he n
  have h4 := (hC e n L h9 hL).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have := abs_nonneg C
  nlinarith

end NormalNumbers.CollatzMirror.Sibling
