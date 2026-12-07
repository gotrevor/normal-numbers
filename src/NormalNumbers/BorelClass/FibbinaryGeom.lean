/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.BlockDiscrepancy

/-!
# The fibbinary geometric-sum node, proved

Lane D, lap 2.

`BlockDiscrepancy.FibbinaryGeomSum β` asks for
`∑_{k ∈ F_ℓ} ∑_{0<h<Q} Q/(4 min(h, Q-h)) · (‖G_M(2h(k+1))‖ + ‖G_M(2hk)‖) ≪ Q (F M^β + M) (ℓ+2)²`
with `Q = 2^ℓ`, `F = fib (ℓ+2)` the number of `11`-free `ℓ`-bit words, and
`G_M(x) = ∑_{m<M} e(-x m / Q)`.  It holds for every `β` with `2 ≤ φ · 2^β`, i.e.
`β ≥ log₂(2/φ) = 1 - log₂ φ ≈ 0.306`, which is the value the numerics suggested.

**Mechanism (digit determination).**  Write `gcd(2h, Q) = 2^s` and split an `ℓ`-bit word
`k = k_lo + 2^t k_mid + 2^(t+J) k_hi` with `t = ℓ - s - J`.  If the residue of `2h(k+a)` mod `Q`
is within `Q/2^J` of `0`, then `k_lo` and `k_hi` determine `k` up to three choices
(`card_near_le`): the residue mod `Q/2^J` is fixed by `k_lo`, its top digit lies in
`{0, 1, 2^J - 1}`, and multiplication by `2h` is injective modulo `2^(ℓ-s)`.  A `11`-free `k`
has `11`-free `k_lo` and `k_hi`, so the count is `≤ 3 fib(t+2) fib(s+2) ≈ F φ^(-J)`, against
the `F 2^(-J)` of a random set.  Layer-cake over `J ≤ log₂ M` (`le_layer_sum`) then costs
`∑_J 2^J F φ^(-J) ≈ F (2/φ)^(log₂ M) = F M^(1 - log₂ φ)`.

No equidistribution of fibbinary numbers in residue classes is needed: the bound is uniform
in `h`, and the weights `1/min(h, Q-h)` cost one logarithm.
-/

namespace NormalNumbers.BorelClass.FibbinaryGeom

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy

/-! ### `11`-free words: low and high digits -/

lemma card_freeWords (ℓ : ℕ) : (freeWords ℓ).card = Nat.fib (ℓ + 2) := by
  unfold freeWords; convert card_free_words ℓ

lemma mem_freeWords {ℓ k : ℕ} :
    k ∈ freeWords ℓ ↔ k < 2 ^ ℓ ∧ ∀ i, i + 1 < ℓ → ¬ (k.testBit i ∧ k.testBit (i + 1)) := by
  classical
  unfold freeWords
  simp only [Finset.mem_filter, Finset.mem_range]

lemma mod_mem_freeWords {ℓ t k : ℕ} (htℓ : t ≤ ℓ) (hk : k ∈ freeWords ℓ) :
    k % 2 ^ t ∈ freeWords t := by
  rw [mem_freeWords] at hk ⊢
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi h => hk.2 i (by omega) ?_⟩
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2.2⟩

lemma div_mem_freeWords {ℓ m k : ℕ} (hk : k ∈ freeWords ℓ) :
    k / 2 ^ m ∈ freeWords (ℓ - m) := by
  rw [mem_freeWords] at hk ⊢
  refine ⟨?_, fun i hi h => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc k < 2 ^ ℓ := hk.1
      _ ≤ 2 ^ (ℓ - m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h
    exact hk.2 (i + m) (by omega) (by rwa [show i + 1 + m = i + m + 1 by ring] at h)

/-! ### The key count -/

/-- Distance from the residue of `x` mod `Q` to `0`. -/
def dist0 (Q x : ℕ) : ℕ := min (x % Q) (Q - x % Q)

/-- **Digit determination.**  If `gcd(2h, 2^ℓ) = 2^s` and `s + J ≤ ℓ`, at most
`3 fib(ℓ-s-J+2) fib(s+2)` of the `11`-free `ℓ`-bit words `k` put `2h(k+a)` within `2^ℓ/2^J` of
`0` modulo `2^ℓ`. -/
theorem card_near_le (ℓ s J h a : ℕ) (hg : Nat.gcd (2 * h) (2 ^ ℓ) = 2 ^ s) (hsJ : s + J ≤ ℓ) :
    ((freeWords ℓ).filter fun k => dist0 (2 ^ ℓ) (2 * h * (k + a)) * 2 ^ J ≤ 2 ^ ℓ).card ≤
      3 * (Nat.fib (ℓ - s - J + 2) * Nat.fib (s + 2)) := by
  classical
  set t := ℓ - s - J with ht
  set Q := 2 ^ ℓ with hQ
  set P := 2 ^ (ℓ - J) with hP
  set S := (freeWords ℓ).filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q with hSdef
  have hQP : Q = 2 ^ J * P := by rw [hQ, hP, ← pow_add]; congr 1; omega
  have hP0 : 0 < P := by positivity
  have hQ0 : 0 < Q := by positivity
  have hPt : P = 2 ^ s * 2 ^ t := by rw [hP, ← pow_add]; congr 1; omega
  have hPQ : P ∣ Q := ⟨2 ^ J, by rw [hQP, mul_comm]⟩
  let f : ℕ → ℕ × ℕ := fun k => (k % 2 ^ t, k / 2 ^ (t + J))
  have hmaps : ∀ k ∈ S, f k ∈ freeWords t ×ˢ freeWords s := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).1
    refine Finset.mem_product.mpr ⟨mod_mem_freeWords (by omega) hk', ?_⟩
    have := div_mem_freeWords (m := t + J) hk'
    rwa [show ℓ - (t + J) = s by omega] at this
  have hfib : ∀ p ∈ freeWords t ×ˢ freeWords s, (S.filter fun k => f k = p).card ≤ 3 := by
    intro p _
    let g : ℕ → ℕ := fun k => (2 * h * (k + a)) % Q / P
    have hgmaps : ∀ k ∈ S.filter (fun k => f k = p),
        g k ∈ ({0, 1, 2 ^ J - 1} : Finset ℕ) := by
      intro k hk
      have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hrQ : (2 * h * (k + a)) % Q < Q := Nat.mod_lt _ hQ0
      simp only [dist0] at hd
      simp only [g, Finset.mem_insert, Finset.mem_singleton]
      generalize (2 * h * (k + a)) % Q = r at hd hrQ ⊢
      have hA : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      rcases min_choice r (Q - r) with hm | hm <;> rw [hm] at hd
      · have hrP : r ≤ P := by
          have h' : r * 2 ^ J ≤ P * 2 ^ J := by rw [mul_comm P, ← hQP]; exact hd
          exact Nat.le_of_mul_le_mul_right h' (by positivity)
        have : r / P ≤ 1 := Nat.div_le_of_le_mul (by omega)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
      · have hrP : Q - r ≤ P := by
          have h' : (Q - r) * 2 ^ J ≤ P * 2 ^ J := by rw [mul_comm P, ← hQP]; exact hd
          exact Nat.le_of_mul_le_mul_right h' (by positivity)
        right; right
        apply Nat.div_eq_of_lt_le
        · obtain ⟨B, hB⟩ : ∃ B, 2 ^ J = B + 1 := ⟨2 ^ J - 1, by omega⟩
          rw [hB] at hQP
          rw [show 2 ^ J - 1 = B by omega]
          rw [hQP] at hrP
          have : (B + 1) * P = B * P + P := by ring
          omega
        · rw [show 2 ^ J - 1 + 1 = 2 ^ J by omega, ← hQP]; exact hrQ
    have hinj : Set.InjOn g (S.filter fun k => f k = p) := by
      intro k1 hk1 k2 hk2 hgk
      have hf1 := (Finset.mem_filter.mp hk1).2
      have hf2 := (Finset.mem_filter.mp hk2).2
      have hlo : k1 % 2 ^ t = k2 % 2 ^ t := congrArg Prod.fst (hf1.trans hf2.symm)
      have hhi : k1 / 2 ^ (t + J) = k2 / 2 ^ (t + J) := congrArg Prod.snd (hf1.trans hf2.symm)
      have hmodP : (2 * h * (k1 + a)) % Q % P = (2 * h * (k2 + a)) % Q % P := by
        rw [Nat.mod_mod_of_dvd _ hPQ, Nat.mod_mod_of_dvd _ hPQ]
        have h1 : k1 ≡ k2 [MOD 2 ^ t] := hlo
        have h2 : 2 * h * k1 ≡ 2 * h * k2 [MOD 2 * h * 2 ^ t] := Nat.ModEq.mul_left' (2 * h) h1
        have hdvd : P ∣ 2 * h * 2 ^ t := by
          rw [hPt]; exact Nat.mul_dvd_mul_right (hg ▸ Nat.gcd_dvd_left _ _) _
        have h3 := (Nat.ModEq.of_dvd hdvd h2).add_right (2 * h * a)
        rw [mul_add, mul_add]
        exact h3
      have hgk' : (2 * h * (k1 + a)) % Q / P = (2 * h * (k2 + a)) % Q / P := hgk
      have hr : (2 * h * (k1 + a)) % Q = (2 * h * (k2 + a)) % Q := by
        calc (2 * h * (k1 + a)) % Q
            = P * ((2 * h * (k1 + a)) % Q / P) + (2 * h * (k1 + a)) % Q % P :=
              (Nat.div_add_mod _ P).symm
          _ = P * ((2 * h * (k2 + a)) % Q / P) + (2 * h * (k2 + a)) % Q % P := by
              rw [hgk', hmodP]
          _ = _ := Nat.div_add_mod _ P
      have hmQ : 2 * h * k1 ≡ 2 * h * k2 [MOD Q] := by
        have : 2 * h * k1 + 2 * h * a ≡ 2 * h * k2 + 2 * h * a [MOD Q] := by
          unfold Nat.ModEq; rw [← mul_add, ← mul_add]; exact hr
        exact Nat.ModEq.add_right_cancel' _ this
      have hc := Nat.ModEq.cancel_left_div_gcd hQ0 hmQ
      have hgcd : Q / Nat.gcd Q (2 * h) = 2 ^ (t + J) := by
        rw [Nat.gcd_comm, hg, hQ, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
      rw [hgcd] at hc
      have hc' : k1 % 2 ^ (t + J) = k2 % 2 ^ (t + J) := hc
      calc k1 = 2 ^ (t + J) * (k1 / 2 ^ (t + J)) + k1 % 2 ^ (t + J) := (Nat.div_add_mod _ _).symm
        _ = 2 ^ (t + J) * (k2 / 2 ^ (t + J)) + k2 % 2 ^ (t + J) := by rw [hhi, hc']
        _ = k2 := Nat.div_add_mod _ _
    calc (S.filter fun k => f k = p).card ≤ ({0, 1, 2 ^ J - 1} : Finset ℕ).card :=
          Finset.card_le_card_of_injOn g hgmaps hinj
      _ ≤ 3 := Finset.card_le_three
  calc S.card ≤ 3 * (freeWords t ×ˢ freeWords s).card :=
        Finset.card_le_mul_card_image_of_maps_to hmaps 3 hfib
    _ = _ := by rw [Finset.card_product, card_freeWords, card_freeWords]

/-! ### Layer cake -/

/-- `min(2^L, Q/(2d))` is at most `∑_{J ≤ L, d 2^J ≤ Q} 2^J`. -/
lemma le_layer_sum (Q d : ℕ) (hd : d ≤ Q) (y : ℝ) (L : ℕ) (h1 : y ≤ 2 ^ L)
    (h2 : 0 < d → y ≤ Q / (2 * d)) :
    y ≤ ∑ J ∈ range (L + 1), if d * 2 ^ J ≤ Q then (2 : ℝ) ^ J else 0 := by
  induction L generalizing y with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, if_pos hd]
    simpa using h1
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ J ∈ range (L + 1), (if d * 2 ^ J ≤ Q then (2 : ℝ) ^ J else 0) :=
      Finset.sum_nonneg fun J _ => by split_ifs <;> positivity
    by_cases hc : d * 2 ^ (L + 1) ≤ Q
    · rw [if_pos hc]; linarith
    · rw [if_neg hc, add_zero]
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp at hc
        · exact h
      refine ih y ?_ h2
      have hy := h2 hd0
      push_neg at hc
      have hcR : (Q : ℝ) < d * 2 ^ (L + 1) := by exact_mod_cast hc
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      have : (Q : ℝ) / (2 * d) ≤ 2 ^ L := by
        rw [div_le_iff₀ (by positivity)]; rw [pow_succ] at hcR; nlinarith
      linarith

/-- One geometric sum, layer by layer. -/
lemma norm_geom_layer (Q M L x : ℕ) (hQ : 0 < Q) (hML : M ≤ 2 ^ L) :
    ‖∑ m ∈ range M, ee (-(x : ℝ) * m / Q)‖ ≤
      ∑ J ∈ range (L + 1), if dist0 Q x * 2 ^ J ≤ Q then (2 : ℝ) ^ J else 0 := by
  set w := x % Q with hw
  have hwQ : w < Q := Nat.mod_lt _ hQ
  have heq : ∀ m : ℕ, ee (-(x : ℝ) * m / Q) = ee (-((w : ℝ) * m / Q)) := by
    intro m
    obtain ⟨c, hc⟩ : ∃ c, x = w + Q * c := ⟨_, (Nat.mod_add_div _ _).symm⟩
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [show -(x : ℝ) * m / Q = -((w : ℝ) * m / Q) + ((-(c : ℤ) * m : ℤ) : ℝ) by
      rw [hc]; push_cast; field_simp; ring]
    rw [ee_add, ee_intCast, mul_one]
  simp_rw [heq]
  refine le_layer_sum Q (dist0 Q x) (by unfold dist0; omega) _ L ?_ ?_
  · exact (norm_geom_le_card Q M w).trans (by exact_mod_cast hML)
  · intro hd
    have hw0 : 0 < w := by unfold dist0 at hd; rw [← hw] at hd; omega
    exact norm_geom_le Q M w hw0 hwQ

/-! ### Fibonacci and the golden ratio -/

open Real in
lemma fib_succ_le_goldenRatio_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ goldenRatio ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp only [zero_add, pow_one]
      exact one_lt_goldenRatio.le
    · have h1 : (Nat.fib (n + 2) : ℝ) ≤ goldenRatio ^ (n + 1) := ih (n + 1) (by omega)
      have h2 : (Nat.fib (n + 1) : ℝ) ≤ goldenRatio ^ n := ih n (by omega)
      have e : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      have hp : goldenRatio ^ (n + 2) = goldenRatio ^ n + goldenRatio ^ (n + 1) := by
        rw [pow_add, goldenRatio_sq, pow_succ]; ring
      show (Nat.fib (n + 3) : ℝ) ≤ goldenRatio ^ (n + 2)
      rw [e, hp]; push_cast; linarith

open Real in
lemma goldenRatio_pow_le_fib (n : ℕ) : goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have h := fib_succ_sub_goldenConj_mul_fib n
  have e : (Nat.fib (n + 2) : ℝ) = Nat.fib n + Nat.fib (n + 1) := by
    rw [Nat.fib_add_two]; push_cast; ring
  have hψ1 := neg_one_lt_goldenConj
  have hψ0 := goldenConj_neg
  have hf : (0 : ℝ) ≤ Nat.fib n := by positivity
  rw [e, ← h]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ goldenConj + 1) hf]

/-- `fib(a+1) fib(b+1) ≤ fib(a+b+1)`. -/
lemma fib_mul_fib_le (a b : ℕ) : Nat.fib (a + 1) * Nat.fib (b + 1) ≤ Nat.fib (a + b + 1) := by
  rw [Nat.fib_add]; omega

/-! ### One step `h`, all `11`-free `k` -/

open Real in
/-- **Per step.**  For `gcd(2h, 2^ℓ) = 2^s` and `M ≤ 2^L`, the geometric sums along the
`11`-free `k` cost `3 (ℓ+1) φ² F (2^β)^L + 6 · 2^s · 2^L`. -/
theorem sum_free_norm_geom_le (ℓ M L h a s : ℕ) (hML : M ≤ 2 ^ L)
    (hg : Nat.gcd (2 * h) (2 ^ ℓ) = 2 ^ s) (hsℓ : s ≤ ℓ) (β : ℝ)
    (hβ : 2 ≤ goldenRatio * 2 ^ β) :
    ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * (k + a) : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ ≤
      3 * (ℓ + 1) * goldenRatio ^ 2 * Nat.fib (ℓ + 2) * ((2 : ℝ) ^ β) ^ L +
        6 * (2 : ℝ) ^ s * 2 ^ L := by
  classical
  set Q := 2 ^ ℓ with hQ
  have hQ0 : 0 < Q := by positivity
  set F := freeWords ℓ
  have hφ0 := goldenRatio_pos
  have hb1 : (1 : ℝ) ≤ 2 ^ β := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_left hc hφ0
    linarith [goldenRatio_lt_two]
  -- layer cake, then swap
  have hlayer := Finset.sum_le_sum fun k (_ : k ∈ F) =>
    norm_geom_layer Q M L (2 * h * (k + a)) hQ0 hML
  refine hlayer.trans ?_
  rw [Finset.sum_comm]
  have hcount : ∀ J ∈ range (L + 1),
      ∑ k ∈ F, (if dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q then (2 : ℝ) ^ J else 0) ≤
        (if J ≤ ℓ then 3 * goldenRatio ^ 2 * Nat.fib (ℓ + 2) * ((2 : ℝ) ^ β) ^ L else 0) +
          3 * (2 : ℝ) ^ s * 2 ^ J := by
    intro J hJ
    have hJL : J ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hJs : s + J ≤ ℓ
    · have hc := card_near_le ℓ s J h a hg hJs
      have hfm := fib_mul_fib_le (ℓ - s - J + 1) (s + 1)
      rw [show ℓ - s - J + 1 + (s + 1) + 1 = (ℓ - J + 2) + 1 by omega] at hfm
      have hc' : ((F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q).card : ℝ) ≤
          3 * goldenRatio ^ (ℓ - J + 2) := by
        have : (F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q).card ≤
            3 * Nat.fib (ℓ - J + 2 + 1) := hc.trans (Nat.mul_le_mul_left 3 hfm)
        calc _ ≤ (3 * Nat.fib (ℓ - J + 2 + 1) : ℝ) := by exact_mod_cast this
          _ ≤ _ := by gcongr; exact fib_succ_le_goldenRatio_pow _
      rw [if_pos (by omega)]
      have hkey : (2 : ℝ) ^ J * goldenRatio ^ (ℓ - J) ≤ goldenRatio ^ ℓ * ((2 : ℝ) ^ β) ^ L := by
        calc (2 : ℝ) ^ J * goldenRatio ^ (ℓ - J) ≤ (goldenRatio * 2 ^ β) ^ J * goldenRatio ^ (ℓ - J) := by
              gcongr
          _ = goldenRatio ^ ℓ * ((2 : ℝ) ^ β) ^ J := by
              rw [mul_pow, mul_comm (goldenRatio ^ J), mul_assoc, ← pow_add,
                show J + (ℓ - J) = ℓ by omega]
              ring
          _ ≤ goldenRatio ^ ℓ * ((2 : ℝ) ^ β) ^ L := by gcongr
      have hF := goldenRatio_pow_le_fib ℓ
      have e2 : goldenRatio ^ (ℓ - J + 2) = goldenRatio ^ (ℓ - J) * goldenRatio ^ 2 := pow_add _ _ _
      have hpos : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ s * 2 ^ J := by positivity
      calc ((F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q).card : ℝ) * 2 ^ J
          ≤ 3 * goldenRatio ^ (ℓ - J + 2) * 2 ^ J := by gcongr
        _ = 3 * goldenRatio ^ 2 * ((2 : ℝ) ^ J * goldenRatio ^ (ℓ - J)) := by rw [e2]; ring
        _ ≤ 3 * goldenRatio ^ 2 * (goldenRatio ^ ℓ * ((2 : ℝ) ^ β) ^ L) := by gcongr
        _ ≤ 3 * goldenRatio ^ 2 * (Nat.fib (ℓ + 2) * ((2 : ℝ) ^ β) ^ L) := by gcongr
        _ ≤ _ := by linarith
    · -- `J` past `ℓ - s`: only the residue `0` survives, use depth `ℓ - s`
      have hsub : (F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q) ⊆
          (F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ (ℓ - s) ≤ Q) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, le_trans ?_ hk.2⟩
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hc := card_near_le ℓ s (ℓ - s) h a hg (by omega)
      rw [show ℓ - s - (ℓ - s) + 2 = 2 by omega, Nat.fib_two, one_mul] at hc
      have hfs := fib_add_two_le_two_pow s
      have hcard : ((F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q).card : ℝ) ≤
          3 * (2 : ℝ) ^ s := by
        have := (Finset.card_le_card hsub).trans (hc.trans (Nat.mul_le_mul_left 3 hfs))
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤ if J ≤ ℓ then 3 * goldenRatio ^ 2 * Nat.fib (ℓ + 2) *
          ((2 : ℝ) ^ β) ^ L else 0 := by
        split_ifs <;> positivity
      calc ((F.filter fun k => dist0 Q (2 * h * (k + a)) * 2 ^ J ≤ Q).card : ℝ) * 2 ^ J
          ≤ 3 * (2 : ℝ) ^ s * 2 ^ J := by gcongr
        _ ≤ _ := le_add_of_nonneg_left h0
  refine (Finset.sum_le_sum hcount).trans ?_
  rw [Finset.sum_add_distrib]
  have hA : ∑ J ∈ range (L + 1), (if J ≤ ℓ then 3 * goldenRatio ^ 2 * Nat.fib (ℓ + 2) *
      ((2 : ℝ) ^ β) ^ L else 0) ≤ (ℓ + 1) * (3 * goldenRatio ^ 2 * Nat.fib (ℓ + 2) *
      ((2 : ℝ) ^ β) ^ L) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((range (L + 1)).filter (· ≤ ℓ)).card ≤ ℓ + 1 := by
      calc ((range (L + 1)).filter (· ≤ ℓ)).card ≤ (range (ℓ + 1)).card := by
            apply Finset.card_le_card
            intro J hJ
            simp only [Finset.mem_filter, Finset.mem_range] at hJ ⊢
            omega
        _ = ℓ + 1 := Finset.card_range _
    gcongr
    exact_mod_cast this
  have hB : ∑ J ∈ range (L + 1), 3 * (2 : ℝ) ^ s * 2 ^ J ≤ 6 * (2 : ℝ) ^ s * 2 ^ L := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    rw [pow_succ]
    have : (0 : ℝ) ≤ 2 ^ s := by positivity
    have : (0 : ℝ) ≤ 2 ^ L := by positivity
    norm_num
    nlinarith
  linarith

/-! ### The node -/

open Real in
/-- **`FibbinaryGeomSum β` holds for every `β ≥ log₂(2/φ) ≈ 0.306`.**  Axiom-clean target;
see the module docstring for the mechanism. -/
theorem fibbinaryGeomSum_of_le (β : ℝ) (hβ0 : 0 ≤ β) (hβ : 2 ≤ goldenRatio * 2 ^ β) :
    FibbinaryGeomSum β := by
  refine ⟨3 * goldenRatio ^ 2 * 2 ^ β + 24, fun ℓ M hM => ?_⟩
  set Q := 2 ^ ℓ with hQdef
  have hQ0 : 0 < Q := by positivity
  have hQR : ((Q : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by simp [hQdef]
  set L := Nat.log 2 M + 1 with hLdef
  have hML : M ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) M).le
  have hL2 : (2 : ℝ) ^ L ≤ 2 * M := by
    have := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have : 2 ^ L ≤ 2 * M := by rw [hLdef, pow_succ]; omega
    exact_mod_cast this
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  set A : ℝ := 3 * (ℓ + 1) * goldenRatio ^ 2 * F * ((2 : ℝ) ^ β) ^ L with hA
  have hφ0 := goldenRatio_pos
  have hA0 : 0 ≤ A := by positivity
  rw [Finset.sum_comm]
  have hper : ∀ h ∈ (range Q).erase 0,
      ∑ k ∈ freeWords ℓ, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
        (‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / (Q : ℕ))‖ +
          ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (Q : ℕ))‖) ≤
      (Q : ℝ) / 4 * (2 * A * ((1 : ℝ) / (min h (Q - h) : ℕ)) +
        12 * 2 ^ L * ((Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ))) := by
    intro h hh
    obtain ⟨s, hsℓ, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right (2 * h) Q)
    have h1 := sum_free_norm_geom_le ℓ M L h 1 s hML hs hsℓ β hβ
    have h0 := sum_free_norm_geom_le ℓ M L h 0 s hML hs hsℓ β hβ
    simp only [add_zero] at h0
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hm : (0 : ℝ) < (min h (Q - h) : ℕ) := by
      obtain ⟨h0', hQh⟩ := Finset.mem_erase.mp hh
      have := Finset.mem_range.mp hQh
      exact_mod_cast (by omega : 0 < min h (Q - h))
    rw [hs]
    have hsum := add_le_add h1 h0
    set m : ℝ := ((min h (Q - h) : ℕ) : ℝ)
    have hQpos : (0 : ℝ) ≤ Q := by positivity
    calc (Q : ℝ) / (4 * m) * (∑ k ∈ freeWords ℓ,
          ‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / (Q : ℕ))‖ +
          ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (Q : ℕ))‖)
        ≤ (Q : ℝ) / (4 * m) * (2 * A + 12 * (2 : ℝ) ^ s * 2 ^ L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine hsum.trans (le_of_eq ?_)
          rw [hA]; ring
      _ = _ := by push_cast; field_simp
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS1 := sum_one_div_min_le Q hQ0
  have hS2 := sum_gcd_div_min_le Q hQ0
  have hτ : (Q.divisors.card : ℝ) = ℓ + 1 := by
    rw [hQdef, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    push_cast; ring
  rw [hτ] at hS2
  have hlog : 1 + Real.log Q ≤ ℓ + 1 := by
    rw [hQR, Real.log_pow]
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  have hlog0 : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  -- `(2^β)^L ≤ 2^β M^β`
  have hpow : ((2 : ℝ) ^ β) ^ L ≤ 2 ^ β * (M : ℝ) ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hL2 hβ0
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have hF0 : 0 ≤ F := by positivity
  have hMβ : 0 ≤ (M : ℝ) ^ β := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hb0 : (0 : ℝ) ≤ 2 ^ β := by positivity
  have hS1' : ∑ h ∈ (range Q).erase 0, (1 : ℝ) / (min h (Q - h) : ℕ) ≤ 2 * (ℓ + 1) := by
    linarith
  have hS2' : ∑ h ∈ (range Q).erase 0, (Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ) ≤
      4 * (ℓ + 1) * (ℓ + 1) := by
    calc _ ≤ _ := hS2
      _ ≤ 4 * (ℓ + 1) * (ℓ + 1) := by gcongr
  have hAle : A ≤ 3 * (ℓ + 1) * goldenRatio ^ 2 * F * (2 ^ β * (M : ℝ) ^ β) := by
    rw [hA]; gcongr
  have hQ' : (0 : ℝ) ≤ Q := by positivity
  rw [hQR] at hQ' ⊢
  have hφ2 : 0 ≤ goldenRatio ^ 2 := by positivity
  calc (2 : ℝ) ^ ℓ / 4 * (2 * A * ∑ h ∈ (range Q).erase 0, (1 : ℝ) / (min h (Q - h) : ℕ) +
        12 * 2 ^ L * ∑ h ∈ (range Q).erase 0, (Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ))
      ≤ (2 : ℝ) ^ ℓ / 4 * (2 * (3 * (ℓ + 1) * goldenRatio ^ 2 * F * (2 ^ β * (M : ℝ) ^ β)) *
          (2 * (ℓ + 1)) + 12 * (2 * M) * (4 * (ℓ + 1) * (ℓ + 1))) := by
        gcongr
      _ = (2 : ℝ) ^ ℓ * (ℓ + 1) ^ 2 * (3 * goldenRatio ^ 2 * 2 ^ β * (F * (M : ℝ) ^ β) + 24 * M) := by
        ring
      _ ≤ (2 : ℝ) ^ ℓ * (ℓ + 2) ^ 2 * ((3 * goldenRatio ^ 2 * 2 ^ β + 24) * (F * (M : ℝ) ^ β + M)) := by
        have e1 : ((ℓ : ℝ) + 1) ^ 2 ≤ ((ℓ : ℝ) + 2) ^ 2 := by nlinarith
        have hx : 0 ≤ F * (M : ℝ) ^ β := by positivity
        have ha : 0 ≤ 3 * goldenRatio ^ 2 * 2 ^ β := by positivity
        have e2 : 3 * goldenRatio ^ 2 * 2 ^ β * (F * (M : ℝ) ^ β) + 24 * M ≤
            (3 * goldenRatio ^ 2 * 2 ^ β + 24) * (F * (M : ℝ) ^ β + M) := by nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2 (by positivity)
          (by positivity)
      _ = _ := by ring

open Real in
lemma two_le_goldenRatio_mul_rpow_third : 2 ≤ goldenRatio * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hx : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hφ : (3 / 2 : ℝ) ≤ goldenRatio := by
    have h5 : (2 : ℝ) ≤ √5 := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [goldenRatio]; linarith
  have h3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by
    have h := goldenRatio_sq
    linear_combination (goldenRatio + 1) * h
  have : (2 : ℝ) ^ 3 ≤ (goldenRatio * 2 ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow, hx, h3]; nlinarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp this

/-- **The node at `β = 1/3`.** -/
theorem fibbinaryGeomSum_third : FibbinaryGeomSum (1 / 3) :=
  fibbinaryGeomSum_of_le _ (by norm_num) two_le_goldenRatio_mul_rpow_third

/-- **The progression discrepancies along the `11`-free cells**, unconditionally. -/
theorem fibbinaryAPDiscrepancy_third : FibbinaryAPDiscrepancy (1 / 3) :=
  fibbinaryAPDiscrepancy_of_geomSum fibbinaryGeomSum_third


/-! ### Bookkeeping: from the node to a count -/

open Classical in
/-- **The `11`-free count from the progression node.**  For `D < M²`, main term
`F M (M+1) / 2^ℓ` plus `C (F M^β + M) (ℓ+2)²`. -/
theorem prefixFree_card_le_of_AP {β : ℝ} (hAP : FibbinaryAPDiscrepancy β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M : ℕ, 1 ≤ M →
      (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
        Nat.fib (ℓ + 2) * M * (M + 1) / 2 ^ ℓ +
          C * (Nat.fib (ℓ + 2) * (M : ℝ) ^ β + M) * (ℓ + 2) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := hAP
  refine ⟨max C 0, le_max_right _ _, fun ℓ M hM => ?_⟩
  have h4 : (4 : ℕ) ^ ℓ = (2 ^ ℓ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hset : ((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)) =
      (range (M ^ 2)).filter fun D => Nat.sqrt (D * (2 ^ ℓ) ^ 2) % 2 ^ ℓ ∈ freeWords ℓ := by
    refine Finset.filter_congr fun D _ => ?_
    rw [prefixFree_iff_word, ← h4, mem_freeWords]
    exact ⟨fun h => ⟨Nat.mod_lt _ (by positivity), h⟩, fun h => h.2⟩
  rw [hset]
  have hQ : 0 < 2 ^ ℓ := by positivity
  have hdisc := card_cells_le_disc (2 ^ ℓ) M hQ (freeWords ℓ) (Finset.filter_subset _ _)
  rw [card_freeWords] at hdisc
  have hb := hC ℓ M hM
  have hQ2 : (0 : ℝ) < ((2 : ℝ) ^ ℓ) ^ 2 := by positivity
  refine hdisc.trans ?_
  push_cast
  gcongr
  rw [div_le_iff₀ hQ2]
  set W : ℝ := (Nat.fib (ℓ + 2) * (M : ℝ) ^ β + M) * ((ℓ : ℝ) + 2) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  calc _ ≤ _ := hb
    _ = C * (((2 : ℝ) ^ ℓ) ^ 2 * W) := by rw [hW]; ring
    _ ≤ max C 0 * (((2 : ℝ) ^ ℓ) ^ 2 * W) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := by rw [hW]; ring

/-- `(n+1)² ≤ K rⁿ` for any `r > 1`. -/
lemma sq_le_const_mul_pow (r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 ≤ K * r ^ n := by
  obtain ⟨B, hB⟩ :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).isBoundedUnder_le.bddAbove_range
  have hB0 : 0 ≤ B := by
    have := hB ⟨0, rfl⟩; simpa using this
  refine ⟨4 * B + 1, fun n => ?_⟩
  have hb : (n : ℝ) ^ 2 / r ^ n ≤ B := hB ⟨n, rfl⟩
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hr.le
  rw [div_le_iff₀ (by positivity)] at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

open Real in
lemma goldenRatio_le_162 : goldenRatio ≤ 1.62 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  rw [goldenRatio]; nlinarith

open Real in
lemma goldenRatio_ge_16 : 1.6 ≤ goldenRatio := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  rw [goldenRatio]; nlinarith

open Real in
/-- `φ^10 ≤ 2^7`, i.e. `log₂ φ ≤ 0.7`. -/
lemma goldenRatio_pow_ten_le : goldenRatio ^ 10 ≤ 2 ^ 7 := by
  have h := goldenRatio_mul_fib_succ_add_fib 9
  have e10 : Nat.fib (9 + 1) = 55 := by decide
  have e9 : Nat.fib 9 = 34 := by decide
  rw [e10, e9] at h
  rw [show (10 : ℕ) = 9 + 1 from rfl, ← h]
  push_cast
  linarith [goldenRatio_le_162]

open Real in
/-- `2 ≤ φ 2^(5/16)`, i.e. `5/16 ≥ log₂(2/φ)`. -/
lemma two_le_goldenRatio_mul_rpow_five_sixteenths :
    2 ≤ goldenRatio * (2 : ℝ) ^ (5 / 16 : ℝ) := by
  have hx : ((2 : ℝ) ^ (5 / 16 : ℝ)) ^ 16 = 2 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h := goldenRatio_mul_fib_succ_add_fib 15
  have e16 : Nat.fib (15 + 1) = 987 := by decide
  have e15 : Nat.fib 15 = 610 := by decide
  rw [e16, e15] at h
  have h16 : goldenRatio ^ 16 ≥ 2 ^ 11 := by
    rw [show (16 : ℕ) = 15 + 1 from rfl, ← h]; push_cast; linarith [goldenRatio_ge_16]
  have : (2 : ℝ) ^ 16 ≤ (goldenRatio * 2 ^ (5 / 16 : ℝ)) ^ 16 := by
    rw [mul_pow, hx]; nlinarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp this

/-- **The progression node at `β = 5/16`.** -/
theorem fibbinaryAPDiscrepancy_five_sixteenths : FibbinaryAPDiscrepancy (5 / 16) :=
  fibbinaryAPDiscrepancy_of_geomSum
    (fibbinaryGeomSum_of_le _ (by norm_num) two_le_goldenRatio_mul_rpow_five_sixteenths)

open Real in
/-- **Unconditionally**, the non-square `D < X` whose `√D` has no `11` in its first
`⅚ log₂ X` binary digits number `O(X^(3/4))`.

Compare `BlockDiscrepancy.deepPrefixNonsquare_block` (depth `¾ log₂ X`, exponent `25/32`) and
`SqrtMoment.deepPrefixNonsquare_of_xiao` (depth `¾ log₂ X`, exponent `13/16`, conditional).
The method's sharp value is `(1 + (log₂ φ)²)/2 ≈ 0.7408` at depth `≈ 0.847 log₂ X`; the
random model predicts `X^(1 - 0.306 A)` at depth `A log₂ X` for every `A`. -/
theorem deepPrefixNonsquare_five_sixths :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 5 / 6) (3 / 4) := by
  classical
  obtain ⟨C, hC0, hC⟩ := prefixFree_card_le_of_AP fibbinaryAPDiscrepancy_five_sixteenths
  set r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr16 : r ^ 16 = 2 ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr2 : r ≤ 2 := by
    rw [hr]
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r hr1
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; linarith
  have hφ1 := one_lt_goldenRatio
  have hφ2 := goldenRatio_lt_two
  have hφ20 : goldenRatio ^ 20 ≤ 2 ^ 14 := by
    calc goldenRatio ^ 20 = (goldenRatio ^ 10) ^ 2 := by ring
      _ ≤ (2 ^ 7) ^ 2 := by gcongr; exact goldenRatio_pow_ten_le
      _ = 2 ^ 14 := by norm_num
  obtain ⟨C₁, hC₁⟩ : ∃ c : ℝ, c = 6 * goldenRatio * 2 ^ 24 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ c : ℝ, c = C * (goldenRatio ^ 20 * r ^ 15 * 484 * K + 2 ^ 12 * 484 * K) :=
    ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₁ + C₂, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  set L := Nat.log 2 X
  set ℓ := L * 5 / 6
  set n := L / 24
  have hL1 : 24 * n ≤ L := by omega
  have hL2 : L < 24 * (n + 1) := by omega
  have hℓ1 : 20 * n ≤ ℓ := by omega
  have hℓ3 : ℓ + 1 ≤ 20 * n + 20 := by omega
  have hℓ4 : ℓ + 2 ≤ 22 * (n + 1) := by omega
  have hXlow : 2 ^ (24 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) hL1).trans (Nat.pow_log_le_self 2 hX0)
  have hXhigh : X < 2 ^ (24 * n + 24) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  set s := Nat.sqrt X
  set M := s + 1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hXM : X ≤ M ^ 2 := (sqrt_succ_facts X (by omega)).1
  have hMM : M * (M + 1) ≤ 6 * X := (sqrt_succ_facts X (by omega)).2
  have hsM : M ≤ 2 ^ (12 * (n + 1)) := by
    have : s < 2 ^ (12 * (n + 1)) := by
      by_contra hc
      push_neg at hc
      have h2 := Nat.mul_le_mul hc hc
      rw [← pow_add, show 12 * (n + 1) + 12 * (n + 1) = 24 * n + 24 by ring] at h2
      have hsX : s * s ≤ X := Nat.sqrt_le X
      omega
    omega
  -- the count
  have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
      (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
  have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans
    (hC ℓ M (by omega))
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := fib_succ_le_goldenRatio_pow (ℓ + 1)
  have hF0 : 0 ≤ F := by positivity
  -- `φ^ℓ 2^(6n) ≤ 2^ℓ`
  have hφℓ : goldenRatio ^ ℓ * 2 ^ (6 * n) ≤ (2 : ℝ) ^ ℓ := by
    obtain ⟨j, hj⟩ : ∃ j, ℓ = 20 * n + j := ⟨ℓ - 20 * n, by omega⟩
    rw [hj, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    have a : (goldenRatio ^ 20) ^ n ≤ ((2 : ℝ) ^ 14) ^ n := pow_le_pow_left₀ (by positivity) hφ20 n
    have b : goldenRatio ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hφ2.le j
    calc (goldenRatio ^ 20) ^ n * goldenRatio ^ j * ((2 : ℝ) ^ 6) ^ n
        ≤ ((2 : ℝ) ^ 14) ^ n * 2 ^ j * ((2 : ℝ) ^ 6) ^ n := by gcongr
      _ = ((2 : ℝ) ^ 20) ^ n * 2 ^ j := by
          rw [mul_right_comm, ← mul_pow]; norm_num
  -- main term
  have hMMR : (M : ℝ) * (M + 1) ≤ 6 * 2 ^ 24 * (2 : ℝ) ^ (24 * n) := by
    have h1 := Nat.cast_le (α := ℝ).mpr hMM
    have h2 := Nat.cast_le (α := ℝ).mpr hXhigh.le
    push_cast at h1 h2
    calc (M : ℝ) * (M + 1) ≤ 6 * X := h1
      _ ≤ 6 * 2 ^ (24 * n + 24) := by linarith
      _ = 6 * 2 ^ 24 * (2 : ℝ) ^ (24 * n) := by rw [pow_add]; ring
  have hmain : F * M * (M + 1) / 2 ^ ℓ ≤ C₁ * (2 : ℝ) ^ (18 * n) := by
    rw [div_le_iff₀ (by positivity)]
    calc F * M * (M + 1) = F * (M * (M + 1)) := by ring
      _ ≤ goldenRatio ^ (ℓ + 1) * (6 * 2 ^ 24 * (2 : ℝ) ^ (24 * n)) :=
          mul_le_mul hFφ hMMR (by positivity) (by positivity)
      _ = 6 * goldenRatio * 2 ^ 24 * (goldenRatio ^ ℓ * 2 ^ (6 * n)) * (2 : ℝ) ^ (18 * n) := by
          rw [pow_succ, show 24 * n = 6 * n + 18 * n by ring, pow_add]; ring
      _ ≤ 6 * goldenRatio * 2 ^ 24 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (18 * n) := by gcongr
      _ = C₁ * (2 : ℝ) ^ (18 * n) * 2 ^ ℓ := by rw [hC₁]; ring
  -- error term
  have hMβ : (M : ℝ) ^ (5 / 16 : ℝ) ≤ r ^ (15 * (n + 1)) := by
    have e : ((2 : ℝ) ^ (12 * (n + 1))) ^ (5 / 16 : ℝ) = r ^ (15 * (n + 1)) := by
      rw [hr, ← Real.rpow_natCast (2 : ℝ) (12 * (n + 1)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsM) (by norm_num)
  have hlog : ((ℓ : ℝ) + 2) ^ 2 ≤ 484 * (K * r ^ n) := by
    have h1 : (ℓ : ℝ) + 2 ≤ 22 * ((n : ℝ) + 1) := by exact_mod_cast hℓ4
    calc ((ℓ : ℝ) + 2) ^ 2 ≤ (22 * ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = 484 * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 484 * (K * r ^ n) := by gcongr; exact hK n
  have hFφ' : F ≤ goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n := by
    calc F ≤ goldenRatio ^ (ℓ + 1) := hFφ
      _ ≤ goldenRatio ^ (20 * n + 20) := pow_le_pow_right₀ hφ1.le hℓ3
      _ = goldenRatio ^ 20 * (goldenRatio ^ 20) ^ n := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n := by gcongr
  have hrn : r ^ (16 * n) = (2 : ℝ) ^ (4 * n) := by rw [pow_mul, hr16, ← pow_mul]
  have hE1 : F * (M : ℝ) ^ (5 / 16 : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤
      goldenRatio ^ 20 * r ^ 15 * 484 * K * (2 : ℝ) ^ (18 * n) := by
    calc F * (M : ℝ) ^ (5 / 16 : ℝ) * ((ℓ : ℝ) + 2) ^ 2
        ≤ (goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n) * r ^ (15 * (n + 1)) * (484 * (K * r ^ n)) := by
          gcongr
      _ = goldenRatio ^ 20 * r ^ 15 * 484 * K * (((2 : ℝ) ^ 14) ^ n * r ^ (16 * n)) := by
          rw [show 15 * (n + 1) = 15 * n + 15 by ring, show 16 * n = 15 * n + n by ring,
            pow_add, pow_add]; ring
      _ = goldenRatio ^ 20 * r ^ 15 * 484 * K * (2 : ℝ) ^ (18 * n) := by
          rw [hrn, ← pow_mul, ← pow_add]; congr 2; ring
  have hE2 : (M : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤ 2 ^ 12 * 484 * K * (2 : ℝ) ^ (18 * n) := by
    have hM' : (M : ℝ) ≤ 2 ^ 12 * (2 : ℝ) ^ (12 * n) := by
      have := Nat.cast_le (α := ℝ).mpr hsM
      push_cast at this
      rw [show 12 * (n + 1) = 12 * n + 12 by ring, pow_add] at this; linarith
    have hrn' : r ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hr0.le hr2 n
    calc (M : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤ (2 ^ 12 * (2 : ℝ) ^ (12 * n)) * (484 * (K * 2 ^ n)) := by
          gcongr
          calc ((ℓ : ℝ) + 2) ^ 2 ≤ 484 * (K * r ^ n) := hlog
            _ ≤ 484 * (K * 2 ^ n) := by gcongr
      _ = 2 ^ 12 * 484 * K * (2 : ℝ) ^ (13 * n) := by
          rw [show 13 * n = 12 * n + n by ring, pow_add]; ring
      _ ≤ 2 ^ 12 * 484 * K * (2 : ℝ) ^ (18 * n) := by
          gcongr
          · norm_num
          · omega
  have herr : C * (F * (M : ℝ) ^ (5 / 16 : ℝ) + M) * ((ℓ : ℝ) + 2) ^ 2 ≤
      C₂ * (2 : ℝ) ^ (18 * n) := by
    rw [hC₂]
    calc C * (F * (M : ℝ) ^ (5 / 16 : ℝ) + M) * ((ℓ : ℝ) + 2) ^ 2
        = C * (F * (M : ℝ) ^ (5 / 16 : ℝ) * ((ℓ : ℝ) + 2) ^ 2 + M * ((ℓ : ℝ) + 2) ^ 2) := by ring
      _ ≤ C * (goldenRatio ^ 20 * r ^ 15 * 484 * K * (2 : ℝ) ^ (18 * n) +
          2 ^ 12 * 484 * K * (2 : ℝ) ^ (18 * n)) := by gcongr
      _ = _ := by ring
  have hscale : (2 : ℝ) ^ (18 * n) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (18 * n) = (((2 : ℝ) ^ (24 * n)) ^ (3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXlow) (by norm_num)
  change (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
    (C₁ + C₂) * (X : ℝ) ^ (3 / 4 : ℝ)
  calc _ ≤ _ := hcount
    _ ≤ C₁ * (2 : ℝ) ^ (18 * n) + C₂ * (2 : ℝ) ^ (18 * n) := add_le_add hmain herr
    _ = (C₁ + C₂) * (2 : ℝ) ^ (18 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

open Real in
/-- **The DRAFT edge of `BlockDiscrepancy`, proved** (moved here from `BlockDiscrepancy.lean`,
statement unchanged; it needs the bookkeeping lemmas of this file).  The node at `β = 1/3`
gives the exponent `19/25` at depth `⅘ log₂ X`: main term `X (φ/2)^(⅘ log₂ X) ≤ X^(19/25)`
from `φ^10 ≤ 2^7`, error `fib · M^(1/3) · log² ≪ X^0.727`.  The node itself is
`fibbinaryAPDiscrepancy_third`. -/
theorem _root_.NormalNumbers.BorelClass.BlockDiscrepancy.deepPrefixNonsquare_of_fibbinary
    (h : FibbinaryAPDiscrepancy (1 / 3)) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 4 / 5) (19 / 25) := by
  classical
  obtain ⟨C, hC0, hC⟩ := prefixFree_card_le_of_AP h
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr3 : r ^ 3 = 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r hr1
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; linarith
  have hφ1 := one_lt_goldenRatio
  have hφ2 := goldenRatio_lt_two
  have hφ20 : goldenRatio ^ 20 ≤ 2 ^ 14 := by
    calc goldenRatio ^ 20 = (goldenRatio ^ 10) ^ 2 := by ring
      _ ≤ (2 ^ 7) ^ 2 := by gcongr; exact goldenRatio_pow_ten_le
      _ = 2 ^ 14 := by norm_num
  obtain ⟨C₁, hC₁⟩ : ∃ c : ℝ, c = 6 * goldenRatio * 2 ^ 25 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ c : ℝ, c = C * (goldenRatio ^ 20 * r ^ 13 * 484 * K + 2 ^ 13 * 484 * K) :=
    ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₁ + C₂, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  set L := Nat.log 2 X
  set ℓ := L * 4 / 5
  set n := L / 25
  have hL1 : 25 * n ≤ L := by omega
  have hL2 : L < 25 * (n + 1) := by omega
  have hℓ1 : 20 * n ≤ ℓ := by omega
  have hℓ3 : ℓ + 1 ≤ 20 * n + 20 := by omega
  have hℓ4 : ℓ + 2 ≤ 22 * (n + 1) := by omega
  have hXlow : 2 ^ (25 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) hL1).trans (Nat.pow_log_le_self 2 hX0)
  have hXhigh : X < 2 ^ (25 * n + 25) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  set s := Nat.sqrt X
  set M := s + 1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hXM : X ≤ M ^ 2 := (sqrt_succ_facts X (by omega)).1
  have hMM : M * (M + 1) ≤ 6 * X := (sqrt_succ_facts X (by omega)).2
  have hsM : M ≤ 2 ^ (13 * (n + 1)) := by
    have : s < 2 ^ (13 * (n + 1)) := by
      by_contra hc
      push_neg at hc
      have h2 := Nat.mul_le_mul hc hc
      rw [← pow_add, show 13 * (n + 1) + 13 * (n + 1) = 26 * n + 26 by ring] at h2
      have hsX : s * s ≤ X := Nat.sqrt_le X
      have : 2 ^ (25 * n + 25) ≤ 2 ^ (26 * n + 26) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  -- the count
  have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
      (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
  have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans
    (hC ℓ M (by omega))
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := fib_succ_le_goldenRatio_pow (ℓ + 1)
  have hF0 : 0 ≤ F := by positivity
  have hφℓ : goldenRatio ^ ℓ * 2 ^ (6 * n) ≤ (2 : ℝ) ^ ℓ := by
    obtain ⟨j, hj⟩ : ∃ j, ℓ = 20 * n + j := ⟨ℓ - 20 * n, by omega⟩
    rw [hj, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    have a : (goldenRatio ^ 20) ^ n ≤ ((2 : ℝ) ^ 14) ^ n := pow_le_pow_left₀ (by positivity) hφ20 n
    have b : goldenRatio ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hφ2.le j
    calc (goldenRatio ^ 20) ^ n * goldenRatio ^ j * ((2 : ℝ) ^ 6) ^ n
        ≤ ((2 : ℝ) ^ 14) ^ n * 2 ^ j * ((2 : ℝ) ^ 6) ^ n := by gcongr
      _ = ((2 : ℝ) ^ 20) ^ n * 2 ^ j := by
          rw [mul_right_comm, ← mul_pow]; norm_num
  have hMMR : (M : ℝ) * (M + 1) ≤ 6 * 2 ^ 25 * (2 : ℝ) ^ (25 * n) := by
    have h1 := Nat.cast_le (α := ℝ).mpr hMM
    have h2 := Nat.cast_le (α := ℝ).mpr hXhigh.le
    push_cast at h1 h2
    calc (M : ℝ) * (M + 1) ≤ 6 * X := h1
      _ ≤ 6 * 2 ^ (25 * n + 25) := by linarith
      _ = 6 * 2 ^ 25 * (2 : ℝ) ^ (25 * n) := by rw [pow_add]; ring
  have hmain : F * M * (M + 1) / 2 ^ ℓ ≤ C₁ * (2 : ℝ) ^ (19 * n) := by
    rw [div_le_iff₀ (by positivity)]
    calc F * M * (M + 1) = F * (M * (M + 1)) := by ring
      _ ≤ goldenRatio ^ (ℓ + 1) * (6 * 2 ^ 25 * (2 : ℝ) ^ (25 * n)) :=
          mul_le_mul hFφ hMMR (by positivity) (by positivity)
      _ = 6 * goldenRatio * 2 ^ 25 * (goldenRatio ^ ℓ * 2 ^ (6 * n)) * (2 : ℝ) ^ (19 * n) := by
          rw [pow_succ, show 25 * n = 6 * n + 19 * n by ring, pow_add]; ring
      _ ≤ 6 * goldenRatio * 2 ^ 25 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (19 * n) := by gcongr
      _ = C₁ * (2 : ℝ) ^ (19 * n) * 2 ^ ℓ := by rw [hC₁]; ring
  have hMβ : (M : ℝ) ^ (1 / 3 : ℝ) ≤ r ^ (13 * (n + 1)) := by
    have e : ((2 : ℝ) ^ (13 * (n + 1))) ^ (1 / 3 : ℝ) = r ^ (13 * (n + 1)) := by
      rw [hr, ← Real.rpow_natCast (2 : ℝ) (13 * (n + 1)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsM) (by norm_num)
  have hlog : ((ℓ : ℝ) + 2) ^ 2 ≤ 484 * (K * r ^ n) := by
    have h1 : (ℓ : ℝ) + 2 ≤ 22 * ((n : ℝ) + 1) := by exact_mod_cast hℓ4
    calc ((ℓ : ℝ) + 2) ^ 2 ≤ (22 * ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = 484 * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 484 * (K * r ^ n) := by gcongr; exact hK n
  have hFφ' : F ≤ goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n := by
    calc F ≤ goldenRatio ^ (ℓ + 1) := hFφ
      _ ≤ goldenRatio ^ (20 * n + 20) := pow_le_pow_right₀ hφ1.le hℓ3
      _ = goldenRatio ^ 20 * (goldenRatio ^ 20) ^ n := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n := by gcongr
  have hrn : r ^ (15 * n) = (2 : ℝ) ^ (5 * n) := by
    rw [show 15 * n = 3 * (5 * n) by ring, pow_mul, hr3]
  have hr14 : r ^ (14 * n) ≤ r ^ (15 * n) := pow_le_pow_right₀ hr1.le (by omega)
  have hE1 : F * (M : ℝ) ^ (1 / 3 : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤
      goldenRatio ^ 20 * r ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n) := by
    calc F * (M : ℝ) ^ (1 / 3 : ℝ) * ((ℓ : ℝ) + 2) ^ 2
        ≤ (goldenRatio ^ 20 * ((2 : ℝ) ^ 14) ^ n) * r ^ (13 * (n + 1)) * (484 * (K * r ^ n)) := by
          gcongr
      _ = goldenRatio ^ 20 * r ^ 13 * 484 * K * (((2 : ℝ) ^ 14) ^ n * r ^ (14 * n)) := by
          rw [show 13 * (n + 1) = 13 * n + 13 by ring, show 14 * n = 13 * n + n by ring,
            pow_add, pow_add]; ring
      _ ≤ goldenRatio ^ 20 * r ^ 13 * 484 * K * (((2 : ℝ) ^ 14) ^ n * r ^ (15 * n)) := by
          gcongr
      _ = goldenRatio ^ 20 * r ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n) := by
          rw [hrn, ← pow_mul, ← pow_add]; congr 2; ring
  have hE2 : (M : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤ 2 ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n) := by
    have hM' : (M : ℝ) ≤ 2 ^ 13 * (2 : ℝ) ^ (13 * n) := by
      have := Nat.cast_le (α := ℝ).mpr hsM
      push_cast at this
      rw [show 13 * (n + 1) = 13 * n + 13 by ring, pow_add] at this; linarith
    have hr2 : r ≤ 2 := by
      rw [hr]
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (M : ℝ) * ((ℓ : ℝ) + 2) ^ 2 ≤ (2 ^ 13 * (2 : ℝ) ^ (13 * n)) * (484 * (K * 2 ^ n)) := by
          gcongr
          calc ((ℓ : ℝ) + 2) ^ 2 ≤ 484 * (K * r ^ n) := hlog
            _ ≤ 484 * (K * 2 ^ n) := by gcongr
      _ = 2 ^ 13 * 484 * K * (2 : ℝ) ^ (14 * n) := by
          rw [show 14 * n = 13 * n + n by ring, pow_add]; ring
      _ ≤ 2 ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n) := by
          gcongr
          · norm_num
          · omega
  have herr : C * (F * (M : ℝ) ^ (1 / 3 : ℝ) + M) * ((ℓ : ℝ) + 2) ^ 2 ≤
      C₂ * (2 : ℝ) ^ (19 * n) := by
    rw [hC₂]
    calc C * (F * (M : ℝ) ^ (1 / 3 : ℝ) + M) * ((ℓ : ℝ) + 2) ^ 2
        = C * (F * (M : ℝ) ^ (1 / 3 : ℝ) * ((ℓ : ℝ) + 2) ^ 2 + M * ((ℓ : ℝ) + 2) ^ 2) := by ring
      _ ≤ C * (goldenRatio ^ 20 * r ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n) +
          2 ^ 13 * 484 * K * (2 : ℝ) ^ (19 * n)) := by gcongr
      _ = _ := by ring
  have hscale : (2 : ℝ) ^ (19 * n) ≤ (X : ℝ) ^ (19 / 25 : ℝ) := by
    have h1 : (2 : ℝ) ^ (19 * n) = (((2 : ℝ) ^ (25 * n)) ^ (19 / 25 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXlow) (by norm_num)
  change (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
    (C₁ + C₂) * (X : ℝ) ^ (19 / 25 : ℝ)
  calc _ ≤ _ := hcount
    _ ≤ C₁ * (2 : ℝ) ^ (19 * n) + C₂ * (2 : ℝ) ^ (19 * n) := add_le_add hmain herr
    _ = (C₁ + C₂) * (2 : ℝ) ^ (19 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

/-- **Unconditionally**, depth `⅘ log₂ X`, exponent `19/25`. -/
theorem deepPrefixNonsquare_four_fifths :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 4 / 5) (19 / 25) :=
  deepPrefixNonsquare_of_fibbinary fibbinaryAPDiscrepancy_third

end NormalNumbers.BorelClass.FibbinaryGeom

