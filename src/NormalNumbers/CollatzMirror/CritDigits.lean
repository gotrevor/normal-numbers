/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.QuadEdge
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Critical value digits by a prefix filter (lane G, lap 32)

The quadratic-stratum node `QuadCriticalTail` asks that the critical value `V` of the disk
polynomial `F = pairPolyS e w w'` be divisible by `3^K` with probability `≤ C κ^{⌊K/2⌋}`, `3κ < 1`.
The mechanism (lap 31): digit `k + 1` of `V` is the digit of the prefix polynomial `F_k` at its
approximate critical point (a function of the first `k` letters of both words) plus the fresh
parity increment `(−1)^{A_{k+1}} − (−1)^{B_{k+1}}`.

This file builds the probabilistic half of that argument:

* `prefixMass_le` (**prefix filter**): if every step `k ≥ k₀` of an event looks only at the
  `(k+1)`-letter prefixes of the two words, and for every pair of `k`-letter prefixes the fresh
  letter pair passes step `k` with weight `≤ ρ`, then the event has weight `≤ ρ^{m − k₀}` over the
  steps `k₀ ≤ k < m`.  Proof: induction on the word length, splitting off the last letters
  (`snocPairEquiv`); a letter beyond the last step is invisible.
* `pairParity_le` (**parity weight**): for any target `g` and prefix sums `A, B`, the letter pair
  `(a, b)` satisfies `3 ∣ g + (−1)^{A+a+1} − (−1)^{B+b+1}` with weight `≤ 5/9`.  The letter `a`
  has `a + 1` odd with weight `2/3`; the good parity pairs form a partial matching, so the weight is
  at most `(2/3)² + (1/3)² = 5/9`.

Also here: the `K ≤ n + 1` form `QuadCriticalTailUpTo` of the node, which is all the edge needs
(`quadStratumBounded_of_tailUpTo`); and the conjecture node `DegenerateGapLogBounded` recording the
lap-32 probe.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

/-! ### The prefix filter -/

/-- Steps `k₀ ≤ k < m` all pass; step `k` sees the `(k+1)`-letter prefixes. -/
def PrefixEv (G : ℕ → List ℕ → List ℕ → Prop) (k₀ m : ℕ) (w w' : List ℕ) : Prop :=
  ∀ k, k₀ ≤ k → k < m → G k (w.take (k + 1)) (w'.take (k + 1))

open Classical in
/-- The weight of pairs of `n`-letter words passing the steps `k₀ ≤ k < m`. -/
noncomputable def prefixMass (G : ℕ → List ℕ → List ℕ → Prop) (k₀ m n : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if PrefixEv G k₀ m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0)

theorem ofFn_snoc_eq {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    List.ofFn (Fin.snoc w a : Fin (n + 1) → ℕ) = List.ofFn w ++ [a] := by
  rw [List.ofFn_succ']
  simp

theorem prefixEv_append_of_le (G : ℕ → List ℕ → List ℕ → Prop) (k₀ m : ℕ) (l l' : List ℕ)
    (a b : ℕ) (hl : m ≤ l.length) (hl' : m ≤ l'.length) :
    PrefixEv G k₀ m (l ++ [a]) (l' ++ [b]) ↔ PrefixEv G k₀ m l l' := by
  unfold PrefixEv
  refine forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hk => ?_
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

theorem prefixEv_append_succ (G : ℕ → List ℕ → List ℕ → Prop) (k₀ n : ℕ) (l l' : List ℕ)
    (a b : ℕ) (hl : l.length = n) (hl' : l'.length = n) (hk : k₀ ≤ n) :
    PrefixEv G k₀ (n + 1) (l ++ [a]) (l' ++ [b]) ↔
      PrefixEv G k₀ n l l' ∧ G n (l ++ [a]) (l' ++ [b]) := by
  have t1 : (l ++ [a]).take (n + 1) = l ++ [a] := List.take_of_length_le (by simp [hl])
  have t2 : (l' ++ [b]).take (n + 1) = l' ++ [b] := List.take_of_length_le (by simp [hl'])
  constructor
  · intro h
    refine ⟨(prefixEv_append_of_le G k₀ n l l' a b (by omega) (by omega)).1
      (fun k h1 h2 => h k h1 (by omega)), ?_⟩
    have := h n hk (by omega)
    rwa [t1, t2] at this
  · rintro ⟨h1, h2⟩ k hk1 hk2
    rcases Nat.lt_or_ge k n with hkn | hkn
    · exact (prefixEv_append_of_le G k₀ n l l' a b (by omega) (by omega)).2 h1 k hk1 hkn
    · obtain rfl : k = n := by omega
      rwa [t1, t2]

theorem prefixMass_le_one (G : ℕ → List ℕ → List ℕ → Prop) (k₀ m n : ℕ) :
    prefixMass G k₀ m n ≤ 1 := by
  classical
  unfold prefixMass
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 :=
        Summable.tsum_le_tsum (fun p => by
          have := wt_nonneg p.1; have := wt_nonneg p.2
          split_ifs <;> nlinarith)
          (summable_wt_ite 1 (by norm_num) _) (hasSum_wt_prod n).summable
    _ = 1 := (hasSum_wt_prod n).tsum_eq

/-- A letter beyond the last step is invisible. -/
theorem prefixMass_succ_of_le (G : ℕ → List ℕ → List ℕ → Prop) (k₀ m n : ℕ) (hm : m ≤ n) :
    prefixMass G k₀ m (n + 1) = prefixMass G k₀ m n := by
  classical
  unfold prefixMass
  rw [← (snocPairEquiv n).tsum_eq]
  set T : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => wt p.1 * wt p.2 *
    (if PrefixEv G k₀ m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hT
  have hpt : ∀ x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)),
      (fun p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) => wt p.1 * wt p.2 *
        (if PrefixEv G k₀ m (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))
        (snocPairEquiv n x) = letG x.1 * T x.2 := by
    intro x
    rw [snocPairEquiv_apply]
    simp only [wt_snoc, hT]
    rw [ofFn_snoc_eq, ofFn_snoc_eq]
    have hiff := prefixEv_append_of_le G k₀ m (List.ofFn x.2.1) (List.ofFn x.2.2) x.1.1 x.1.2
      (by simp; omega) (by simp; omega)
    unfold letG
    by_cases hB : PrefixEv G k₀ m (List.ofFn x.2.1) (List.ofFn x.2.2)
    · rw [if_pos (hiff.2 hB), if_pos hB]; ring
    · rw [if_neg (mt hiff.1 hB), if_neg hB]; ring
  rw [tsum_congr hpt]
  have hTn : ∀ p, 0 ≤ T p := fun p => by
    simp only [hT]
    have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> positivity
  rw [← tsum_mul_tsum_of_summable_norm (f := letG) (g := T)
    (summable_letG.congr fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (letG_nonneg q)])
    ((summable_wt_ite (1 : ℝ) (by norm_num) _).congr fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hTn p)])]
  rw [tsum_letG, one_mul]

open Classical in
/-- One more step costs a factor `ρ`. -/
theorem prefixMass_succ_le (G : ℕ → List ℕ → List ℕ → Prop) (k₀ n : ℕ) (hk : k₀ ≤ n) {ρ : ℝ}
    (hρ : ∀ l l' : List ℕ, l.length = n → l'.length = n →
      ∑' q : ℕ × ℕ, letG q * (if G n (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0) ≤ ρ) :
    prefixMass G k₀ (n + 1) (n + 1) ≤ ρ * prefixMass G k₀ n n := by
  unfold prefixMass
  rw [← (snocPairEquiv n).tsum_eq]
  set T : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => wt p.1 * wt p.2 *
    (if PrefixEv G k₀ n (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0) with hT
  set P : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) → Prop := fun x =>
    PrefixEv G k₀ n (List.ofFn x.2.1) (List.ofFn x.2.2) ∧
      G n (List.ofFn x.2.1 ++ [x.1.1]) (List.ofFn x.2.2 ++ [x.1.2]) with hP
  set f : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) → ℝ := fun x =>
    letG x.1 * (wt x.2.1 * wt x.2.2 * (if P x then (1 : ℝ) else 0)) with hf
  have hpt : ∀ x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)),
      (fun p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) => wt p.1 * wt p.2 *
        (if PrefixEv G k₀ (n + 1) (List.ofFn p.1) (List.ofFn p.2) then (1 : ℝ) else 0))
        (snocPairEquiv n x) = f x := by
    intro x
    rw [snocPairEquiv_apply]
    simp only [wt_snoc, hf]
    rw [ofFn_snoc_eq, ofFn_snoc_eq]
    have hiff := prefixEv_append_succ G k₀ n (List.ofFn x.2.1) (List.ofFn x.2.2) x.1.1 x.1.2
      (by simp) (by simp) hk
    unfold letG
    by_cases hB : P x
    · rw [if_pos (hiff.2 hB), if_pos hB]; ring
    · rw [if_neg (mt hiff.1 hB), if_neg hB]; ring
  rw [tsum_congr hpt]
  have hfs : Summable f := summable_letG_wt_ite (n := n) (1 : ℝ) (by norm_num) P
  have hfs' : Summable (f ∘ (Equiv.prodComm _ _)) := (Equiv.prodComm _ _).summable_iff.2 hfs
  set g : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => ∑' q : ℕ × ℕ, f (q, p) with hg
  have hHS : HasSum g (∑' x, f x) := by
    have h1 : HasSum (f ∘ (Equiv.prodComm _ _)) (∑' x, f x) := by
      have := hfs'.hasSum
      rwa [Function.comp_def, (Equiv.prodComm _ _).tsum_eq f] at this
    exact h1.prod_fiberwise fun p => (hfs'.prod_factor p).hasSum
  have hTs : Summable T := summable_wt_ite (1 : ℝ) (by norm_num) _
  have hg_le : ∀ p, g p ≤ ρ * T p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    by_cases hE : PrefixEv G k₀ n (List.ofFn p.1) (List.ofFn p.2)
    · have hc : ∀ q : ℕ × ℕ, f (q, p) = (wt p.1 * wt p.2) *
          (letG q * if G n (List.ofFn p.1 ++ [q.1]) (List.ofFn p.2 ++ [q.2]) then (1 : ℝ) else 0) := by
        intro q
        simp only [hf, hP, hE, true_and]
        ring
      have hgp : g p = (wt p.1 * wt p.2) * ∑' q : ℕ × ℕ, letG q *
          (if G n (List.ofFn p.1 ++ [q.1]) (List.ofFn p.2 ++ [q.2]) then (1 : ℝ) else 0) := by
        simp only [hg]
        rw [tsum_congr hc, tsum_mul_left]
      have hTp : T p = wt p.1 * wt p.2 := by simp only [hT, if_pos hE, mul_one]
      rw [hgp, hTp]
      have := hρ (List.ofFn p.1) (List.ofFn p.2) (by simp) (by simp)
      nlinarith
    · have hc : ∀ q : ℕ × ℕ, f (q, p) = 0 := by
        intro q
        simp only [hf, hP, hE, false_and, if_false, mul_zero]
      have hgp : g p = 0 := by simp only [hg]; rw [tsum_congr hc, tsum_zero]
      have hTp : T p = 0 := by simp only [hT, if_neg hE, mul_zero]
      rw [hgp, hTp, mul_zero]
  calc ∑' x, f x = ∑' p, g p := hHS.tsum_eq.symm
    _ ≤ ∑' p, ρ * T p := Summable.tsum_le_tsum hg_le hHS.summable (hTs.mul_left ρ)
    _ = ρ * ∑' p, T p := tsum_mul_left

open Classical in
/-- **The prefix filter.**  If every step `k ≥ k₀` passes with conditional weight `≤ ρ` given any
pair of `k`-letter prefixes, the steps `k₀ ≤ k < m` all pass with weight `≤ ρ^{m − k₀}`. -/
@[blueprint (title := "Prefix filter: an event whose k-th step depends on (k+1)-letter prefixes and passes with conditional weight at most rho has weight at most rho^(steps)")]
theorem prefixMass_le (G : ℕ → List ℕ → List ℕ → Prop) (k₀ : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ k, k₀ ≤ k → ∀ l l' : List ℕ, l.length = k → l'.length = k →
      ∑' q : ℕ × ℕ, letG q * (if G k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0) ≤ ρ) :
    ∀ n m, m ≤ n → prefixMass G k₀ m n ≤ ρ ^ (m - k₀) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simpa using prefixMass_le_one G k₀ 0 0
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · rw [prefixMass_succ_of_le G k₀ m n (by omega)]
      exact ih m (by omega)
    · obtain rfl : m = n + 1 := by omega
      rcases Nat.lt_or_ge n k₀ with hk | hk
      · rw [show n + 1 - k₀ = 0 by omega, pow_zero]
        exact prefixMass_le_one G k₀ (n + 1) (n + 1)
      · calc prefixMass G k₀ (n + 1) (n + 1) ≤ ρ * prefixMass G k₀ n n :=
              prefixMass_succ_le G k₀ n hk (hρ n hk)
          _ ≤ ρ * ρ ^ (n - k₀) := mul_le_mul_of_nonneg_left (ih n le_rfl) hρ0
          _ = ρ ^ (n + 1 - k₀) := by
              rw [show n + 1 - k₀ = n - k₀ + 1 by omega, pow_succ]; ring

/-! ### The parity weight -/

/-- **Parity evaluation.**  For `2`-periodic `I`, `Σ_a 2^{-(a+1)} [I a] = (2/3)[I 0] + (1/3)[I 1]`. -/
theorem tsum_half_ite_eq (I : ℕ → Prop) [DecidablePred I] (hper : ∀ a, I (a + 2) ↔ I a) :
    ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0) =
      2 / 3 * (if I 0 then 1 else 0) + 1 / 3 * (if I 1 then 1 else 0) := by
  have hev : ∀ j, I (2 * j) ↔ I 0 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by ring, hper]; exact ih
  have hod : ∀ j, I (2 * j + 1) ↔ I 1 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, hper]; exact ih
  set i0 : ℝ := if I 0 then 1 else 0
  set i1 : ℝ := if I 1 then 1 else 0
  have hq : HasSum (fun j : ℕ => ((1 / 4 : ℝ)) ^ j) (4 / 3) := by
    have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have h0 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1) * (if I (2 * j) then 1 else 0))
      (i0 * (2 / 3)) := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1) * (if I (2 * j) then 1 else 0)) =
        fun j => (1 / 2 * i0) * (1 / 4 : ℝ) ^ j := by
      funext j
      have hc : (if I (2 * j) then (1 : ℝ) else 0) = i0 := by simp only [i0, hev j]
      rw [hc, pow_succ, pow_mul]; norm_num; ring
    rw [e, show i0 * (2 / 3) = (1 / 2 * i0) * (4 / 3) by ring]
    exact hq.mul_left _
  have h1 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1 + 1) * (if I (2 * j + 1) then 1 else 0))
      (i1 * (1 / 3)) := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1 + 1) * (if I (2 * j + 1) then 1 else 0)) =
        fun j => (1 / 4 * i1) * (1 / 4 : ℝ) ^ j := by
      funext j
      have hc : (if I (2 * j + 1) then (1 : ℝ) else 0) = i1 := by simp only [i1, hod j]
      rw [hc, pow_succ, pow_succ, pow_mul]; norm_num; ring
    rw [e, show i1 * (1 / 3) = (1 / 4 * i1) * (4 / 3) by ring]
    exact hq.mul_left _
  have htot := HasSum.even_add_odd
    (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) h0 h1
  rw [htot.tsum_eq]
  ring

theorem summable_half_ite (I : ℕ → Prop) [DecidablePred I] :
    Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) :=
  Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
    (fun a => by split_ifs <;> simp) summable_half_pow_succ

/-- Four parity cells, weights `4/9, 2/9, 2/9, 1/9`, a partial matching through the heavy cell. -/
theorem parity_cells_le (P00 P01 P10 P11 : Prop) [Decidable P00] [Decidable P01] [Decidable P10]
    [Decidable P11] (h1 : P00 → ¬ P01) (h2 : P00 → ¬ P10) :
    2 / 3 * (2 / 3 * (if P00 then (1 : ℝ) else 0) + 1 / 3 * (if P01 then 1 else 0)) +
      1 / 3 * (2 / 3 * (if P10 then 1 else 0) + 1 / 3 * (if P11 then 1 else 0)) ≤ 5 / 9 := by
  by_cases a : P00
  · have b := h1 a; have c := h2 a
    by_cases d : P11 <;> simp [a, b, c, d] <;> norm_num
  · by_cases b : P01 <;> by_cases c : P10 <;> by_cases d : P11 <;> simp [a, b, c, d] <;> norm_num

/-- **Parity weight.**  For any target `g` and prefix letter sums `A, B`, the fresh letters `(a, b)`
satisfy `3 ∣ g + (−1)^{A+a+1} − (−1)^{B+b+1}` with weight at most `5/9`. -/
@[blueprint (title := "Pair parity weight: fresh letters hit a prescribed parity increment mod 3 with weight at most 5/9")]
theorem pairParity_le (g : ℤ) (A B : ℕ) :
    ∑' q : ℕ × ℕ, letG q *
      (if (3 : ℤ) ∣ g + (-1) ^ (A + (q.1 + 1)) - (-1) ^ (B + (q.2 + 1)) then (1 : ℝ) else 0)
      ≤ 5 / 9 := by
  set I : ℕ → ℕ → Prop := fun a b => (3 : ℤ) ∣ g + (-1) ^ (A + (a + 1)) - (-1) ^ (B + (b + 1))
    with hI
  have hpa : ∀ a b, I (a + 2) b ↔ I a b := by
    intro a b; simp only [hI]
    rw [show A + (a + 2 + 1) = A + (a + 1) + 2 by ring, pow_add (-1 : ℤ) (A + (a + 1)) 2]
    norm_num
  have hpb : ∀ a b, I a (b + 2) ↔ I a b := by
    intro a b; simp only [hI]
    rw [show B + (b + 2 + 1) = B + (b + 1) + 2 by ring, pow_add (-1 : ℤ) (B + (b + 1)) 2]
    norm_num
  -- the summand as a product of a function of `a` and a function of `(a, b)`
  set f : ℕ × ℕ → ℝ := fun q => (1 / 2 : ℝ) ^ (q.1 + 1) *
    ((1 / 2 : ℝ) ^ (q.2 + 1) * (if I q.1 q.2 then 1 else 0)) with hf
  have hfe : ∀ q : ℕ × ℕ, letG q *
      (if (3 : ℤ) ∣ g + (-1) ^ (A + (q.1 + 1)) - (-1) ^ (B + (q.2 + 1)) then (1 : ℝ) else 0)
      = f q := by
    intro q; simp only [hf, hI, letG]; ring
  rw [tsum_congr hfe]
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) summable_letG
    · simp only [hf]; split_ifs <;> positivity
    · simp only [hf, letG]; split_ifs <;> simp
  have hinner : ∀ a, ∑' b, f (a, b) = (1 / 2 : ℝ) ^ (a + 1) *
      (2 / 3 * (if I a 0 then 1 else 0) + 1 / 3 * (if I a 1 then 1 else 0)) := by
    intro a
    simp only [hf]
    rw [tsum_mul_left, tsum_half_ite_eq (I a) (fun b => hpb a b)]
  rw [hfs.tsum_prod' (fun a => hfs.prod_factor a), tsum_congr hinner]
  have hsplit : ∀ a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
      (2 / 3 * (if I a 0 then 1 else 0) + 1 / 3 * (if I a 1 then 1 else 0)) =
      2 / 3 * ((1 / 2 : ℝ) ^ (a + 1) * (if I a 0 then 1 else 0)) +
        1 / 3 * ((1 / 2 : ℝ) ^ (a + 1) * (if I a 1 then 1 else 0)) := by
    intro a; ring
  rw [tsum_congr hsplit, Summable.tsum_add ((summable_half_ite _).mul_left _)
    ((summable_half_ite _).mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_half_ite_eq (fun a => I a 0) (fun a => hpa a 0),
    tsum_half_ite_eq (fun a => I a 1) (fun a => hpa a 1)]
  -- the good parity cells form a partial matching
  have hx : ∀ c : ℕ, (-1 : ℤ) ^ (c + (1 + 1)) = -(-1) ^ (c + (0 + 1)) := by
    intro c; rw [show c + (1 + 1) = c + (0 + 1) + 1 by ring, pow_succ]; ring
  have hm1 : I 0 0 → ¬ I 0 1 := by
    simp only [hI]; intro h0 h1
    rw [hx B] at h1
    rcases neg_one_pow_eq_or ℤ (B + (0 + 1)) with h | h <;>
      rcases neg_one_pow_eq_or ℤ (A + (0 + 1)) with h' | h' <;>
      · rw [h, h'] at h0 h1; omega
  have hm2 : I 0 0 → ¬ I 1 0 := by
    simp only [hI]; intro h0 h1
    rw [hx A] at h1
    rcases neg_one_pow_eq_or ℤ (B + (0 + 1)) with h | h <;>
      rcases neg_one_pow_eq_or ℤ (A + (0 + 1)) with h' | h' <;>
      · rw [h, h'] at h0 h1; omega
  have := parity_cells_le (I 0 0) (I 0 1) (I 1 0) (I 1 1) hm1 hm2
  linarith

/-! ### The faithful form of the quadratic node, and its edge -/

open Classical in
/-- **Node (lap 32): the critical value tail up to the word length.**  As `QuadCriticalTail`,
but only for `K ≤ n + 1`: the edge never uses more, and the frozen `∀ K` form can fail for a fixed
word length through an exact double root of a finite pair (no fresh letters are left to randomize
digits beyond `n + 1`).  **Proved** (same lap): `quadCriticalTailUpTo` (`CritPrefix.lean`), mass
`≤ (5/9)^{K−4}` by the prefix filter `prefixMass_le` and the parity weight `pairParity_le`. -/
def QuadCriticalTailUpTo : Prop :=
  ∃ C κ : ℝ, 0 ≤ κ ∧ 3 * κ < 1 ∧ ∀ e n K : ℕ, 3 ∣ e → K ≤ n + 1 →
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
          (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
          (3 : ℤ) ^ K ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).eval s₀
        then (1 : ℝ) else 0)) ≤ C * κ ^ (K / 2)

theorem quadCriticalTailUpTo_of_tail (h : QuadCriticalTail) : QuadCriticalTailUpTo := by
  obtain ⟨C, κ, h0, h1, hC⟩ := h
  exact ⟨C, κ, h0, h1, fun e n K he _ => hC e n K he⟩

open Classical in
/-- **Edge: the critical value tail up to the word length bounds the quadratic stratum.** -/
@[blueprint (title := "Objective B: the quadratic Newton stratum is bounded once the critical value tail holds for K <= n+1")]
theorem quadStratumBounded_of_tailUpTo (h : QuadCriticalTailUpTo) : QuadStratumBounded := by
  obtain ⟨C, κ, hκ0, hκ, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h0 := hC 3 0 0 (by norm_num) (by norm_num)
    have hnn : (0 : ℝ) ≤ ∑' p : (Fin 0 → ℕ) × (Fin 0 → ℕ), wt p.1 * wt p.2 *
        (if QuadStratum 3 (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
          (3 : ℤ) ^ (0 + 5) ∣ (pairPolyS 3 (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
          (3 : ℤ) ^ 0 ∣ (pairPolyS 3 (List.ofFn p.1) (List.ofFn p.2)).eval s₀
          then (1 : ℝ) else 0) :=
      tsum_nonneg fun p => by
        have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
    have h1 := hnn.trans h0
    simpa using h1
  have h3κ : 0 < 1 - 3 * κ := by linarith
  set B : ℝ := 243 + 162 * C * (2 / (1 - 3 * κ)) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 := div_pos (by norm_num : (0 : ℝ) < 2) h3κ
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 162) hC0) h2.le
    linarith
  refine ⟨B, fun e n he => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  suffices hs : diskCollQuad e n ≤ B by nlinarith
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
      (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
      (3 : ℤ) ^ K ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).eval s₀ then (1 : ℝ) else 0)
    with hind
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hindle : ∀ K p, ind K p ≤ wt p.1 * wt p.2 := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> nlinarith
  have hsind : ∀ K, Summable (ind K) := fun K =>
    Summable.of_nonneg_of_le (hind0 K) (hindle K) (hasSum_wt_prod n).summable
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      243 * (wt p.1 * wt p.2) + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : QuadStratum e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq]
      have hb := quad_term_le (n := n) hq
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
            (if CritEvent e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : CritEvent e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos]
          · ring
          · exact ⟨hq, hE⟩
        · rw [if_neg hE, if_neg]
          · ring
          · exact fun h => hE h.2
      rw [heq]
      calc _ ≤ wt p.1 * wt p.2 * (243 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
            (if CritEvent e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]; nlinarith
  have hsR : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 243 * (wt p.1 * wt p.2) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p) :=
    ((hasSum_wt_prod n).summable.mul_left 243).add
      (summable_sum fun K _ => (hsind K).mul_left _)
  unfold diskCollQuad
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (243 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (QuadStratum e) e n) hsR
    _ = 243 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add ((hasSum_wt_prod n).summable.mul_left 243)
          (summable_sum fun K _ => (hsind K).mul_left _), tsum_mul_left,
          (hasSum_wt_prod n).tsum_eq, mul_one,
          Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 243 + ∑ K ∈ range (n + 2), 162 * C * (3 * κ) ^ (K / 2) := by
        refine add_le_add le_rfl (sum_le_sum fun K hK => ?_)
        have hKn : K ≤ n + 1 := by have := mem_range.1 hK; omega
        have hnode := hC e n K he hKn
        have hpow : (3 : ℝ) ^ ((K + 5) / 2 + 1) ≤ 81 * 3 ^ (K / 2) := by
          have : (K + 5) / 2 + 1 ≤ K / 2 + 4 := by omega
          calc (3 : ℝ) ^ ((K + 5) / 2 + 1) ≤ 3 ^ (K / 2 + 4) :=
                pow_le_pow_right₀ (by norm_num) this
            _ = 81 * 3 ^ (K / 2) := by rw [pow_add]; ring
        have hk : ∑' p, ind K p ≤ C * κ ^ (K / 2) := hnode
        have hk0 : 0 ≤ ∑' p, ind K p := tsum_nonneg (hind0 K)
        calc 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ∑' p, ind K p
            ≤ 2 * (81 * 3 ^ (K / 2)) * (C * κ ^ (K / 2)) := by
              apply mul_le_mul (by linarith) hk hk0 (by positivity)
          _ = 162 * C * (3 * κ) ^ (K / 2) := by rw [mul_pow]; ring
    _ ≤ B := by
        rw [← mul_sum, hB]
        have := sum_range_pow_half_le (x := 3 * κ) (by positivity) (by linarith) (n + 2)
        have : 0 ≤ 162 * C := mul_nonneg (by norm_num) hC0
        nlinarith

/-! ### The lap-32 probe as a conjecture node -/

/-- **Conjecture node (lap 32): degenerate gaps grow only logarithmically in `e`.**

Probe (`experiments/collatz_mirror/sibling_l2/dc.py`, 320k random pairs, exact disk counts by
Hensel lifting): `diskColl 3 n = 4.51, 4.54` (`n = 6, 9`); `diskColl 9 n = 5.67, 5.68, 5.69` and
`diskColl 27 n = 7.10, 7.04, 6.98` (`n = 6, 9, 12`).  Flat in `n`, and about `+1.25` per factor
`3` in `e`.  The mass sits at contributions `3^k`, `3 ≤ k ≤ v_3(e) + 3`, about `1.3` per level,
with a tail decaying by a factor `≈ 0.3` per level beyond.  Control: for `3 ∤ e` the count is
`≤ 9` (`diskColl_le_nine`, proved).

Implies `DegenerateGapBounded` (`degenerateGapBounded_of_log`), hence `DiskMeanBounded`.
Mechanism for `v_3(e) = 1`: the Newton strata (`diskColl_le_strata`).  For `v_3(e) ≥ 2` none is
proved: the crude parity rate `5/9` does not cover degree-3 critical points. -/
def DegenerateGapLogBounded : Prop :=
  ∃ C : ℝ, ∀ e n : ℕ, 3 ∣ e → diskColl e n ≤ C * (1 + padicValNat 3 e)

theorem padicValNat_three_le (e : ℕ) : padicValNat 3 e ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · have h1 : 3 ^ padicValNat 3 e ≤ e := Nat.le_of_dvd he pow_padicValNat_dvd
    have h2 : padicValNat 3 e < 3 ^ padicValNat 3 e := Nat.lt_pow_self (by norm_num)
    omega

/-- **Edge: logarithmic growth gives `DegenerateGapBounded`.** -/
theorem degenerateGapBounded_of_log (h : DegenerateGapLogBounded) : DegenerateGapBounded := by
  obtain ⟨C, hC⟩ := h
  refine ⟨9 + |C|, fun e n => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  have hA : (0 : ℝ) ≤ |C| := abs_nonneg C
  by_cases he : 3 ∣ e
  · have hv : ((padicValNat 3 e : ℕ) : ℝ) ≤ e := by exact_mod_cast padicValNat_three_le e
    have hv0 : (0 : ℝ) ≤ (padicValNat 3 e : ℕ) := Nat.cast_nonneg _
    have h1 := hC e n he
    have h2 : C * (1 + (padicValNat 3 e : ℝ)) ≤ |C| * (1 + (padicValNat 3 e : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    nlinarith
  · have := diskColl_le_nine he n
    nlinarith

end NormalNumbers.CollatzMirror.Sibling
