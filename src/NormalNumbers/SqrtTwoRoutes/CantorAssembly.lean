/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorJackson
import NormalNumbers.SqrtTwoRoutes.CantorLargeDivisors
import NormalNumbers.SqrtTwoRoutes.FibSieve

/-!
# Assembly of the off-resonance Cantor sieve

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`cantorSieve_of`: `FibSieve.CantorSieve m` follows from three named inputs, each open here as a
hypothesis:

* `BudgetComposed`: `SieveBudget.budget_pos` composed with `SieveBridge.sieve_bridge`
  (checked snippet `experiments/sieve_budget_compose.lean.txt`, statement verbatim, with
  `ell`, `aOf`, `tOf` copied from `SieveBudget`);
* `MeanUniform`: the statement of `CantorOffResonant.mean_uniform`, with `cMean` the body
  of `cantorMean`;
* `TentMass m`: the statement of `CantorTentMass.tent_mass`.

The proof, at a scale `L` with `ℓ = log₂ L` and an odd `Q < 2^(4L+8)`: the family is the `2^L`
subsets `S ⊆ range L` with `F S = Σ 4^j`, weight `wT (2^-(m+3)) (F/√2)`, pushed to `y = yOf F`
(`CantorTent.A_image`).  The primes of `Q` below `4^(6ℓ)` are sieved: their products of at most
`tOf L` factors are odd and at most `2^(200 ℓ²)` (`prod_small_le`), and
`CantorJackson.per_divisor_budget` gives the per-divisor error from `MeanUniform` at `C = 1201`,
`K = 1602` (`dec_of_mean`).  The primes above `4^(6ℓ)` cost at most `#P 2^(L - 6ℓ)` by
`CantorLargeDivisors.large_weight_le`.  A surviving positive weight is a `Good m` pair whose `y` is
prime to `Q` (`CantorTent.good_of_tent_pos`).

**POSITIVE (kernel), conditional on the three named Props.**  Scope: a FIXED gap `m` at every
late cut (through `FibSieve.slow_all_late`); nothing at `m = δ ℓ`, nothing about `11` recurring.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorAssembly

open Finset Complex CantorSmoothing CantorTent CantorJackson

/-! ## The parameters and the three inputs -/

/-- `ℓ = log₂ L` (as `SieveBudget.ell`). -/
def ell (L : ℕ) : ℕ := Nat.log 2 L

/-- The dyadic cutoff `a = 6 ℓ`: primes below `4^a` are sieved, above are packed. -/
def aOf (L : ℕ) : ℕ := 6 * ell L

/-- The odd sieve depth `t = 6 (ℓ + 4) + 1`. -/
def tOf (L : ℕ) : ℕ := 6 * (ell L + 4) + 1

/-- The sieve budget at one scale `L` with mass constant `c`. -/
abbrev BudgetAt (L : ℕ) (c : ℝ) : Prop :=
    ∀ (X P : Finset ℕ) (w : ℕ → ℝ) (N ε loss : ℝ) (rb : ℕ),
    (∀ x ∈ X, 0 ≤ w x) → (∀ p ∈ P, 2 ≤ p) → 0 < N → N * c ≤ SieveBridge.A X w ∅ → 0 ≤ ε →
    ε ≤ N * (1 / 2) ^ (400 * ell L ^ 2) →
    (∀ T ∈ P.powerset.filter (fun T => T.card ≤ tOf L),
      |SieveBridge.A X w T - SieveBridge.A X w ∅ / ∏ p ∈ T, (p : ℝ)| ≤ ε) →
    P.card ≤ 4 * L + 8 → rb ≤ 4 * L + 8 → loss ≤ N * rb / 2 ^ aOf L →
    loss < ∑ x ∈ X, if ∀ p ∈ P, ¬ p ∣ x then w x else 0

/-- **The composed sieve budget** (`SieveBudget.budget_pos` with `sieve_bridge`; open
here). -/
def BudgetComposed : Prop :=
  ∀ c : ℝ, 0 < c → ∃ L0 : ℕ, ∀ L ≥ L0, BudgetAt L c

/-- The Cantor mean `2^-L Σ_S e(β Σ_{j ∈ S} 4^j)` (the body of `cantorMean`). -/
noncomputable def cMean (L : ℕ) (β : ℝ) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ S ∈ (range L).powerset,
    cexp (((2 * Real.pi * β * ∑ j ∈ S, (4 : ℝ) ^ j : ℝ) : ℂ) * I)

/-- **Uniform off-resonant decay** (`CantorOffResonant.mean_uniform`; open here). -/
def MeanUniform : Prop :=
  ∀ C K : ℕ, ∃ L0 : ℕ, ∀ L ≥ L0, ∀ (h : ℤ) (d : ℕ), Odd d →
    ¬ (d : ℤ) ∣ h → h.natAbs ≤ 2 ^ (C * Nat.log 2 L ^ 2) → d ≤ 2 ^ (C * Nat.log 2 L ^ 2) →
    ‖cMean L ((h : ℝ) / (d * Real.sqrt 2))‖ ≤ (1 / 2) ^ (K * Nat.log 2 L ^ 2)

/-- **Positive tent mass** (`CantorTentMass.tent_mass`; open here). -/
def TentMass (m : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ L0, ∀ L ≥ L0,
    c * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2)

/-! ## Exponential sums are Cantor means -/

theorem sum_eq_mean (L d : ℕ) (k : ℤ) :
    ∑ S ∈ (range L).powerset, eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2))) =
      2 ^ L * cMean L ((k : ℝ) / (d * √2)) := by
  unfold cMean eC
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  push_cast
  ring

/-- The per-divisor decay input at one scale `L` and gap `m`. -/
abbrev DecAt (L m : ℕ) : Prop :=
  ∀ d : ℕ, Odd d → d ≤ 2 ^ (200 * ell L ^ 2) →
      ∀ k ∈ Icc (-(Dof (ell L) m : ℤ)) (Dof (ell L) m), ¬ (d : ℤ) ∣ k →
        ‖∑ S ∈ (range L).powerset, eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)))‖ ≤
          ((range L).powerset.card : ℝ) *
            ((1 / 2 : ℝ) ^ (400 * ell L ^ 2 + 1) / (2 * Dof (ell L) m + 1))

/-- **The decay input, uniform in the gap** (`2 m + 16 ≤ log₂ L`). -/
theorem dec_of_mean' (hM : MeanUniform) :
    ∃ L0, ∀ L ≥ L0, ∀ m, 2 * m + 16 ≤ ell L → DecAt L m := by
  obtain ⟨L1, hL1⟩ := hM 1201 1602
  refine ⟨L1, fun L hL1' m hℓ d hd hdl k hk hdk => ?_⟩
  set ℓ := ell L with hℓdef
  have hsq : 2 * m + 16 ≤ ℓ ^ 2 := le_trans hℓ (by nlinarith)
  set M := 600 * ℓ ^ 2 + m + 6 with hM'
  have hD2 : 2 * Dof ℓ m + 1 ≤ 2 ^ (1201 * ℓ ^ 2) := by
    have h4 : Dof ℓ m = 2 ^ (2 * M) := by rw [Dof, ← hM', pow_mul]; norm_num
    have : 2 * 2 ^ (2 * M) + 1 ≤ 2 ^ (2 * M + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := 2 * M); omega
    rw [h4]
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by rw [hM']; nlinarith))
  have hL1L := hL1 L hL1'
  rw [show Nat.log 2 L = ℓ from rfl] at hL1L
  have hkabs : k.natAbs ≤ 2 ^ (1201 * ℓ ^ 2) := by
    have h1 : (k.natAbs : ℤ) ≤ Dof ℓ m := by
      rw [Int.natCast_natAbs]; exact abs_le.2 (mem_Icc.1 hk)
    have h2 : k.natAbs ≤ Dof ℓ m := by exact_mod_cast h1
    exact h2.trans (by omega)
  have hdl' : d ≤ 2 ^ (1201 * ℓ ^ 2) :=
    hdl.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hmean := hL1L k d hd hdk hkabs hdl'
  rw [sum_eq_mean, norm_mul, card_powerset, card_range]
  push_cast
  rw [norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hDpos : (0 : ℝ) < 2 * Dof ℓ m + 1 := by positivity
  rw [le_div_iff₀ hDpos]
  have hD2' : (2 * (Dof ℓ m : ℝ) + 1) ≤ 2 ^ (1201 * ℓ ^ 2) := by exact_mod_cast hD2
  have hhalf : (1 / 2 : ℝ) ^ (1602 * ℓ ^ 2) * 2 ^ (1201 * ℓ ^ 2) = (1 / 2) ^ (401 * ℓ ^ 2) := by
    rw [show 1602 * ℓ ^ 2 = 401 * ℓ ^ 2 + 1201 * ℓ ^ 2 by ring, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hmono : (1 / 2 : ℝ) ^ (401 * ℓ ^ 2) ≤ (1 / 2) ^ (400 * ℓ ^ 2 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  calc ‖cMean L ((k : ℝ) / (d * √2))‖ * (2 * Dof ℓ m + 1)
      ≤ (1 / 2 : ℝ) ^ (1602 * ℓ ^ 2) * 2 ^ (1201 * ℓ ^ 2) :=
        mul_le_mul hmean hD2' hDpos.le (by positivity)
    _ = (1 / 2) ^ (401 * ℓ ^ 2) := hhalf
    _ ≤ _ := hmono

/-- **The decay input in the budget's normalization**, at a fixed gap. -/
theorem dec_of_mean (hM : MeanUniform) (m : ℕ) :
    ∃ L0, ∀ L ≥ L0, ∀ d : ℕ, Odd d → d ≤ 2 ^ (200 * ell L ^ 2) →
      ∀ k ∈ Icc (-(Dof (ell L) m : ℤ)) (Dof (ell L) m), ¬ (d : ℤ) ∣ k →
        ‖∑ S ∈ (range L).powerset, eC (k * (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / (d * √2)))‖ ≤
          ((range L).powerset.card : ℝ) *
            ((1 / 2 : ℝ) ^ (400 * ell L ^ 2 + 1) / (2 * Dof (ell L) m + 1)) := by
  obtain ⟨L1, hL1⟩ := dec_of_mean' hM
  refine ⟨max L1 (2 ^ (2 * m + 16)), fun L hL => hL1 L (le_of_max_le_left hL) m
    (Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hL))⟩

/-! ## Arithmetic of the parameters -/

theorem six_le_two_pow (n : ℕ) (hn : 5 ≤ n) : 6 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 32 ≤ 2 ^ n := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]; omega

theorem aOf_le (L : ℕ) (h : 5 ≤ ell L) : aOf L ≤ L := by
  have hL : L ≠ 0 := by intro h0; simp [ell, h0] at h
  exact (six_le_two_pow _ h).trans (Nat.pow_log_le_self 2 hL)

theorem card_primeFactors_le (L Q : ℕ) (hQ0 : Q ≠ 0) (hQ : Q < 2 ^ (4 * L + 8)) :
    Q.primeFactors.card ≤ 4 * L + 8 := by
  have h1 : 2 ^ Q.primeFactors.card ≤ ∏ p ∈ Q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ Q.primeFactors, p ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0)
    (Nat.prod_primeFactors_dvd Q)
  have : 2 ^ Q.primeFactors.card < 2 ^ (4 * L + 8) := by omega
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le

theorem prod_small_le (L : ℕ) (h3 : 3 ≤ ell L) (T : Finset ℕ) (hT : T.card ≤ tOf L)
    (hz : ∀ p ∈ T, p < 4 ^ aOf L) : ∏ p ∈ T, p ≤ 2 ^ (200 * ell L ^ 2) := by
  have h1 : ∏ p ∈ T, p ≤ (4 ^ aOf L) ^ T.card := Finset.prod_le_pow_card _ _ _ fun p hp =>
    (hz p hp).le
  have h2 : (4 ^ aOf L) ^ T.card ≤ (4 ^ aOf L) ^ tOf L :=
    Nat.pow_le_pow_right (by positivity) hT
  have h3' : (4 ^ aOf L) ^ tOf L = 2 ^ (2 * aOf L * tOf L) := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
  refine h1.trans (h2.trans (h3'.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)))
  unfold aOf tOf
  nlinarith

/-! ## The family -/

theorem fourSum_lt (L : ℕ) (S : Finset ℕ) (hS : S ∈ (range L).powerset) :
    ∑ i ∈ S, (4 : ℕ) ^ i < 4 ^ L := by
  have : CantorLargeDivisors.fourSum S ∈ CantorLargeDivisors.digits L := by
    rw [← CantorLargeDivisors.image_fourSum]; exact mem_image_of_mem _ hS
  exact CantorLargeDivisors.digit_lt this

theorem yOf_lt (L F : ℕ) (hL : 1 ≤ L) (hF : F < 4 ^ L) : yOf F < 4 ^ L := by
  unfold yOf
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp; exact Nat.one_lt_pow (by omega) (by norm_num)
  · have hs : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt : (F : ℝ) / √2 < F := by
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) < F := by exact_mod_cast hF0
      nlinarith
    have := (Nat.floor_lt (by positivity)).2 hlt
    omega

theorem gap_of_tent_pos (m F : ℕ) (h : 0 < wT ((1 / 2) ^ (m + 3)) ((F : ℝ) / √2)) :
    (F : ℝ) < yOf F * √2 ∧ yOf F * √2 < F + 1 := by
  set η : ℝ := (1 / 2) ^ (m + 3) with hη
  have hη0 : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by
    rw [hη, pow_add]
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x : ℝ := (F : ℝ) / √2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hfr := fract_of_wT_pos η hη0 x h
  have hy : (yOf F : ℝ) = x + (1 - Int.fract x) := by
    rw [yOf, Nat.cast_add, Nat.cast_one, natCast_floor_eq_intCast_floor hx0, Int.fract]
    ring
  have hxs : x * √2 = F := by rw [hx]; field_simp
  have hgap : (yOf F : ℝ) * √2 - F = √2 * (1 - Int.fract x) := by
    rw [hy, ← hxs]; ring
  have hpos : 0 < 1 - Int.fract x := by linarith [Int.fract_lt_one x]
  constructor
  · have : 0 < (yOf F : ℝ) * √2 - F := by rw [hgap]; positivity
    linarith
  · have : √2 * (1 - Int.fract x) < 1 := by nlinarith
    linarith

/-- Fiberwise pushforward of a conditional sum. -/
theorem sum_image_fiber {ι : Type*} (X : Finset ι) (g : ι → ℕ) (v : ι → ℝ) (p : ℕ → Prop)
    [DecidablePred p] :
    ∑ x ∈ X.image g, (if p x then ∑ i ∈ X.filter (fun i => g i = x), v i else 0) =
      ∑ i ∈ X, if p (g i) then v i else 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := g) (t := X.image g) (fun i hi => mem_image_of_mem g hi)]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2, if_pos hx]
  · refine (sum_eq_zero fun i hi => ?_).symm
    rw [(mem_filter.1 hi).2, if_neg hx]

/-! ## The assembly -/

/-- **The sieve at one scale.**  A tent mass `c 2^L`, the budget at `(L, c)` and the per-divisor
decay at `(L, m)` give a `Good m` pair with `y < 4^L` prime to the odd `Q < 2^(4L+8)`. -/
theorem sieve_core (L m Q : ℕ) (hQodd : Q % 2 = 1) (hQlt : Q < 2 ^ (4 * L + 8))
    (h5 : 5 ≤ ell L) (c : ℝ)
    (hmass : c * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2))
    (hbud : BudgetAt L c) (hdec : DecAt L m) :
    ∃ p : ℕ × ℕ, AllPhasePell.Good m p ∧ p.2 < 4 ^ L ∧ Nat.Coprime p.2 Q := by
  classical
  have hL0 : L ≠ 0 := by intro h0; simp [ell, h0] at h5
  have hLpos : 1 ≤ L := Nat.one_le_iff_ne_zero.2 hL0
  have haL : aOf L ≤ L := aOf_le L h5
  have hQ0 : Q ≠ 0 := by omega
  -- the family
  set X := (range L).powerset with hX
  set F : Finset ℕ → ℕ := fun S => ∑ i ∈ S, (4 : ℕ) ^ i with hF
  set η : ℝ := (1 / 2) ^ (m + 3) with hη
  set v : Finset ℕ → ℝ := fun S => wT η ((F S : ℝ) / √2) with hv
  set g : Finset ℕ → ℕ := fun S => yOf (F S) with hg
  set W : ℕ → ℝ := fun x => ∑ S ∈ X.filter (fun S => g S = x), v S with hW
  set P := Q.primeFactors.filter (· < 4 ^ aOf L) with hP
  set Pb := Q.primeFactors.filter (fun p => ¬ p < 4 ^ aOf L) with hPb
  set N : ℝ := 2 ^ L with hN
  set ε : ℝ := N * (1 / 2) ^ (400 * ell L ^ 2) with hε
  set loss : ℝ := ∑ S ∈ X.filter (fun S => 0 < v S ∧ ∃ p ∈ Pb, p ∣ g S), v S with hloss
  have hv0 : ∀ S, 0 ≤ v S := fun S => wT_nonneg _ _
  have hXcard : (X.card : ℝ) = N := by rw [hX, card_powerset, card_range]; push_cast; rfl
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have hA : ∀ T : Finset ℕ, SieveBridge.A (X.image g) W T =
      ∑ S ∈ X, if ∀ p ∈ T, p ∣ g S then v S else 0 := fun T => A_image X g v T
  have hA0 : SieveBridge.A (X.image g) W ∅ = ∑ S ∈ X, v S := by
    rw [hA]; simp
  -- the sieve budget
  have hsurv := hbud (X.image g) P W N ε loss Pb.card
    (fun x _ => sum_nonneg fun S _ => hv0 S)
    (fun p hp => (hPprime p hp).two_le)
    (by positivity)
    (by rw [hA0, mul_comm]; exact hmass)
    (by positivity) le_rfl
    (by
      intro T hT
      obtain ⟨hTP, hTt⟩ := mem_filter.1 hT
      have hTP' := mem_powerset.1 hTP
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hPprime p (hTP' hp)
      set d := ∏ p ∈ T, p with hd
      have hdvdQ : d ∣ Q := (prod_dvd_prod_of_subset _ _ _
        (hTP'.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd Q)
      have hdodd : Odd d := Odd.of_dvd_nat (Nat.odd_iff.2 hQodd) hdvdQ
      have hdpos : 0 < d := hdodd.pos
      have hdl : d ≤ 2 ^ (200 * ell L ^ 2) := prod_small_le L (by omega) T hTt
        fun p hp => (mem_filter.1 (hTP' hp)).2
      rw [hA, hA0]
      have hcond : ∀ S, (∀ p ∈ T, p ∣ g S) ↔ d ∣ g S := fun S =>
        all_dvd_iff_prod T hTprime (g S)
      simp_rw [hcond]
      rw [show (∏ p ∈ T, (p : ℝ)) = (d : ℝ) by rw [hd]; push_cast; rfl]
      have := per_divisor_budget X F (ell L) m d hdpos hdl
        (hdec d hdodd hdl)
      rw [hXcard] at this
      exact this)
    (le_trans (card_filter_le _ _) (card_primeFactors_le L Q hQ0 hQlt))
    (le_trans (card_filter_le _ _) (card_primeFactors_le L Q hQ0 hQlt))
    (by
      have hlw := CantorLargeDivisors.large_weight_le (a := aOf L) (b := L - aOf L) Pb
        (fun p hp => not_lt.1 (mem_filter.1 hp).2) X
        (by rw [Nat.add_sub_cancel' haL])
        v g (fun S _ => wT_le_one η (by positivity) _)
        (fun S _ hpos => gap_of_tent_pos m (F S) hpos)
      have e : N * Pb.card / 2 ^ aOf L = Pb.card * (2 : ℝ) ^ (L - aOf L) := by
        have hpow : (2 : ℝ) ^ L = 2 ^ aOf L * 2 ^ (L - aOf L) := by
          rw [← pow_add, Nat.add_sub_cancel' haL]
        rw [hN, hpow]
        field_simp
      rw [e]
      exact hlw)
  -- survivors of the small primes lose at most `loss` to the large ones
  rw [sum_image_fiber X g v (fun x => ∀ p ∈ P, ¬ p ∣ x)] at hsurv
  have hsplit : ∑ S ∈ X, (if ∀ p ∈ P, ¬ p ∣ g S then v S else 0) ≤
      ∑ S ∈ X, (if ∀ p ∈ Q.primeFactors, ¬ p ∣ g S then v S else 0) + loss := by
    rw [hloss, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have h0 := hv0 S
    by_cases hall : ∀ p ∈ Q.primeFactors, ¬ p ∣ g S
    · have hsm : ∀ p ∈ P, ¬ p ∣ g S := fun p hp => hall p (mem_filter.1 hp).1
      rw [if_pos hsm, if_pos hall]
      split_ifs <;> linarith
    · rw [if_neg hall, zero_add]
      by_cases hsm : ∀ p ∈ P, ¬ p ∣ g S
      · rw [if_pos hsm]
        rcases h0.lt_or_eq with hpos | hzero
        · push Not at hall
          obtain ⟨p, hpQ, hpd⟩ := hall
          have hpb : p ∈ Pb :=
            mem_filter.2 ⟨hpQ, fun hlt => hsm p (mem_filter.2 ⟨hpQ, hlt⟩) hpd⟩
          rw [if_pos ⟨hpos, p, hpb, hpd⟩]
        · split_ifs <;> linarith
      · rw [if_neg hsm]; split_ifs <;> linarith
  have hpos : (∑ _S ∈ X, (0 : ℝ)) <
      ∑ S ∈ X, (if ∀ p ∈ Q.primeFactors, ¬ p ∣ g S then v S else 0) := by
    rw [sum_const_zero]; linarith
  obtain ⟨S, hSX, hS⟩ := exists_lt_of_sum_lt hpos
  split_ifs at hS with hall
  · refine ⟨(F S, g S), good_of_tent_pos m S hS, yOf_lt L (F S) hLpos (fourSum_lt L S hSX), ?_⟩
    exact Nat.coprime_of_dvd fun k hk hky hkQ =>
      hall k (Nat.mem_primeFactors.2 ⟨hk, hkQ, hQ0⟩) hky
  · exact absurd hS (lt_irrefl _)

/-- **The off-resonance Cantor sieve, assembled.** -/
theorem cantorSieve_of (m : ℕ) (hB : BudgetComposed) (hM : MeanUniform) (hT : TentMass m) :
    FibSieve.CantorSieve m := by
  obtain ⟨c, hc, L1, hL1⟩ := hT
  obtain ⟨L2, hL2⟩ := hB c hc
  obtain ⟨L3, hL3⟩ := dec_of_mean' hM
  refine ⟨max (max L1 L2) (max L3 (2 ^ (2 * m + 16))), fun L hL Q hQodd hQlt => ?_⟩
  have hL1' : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3' : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLm : 2 ^ (2 * m + 16) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hℓ : 2 * m + 16 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) hLm
  exact sieve_core L m Q hQodd hQlt (by omega) c (hL1 L hL1') (hL2 L hL2') (hL3 L hL3' m hℓ)

end NormalNumbers.SqrtTwoRoutes.CantorAssembly
