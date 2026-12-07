/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LagWord
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Fixed-prime lag floor for every algebraic irrational (kernel-checked)

* `shifted_relation`: an integer polynomial relation for `x` becomes one for the fractional part
  `y` of `H x / P`, with right side `A H^d / P`.
* `lag_floor`: for an odd prime `P` not dividing the constant or `2^k - 1`, the unconditional
  lag floor `N ≤ K (lagc_k(x / P) + 1)^d` (`ChangePoly.changes_of_poly` plus the lag transfer).
* `choose_width`: one of `m + h`, `m + h + 1` is admissible.
* `Small` (OPEN): integer form of arbitrarily small proper Walsh discrepancy at scale `N^(1/d)`.
* `recur`, **`algebraic`**: for EVERY real algebraic irrational `x` of degree `d` there is ONE fixed
  odd prime `P` such that, for every output width, `Small (x / P) d (m + h')` makes every `m`-bit
  word recur in `x`.
* `golden_five`: `P = 3`, `k = 7` for `φ / 3`; all 32 five-bit words of `φ` under the premise.

Weight: the algebraic leg is generic and unconditional; it does not improve the
one-sided penalty criterion for `√2 / 3` (`SqrtThirdWords.sqrt_two_odd`), and the discrepancy
premise remains OPEN.  The fair-coin square-root discussion is for `d = 2` only.
Companion: `SqrtTwoMult` (one-sided single-sum premise, every odd `M`, `√2`).
-/

namespace NormalNumbers.SqrtTwoRoutes.AlgebraicLagFloor
open Polynomial TripleParity TriplePin TwoFrequency ChangeTransfer ChangePoly SqrtThirdLag

/-- A polynomial equation with positive integer right side is preserved after
shifting to the fractional part of H*x/P.  The new right side is A*H^d/P. -/
theorem shifted_relation {x : ℝ} {d H P A : ℕ} (hP : 0 < P) (c : ℕ → ℤ)
    (hc : ∑ i ∈ Finset.range d, (c i : ℝ)*x^(i+1) = A) :
    ∃ e : ℕ → ℤ, ∑ i ∈ Finset.range (d+1),
        (e i : ℝ)*(Int.fract ((H:ℝ)*x/P))^i = ((A*H^d : ℕ):ℝ)/P := by
  let a := ⌊(H:ℝ)*x/P⌋
  let y := Int.fract ((H:ℝ)*x/P)
  let b (i : ℕ) := c i*(P:ℤ)^i*(H:ℤ)^(d-(i+1))
  let F : ℤ[X] := ∑ i ∈ Finset.range d, C (b i)*(X+C a)^(i+1)
  have hdeg : F.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine (natDegree_C_mul_le _ _).trans ?_
    have := natDegree_pow_le (p := (X+C a : ℤ[X])) (n := i+1)
    rw [natDegree_X_add_C,mul_one] at this
    exact this.trans (Finset.mem_range.mp hi)
  refine ⟨F.coeff,?_⟩
  change ∑ i ∈ Finset.range (d+1), (F.coeff i : ℝ)*y^i = _
  have ev := aeval_eq_sum_range' (p:=F) (by omega : F.natDegree < d+1) y
  simp only [zsmul_eq_mul] at ev
  rw [← ev]
  have hp : (P:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have ha : y+(a:ℝ)=(H:ℝ)*x/P := by dsimp [y,a]; rw [add_comm,Int.floor_add_fract]
  have key : (P:ℝ)*(y+a)=(H:ℝ)*x := by rw [ha]; field_simp
  apply (eq_div_iff hp).2
  simp only [F,map_sum,map_mul,map_pow,map_add,aeval_X,eq_intCast]
  push_cast
  rw [Finset.sum_mul,← hc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i+1 ≤ d := Finset.mem_range.mp hi
  have ek := congrArg (fun z : ℝ => z^(i+1)) key
  rw [mul_pow,mul_pow,pow_succ (P:ℝ)] at ek
  have ep : (H:ℝ)^(d-(i+1)) * (H:ℝ)^(i+1)=(H:ℝ)^d := by rw [← pow_add,Nat.sub_add_cancel hi']
  dsimp [b]; push_cast
  simp only [map_mul,map_intCast,map_natCast,map_pow]
  linear_combination (c i:ℝ)*(H:ℝ)^(d-(i+1))*ek + (c i:ℝ)*x^(i+1)*ep

/-- At each nonresonant lag, a polynomial relation of degree d supplies
an N^(1/d)-scale lower bound on binary lag mismatches of x/P. -/
theorem lag_floor {x : ℝ} {d P A k : ℕ} (hd : 0 < d)
    (hp : P.Prime) (hp2 : P ≠ 2) (ha : ¬ P ∣ A) (hk : ¬ P ∣ 2^k-1)
    (c : ℕ → ℤ) (hc : ∑ i ∈ Finset.range d, (c i : ℝ)*x^(i+1) = A) :
    ∃ K : ℕ, ∀ N, N ≤ K * (lagc (dg (x/P)) k N + 1)^d := by
  let H := 2^k-1
  have hHr : (H:ℝ) = (2:ℝ)^k-1 := by
    dsimp [H]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hnd : ∀ n, ¬ P ∣ A*H^d*2^n := by
    intro n hn
    rcases hp.dvd_mul.mp hn with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact ha h
      · exact hk (hp.dvd_of_dvd_pow h)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨e,he⟩ := shifted_relation (H:=H) hp.pos c hc
  obtain ⟨K,hK⟩ := changes_of_poly (Int.fract_nonneg _) (Int.fract_lt_one _) hd e hp.pos
    (Nat.lt_two_pow_self) he hnd
  have hc' (n : ℕ) : changeCount (Int.fract ((H:ℝ)*x/P)) n = changeCount (((2:ℝ)^k-1)*(x/P)) n := by
    rw [Int.fract,sub_eq_add_neg,← Int.cast_neg,hHr,mul_div_assoc]
    unfold changeCount
    simp only [SixLimitPhase.dg_add_int]
  refine ⟨K*2^d+1,fun N => ?_⟩
  cases N with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hv := hK n
    rw [hc'] at hv
    have hb := changes_le_lag (x/P) k n
    set l := lagc (dg (x/P)) k (n+1)
    have hch : changeCount (((2:ℝ)^k-1)*(x/P)) n + 1 ≤ 2*(l+1) := by omega
    have hpow := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hch d)
    rw [mul_pow] at hpow
    have hpos : 1 ≤ (l+1)^d := Nat.one_le_pow _ _ (by omega)
    change n+1 ≤ (K*2^d+1)*(l+1)^d
    rw [add_mul,one_mul,mul_assoc]
    omega

theorem choose_width {P : ℕ} (hP : 1 < P) (k : ℕ) :
    ¬ P ∣ 2^k-1 ∨ ¬ P ∣ 2^(k+1)-1 := by
  by_contra! both
  have h1 : 1 ≤ 2^k := Nat.one_le_two_pow
  have he : 2^(k+1)-1 = 2*(2^k-1)+1 := by rw [pow_succ]; omega
  rw [he] at both
  have hmul := dvd_mul_of_dvd_right both.1 2
  have hh : P ∣ 1 := (Nat.dvd_add_iff_right hmul).mpr both.2
  exact (by omega : ¬ P ≤ 1) (Nat.le_of_dvd (by decide) hh)

/-- For degree d this is the integer form of having arbitrarily small
normalized total proper Walsh discrepancy along a subsequence. -/
def Small (z : ℝ) (d k : ℕ) : Prop :=
  ∀ C : ℕ, ∃ N, C * ((MultPhase.Pk z k N).toNat + C)^d ≤ N

theorem recur {x : ℝ} {d P A m h W : ℕ} (hd : 0 < d)
    (hp : P.Prime) (hp2 : P ≠ 2) (ha : ¬ P ∣ A) (hk : ¬ P ∣ 2^(m+h)-1)
    (c : ℕ → ℤ) (hc : ∑ i ∈ Finset.range d, (c i : ℝ)*x^(i+1) = A)
    (hcap : P ≤ 2^h) (hm : 1 ≤ m) (hW : W < 2^m) (hsmall : Small (x/P) d (m+h)) :
    ∀ L : ℕ, ∃ n ≥ L, MenuCount.code m ((2:ℝ)^n*x) = W := by
  obtain ⟨K,hK⟩ := lag_floor hd hp hp2 ha hk c hc
  have hgap : ∀ B : ℤ, ∃ N, B ≤ (lagc (dg (x/P)) (m+h) N : ℤ) - MultPhase.Pk (x/P) (m+h) N := by
    intro B
    let C := K+B.toNat+2
    obtain ⟨N,hN⟩ := hsmall C
    let Q := (MultPhase.Pk (x/P) (m+h) N).toNat
    let l := lagc (dg (x/P)) (m+h) N
    have h1 : N ≤ K*(l+1)^d := hK N
    have h2 : C*(Q+C)^d ≤ N := hN
    have h3 : K < C := by dsimp [C]; omega
    have h4 : 0 < (Q+C)^d := pow_pos (by omega) _
    have h5 : Q+C < l+1 := by
      by_contra! le
      have h6 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left le d)
      have h7 := Nat.mul_lt_mul_of_pos_right h3 h4
      omega
    refine ⟨N,?_⟩
    have h6 := Int.self_le_toNat B
    have h7 := MultPhase.Pk_nonneg (x/P) (m+h) N
    dsimp [Q,l,C] at h5
    omega
  have hits := LagWord.recur_of_gap (x/P) (hp.odd_of_ne_two hp2) hcap hm hW hgap
  have e : (P:ℝ)*(x/P) = x := by field_simp [show (P:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  simpa only [e] using hits

private theorem root_form {x : ℝ} (hi : Irrational x) (halg : IsAlgebraic ℚ x) :
    ∃ A : ℕ, 0 < A ∧ 0 < (minpoly ℚ x).natDegree ∧ ∃ c : ℕ → ℤ,
      ∑ i ∈ Finset.range (minpoly ℚ x).natDegree, (c i : ℝ)*x^(i+1) = A := by
  obtain ⟨f,hf,hrt⟩ := halg
  obtain ⟨hm,h2,-,hq,hno⟩ := BBCPProof.minpoly_data hi hf (le_refl _) hrt
  let F := minpoly ℚ x
  obtain ⟨cf,den,hd,-,hcf⟩ := BBCPProof.cleared F hm
  have hden : (den:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnz : cf 0 ≠ 0 := by
    intro hz
    have e := hcf 0 (Nat.zero_le _)
    rw [hz,Int.cast_zero] at e
    have hF := (mul_eq_zero.mp e.symm).resolve_right hden
    apply hno 0
    rw [← coeff_zero_eq_eval_zero]
    exact_mod_cast hF
  have hsum : ∑ i ∈ Finset.range (F.natDegree+1), (cf i:ℝ)*x^i = 0 := by
    have ev := aeval_eq_sum_range (p:=F) x
    change aeval x F = 0 at hq
    rw [hq] at ev
    simp only [Rat.smul_def] at ev
    calc
      _ = (∑ i ∈ Finset.range (F.natDegree+1), (F.coeff i:ℝ)*x^i) * den := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi'
        rw [hcf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'))]
        ring
      _ = 0 := by rw [← ev,zero_mul]
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero,mul_one] at hsum
  let sg : ℤ := if cf 0 < 0 then 1 else -1
  have he : (sg : ℝ)*(-(cf 0 : ℝ)) = ((cf 0).natAbs : ℝ) := by
    dsimp [sg]
    split_ifs with h
    · rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast h)]; push_cast; ring
    · rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ cf 0))]
      push_cast; ring
  refine ⟨(cf 0).natAbs,Int.natAbs_pos.mpr hnz,by omega,fun i => sg*cf (i+1),?_⟩
  change ∑ i ∈ Finset.range F.natDegree, ((sg * cf (i + 1) : ℤ):ℝ)*x^(i+1) = _
  simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum]
  rw [show ∑ i ∈ Finset.range F.natDegree, (cf (i+1):ℝ)*x^(i+1) = -(cf 0:ℝ) by linarith]
  exact he

/-- A single prime works at every target width for any real algebraic
irrational.  Each width chooses between the two adjacent input lengths.
The unconditional lag floor and the conditional recurrence use the same choice. -/
theorem algebraic {x : ℝ} (hi : Irrational x) (halg : IsAlgebraic ℚ x) :
    ∃ P : ℕ, P.Prime ∧ P ≠ 2 ∧ ∀ m h : ℕ, 0 < m → P ≤ 2^h →
      ∃ h' ∈ ({h,h+1} : Finset ℕ),
        (∃ K : ℕ, ∀ N, N ≤ K*(lagc (dg (x/P)) (m+h') N+1)^(minpoly ℚ x).natDegree) ∧
        (Small (x/P) (minpoly ℚ x).natDegree (m+h') →
          ∀ W : ℕ, W < 2^m → ∀ L : ℕ, ∃ n ≥ L, MenuCount.code m ((2:ℝ)^n*x) = W) := by
  obtain ⟨A,hA,hd,c,hc⟩ := root_form hi halg
  obtain ⟨P,hbig,hp⟩ := Nat.exists_infinite_primes (A+3)
  have ha : ¬ P ∣ A := fun H => (by omega : ¬ P ≤ A) (Nat.le_of_dvd hA H)
  have hp2 : P ≠ 2 := by omega
  refine ⟨P,hp,hp2,fun m h hm hcap => ?_⟩
  obtain ⟨u,hu,hk⟩ : ∃ u ∈ ({h,h+1} : Finset ℕ), ¬ P ∣ 2^(m+u)-1 := by
    rcases choose_width hp.one_lt (m+h) with h0|h1
    · exact ⟨h,by simp,h0⟩
    · exact ⟨h+1,by simp,by simpa [Nat.add_assoc] using h1⟩
  have hle : h ≤ u := by simp only [Finset.mem_insert,Finset.mem_singleton] at hu; omega
  have hcap' := le_trans hcap (Nat.pow_le_pow_right (by decide) hle)
  exact ⟨u,hu,lag_floor hd hp hp2 ha hk c hc,
    fun hs W hW => recur hd hp hp2 ha hk c hc hcap' hm hW hs⟩

/-- At width five the golden ratio works with the explicit prime three and lag seven. -/
theorem golden_five :
    (∃ K : ℕ, ∀ N, N ≤ K*(lagc (dg (Real.goldenRatio/3)) 7 N+1)^2) ∧
    (Small (Real.goldenRatio/3) 2 7 → ∀ W : ℕ, W < 32 → ∀ L : ℕ,
      ∃ n ≥ L, MenuCount.code 5 ((2:ℝ)^n*Real.goldenRatio) = W) := by
  let c : ℕ → ℤ := fun i => if i=0 then -1 else 1
  have h : ∑ i ∈ Finset.range 2, (c i:ℝ)*Real.goldenRatio^(i+1) = (1:ℕ) := by
    norm_num [Finset.sum_range_succ,c,Real.goldenRatio_sq]
  exact ⟨lag_floor (P:=3) (A:=1) (k:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) c h,fun hs W hW => recur (P:=3) (A:=1) (m:=5) (h:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) c h (by decide) (by decide) hW hs⟩

end NormalNumbers.SqrtTwoRoutes.AlgebraicLagFloor
