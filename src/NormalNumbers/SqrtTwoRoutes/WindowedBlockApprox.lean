/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlock
import NormalNumbers.SqrtTwoRoutes.SwitchBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers Polynomial

/-- Periodicity compares a tail with its shift by p.  At most p digits are lost at the right. -/
theorem periodicOn_approx {x : ℝ} {p a b : ℕ} (hlen : a + p ≤ b)
    (hp : PeriodicOn x p a b) :
    ∃ P : ℤ, |((2 : ℝ)^p - 1) * x - P / 2^a| < 1 / 2^(b-p) := by
  let z := Int.fract x * 2^p
  obtain ⟨P, hP⟩ := LinkGaps.dyadic_approx_of_run (a := Int.fract z) (w := Int.fract x)
    (Int.fract_nonneg z) (Int.fract_nonneg x) (show a ≤ b-p by omega) (fun i hi hi' => by
      rw [CofiniteLink.digitOf_fract_shift (Int.fract_nonneg x)]
      simpa [Nat.add_comm] using hp i hi (by omega))
  let D : ℤ := (2^p - 1) * ⌊x⌋ + ⌊z⌋
  refine ⟨P + D * 2^a, ?_⟩
  have hsplit : ((2 : ℝ)^p - 1) * x = Int.fract z - Int.fract x + D := by
    have hz : z = Int.fract x * 2^p := rfl
    have h1 := Int.fract_add_floor z
    have h2 := Int.fract_add_floor x
    dsimp only [D]
    push_cast
    linear_combination (2^p - 1) * h2.symm + h1.symm + hz
  rw [hsplit]
  have heq : Int.fract z - Int.fract x + D - ((P + D * 2^a : ℤ) : ℝ) / 2^a =
      Int.fract z - Int.fract x - P / 2^a := by push_cast; field_simp; ring
  rwa [heq]

/-- Periods one, two, and three all yield a dyadic approximation to the same number 21x. -/
theorem periodicOn_approx_twentyone {x : ℝ} {p a b : ℕ} (hp₁ : 1 ≤ p) (hp₃ : p ≤ 3)
    (hlen : a + p ≤ b) (hp : PeriodicOn x p a b) :
    ∃ P : ℤ, |21 * x - P / 2^a| < 42 / 2^b := by
  obtain ⟨P,hP⟩ := periodicOn_approx hlen hp
  obtain ⟨t, ht, htpos, htle⟩ : ∃ t : ℕ, (t : ℝ) * (2^p - 1) = 21 ∧ 0 < t ∧ t * 2^p ≤ 42 := by
    interval_cases p
    · exact ⟨21, by norm_num, by decide, by decide⟩
    · exact ⟨7, by norm_num, by decide, by decide⟩
    · exact ⟨3, by norm_num, by decide, by decide⟩
  refine ⟨t * P, ?_⟩
  have hx : 21 * x - ((↑t * P : ℤ) : ℝ) / 2^a =
      (t : ℝ) * ((2^p-1)*x - P/2^a) := by push_cast; rw [← ht]; ring
  rw [hx, abs_mul, abs_of_pos (by exact_mod_cast htpos : (0:ℝ) < t)]
  have hb : (2 : ℝ)^b = 2^(b-p) * 2^p := by rw [← pow_add]; congr 1; omega
  calc (t:ℝ) * |((2:ℝ)^p-1)*x - P/2^a| < t * (1/2^(b-p)) :=
         mul_lt_mul_of_pos_left hP (by exact_mod_cast htpos)
       _ ≤ 42 / 2^b := by
         rw [hb]
         have ht' : (t:ℝ)*2^p ≤ 42 := by exact_mod_cast htle
         field_simp
         nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (2:ℝ)^(b-p) by positivity)]

/-- A dyadic lower bound for 21x caps the end of each periodic piece as a linear
function of its start. The finite threshold K only restricts the start. -/
theorem periodicOn_end_bound {x κ c : ℝ} {K : ℕ} (hκ : 1 ≤ κ) (hc : 0 < c)
    (hlower : ∀ (P : ℤ) (a : ℕ), K ≤ a → c / (2:ℝ)^(κ*a) ≤ |21*x - P/2^a|) :
    ∃ C : ℕ, ∀ p a b : ℕ, K ≤ a → 1 ≤ p → p ≤ 3 → PeriodicOn x p a b →
      (b : ℝ) ≤ κ*a + C := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (42 / c) (by norm_num : (1:ℝ) < 2)
  refine ⟨C+3, fun p a b hKa hp₁ hp₃ hp => ?_⟩
  have ha : (a:ℝ) ≤ κ*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (Nat.cast_nonneg a)]
  by_cases hlen : a+p ≤ b
  · obtain ⟨P,hP⟩ := periodicOn_approx_twentyone hp₁ hp₃ hlen hp
    have h := (hlower P a hKa).trans_lt hP
    have hpow : (2:ℝ)^b < 2^(κ*a + C) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
      have hC' := (div_lt_iff₀ hc).mp hC
      nlinarith [mul_lt_mul_of_pos_right hC' (show 0 < (2:ℝ)^(κ*a) by positivity)]
    rw [← Real.rpow_natCast (2:ℝ) b, Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)] at hpow
    push_cast
    linarith
  · have hshort : b ≤ a+3 := by omega
    have hshort' : (b:ℝ) ≤ a+3 := by exact_mod_cast hshort
    push_cast
    linarith

/-- The Diophantine cost of two successive pieces.  Their prefix, intermediate gap,
and suffix together omit at most T positions. -/
theorem two_periodic_end_bound {x κ c : ℝ} {K : ℕ} (hκ : 1 ≤ κ) (hc : 0 < c)
    (hlower : ∀ (P : ℤ) (a : ℕ), K ≤ a → c / (2:ℝ)^(κ*a) ≤ |21*x - P/2^a|)
    (T : ℕ) : ∃ D : ℝ, ∀ (N L a b u v p q : ℕ), K ≤ N →
      N ≤ a → a ≤ b → b ≤ u → u ≤ v → v ≤ N+L →
      (a-N)+(u-b)+(N+L-v) ≤ T →
      1 ≤ p → p ≤ 3 → 1 ≤ q → q ≤ 3 → PeriodicOn x p a b → PeriodicOn x q u v →
      ((N+L : ℕ):ℝ) ≤ κ^2*N+D := by
  obtain ⟨C,hC⟩ := periodicOn_end_bound hκ hc hlower
  refine ⟨κ*(κ*T+C+T)+C+T, fun N L a b u v p q hK ha hab hbu huv hv hg hp hp' hq hq' hper hper' => ?_⟩
  have h₁ := hC p a b (by omega) hp hp' hper
  have h₂ := hC q u v (by omega) hq hq' hper'
  have e₁ : (a:ℝ) ≤ N+T := by exact_mod_cast (show a ≤ N+T by omega)
  have e₂ : (u:ℝ) ≤ b+T := by exact_mod_cast (show u ≤ b+T by omega)
  have e₃ : ((N+L:ℕ):ℝ) ≤ v+T := by exact_mod_cast (show N+L ≤ v+T by omega)
  have hu : (u:ℝ) ≤ κ*(N+T)+C+T := by
    linarith [mul_le_mul_of_nonneg_left e₁ (show 0 ≤ κ by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ κ by linarith)]

/-- Predicate consumed by the Diophantine result; independent of the graph encoding. -/
def HasTwoPeriodicPieces (T : ℕ) (x : ℝ) (N L : ℕ) : Prop :=
  ∃ a b u v p q : ℕ, N ≤ a ∧ a ≤ b ∧ b ≤ u ∧ u ≤ v ∧ v ≤ N+L ∧
    (a-N)+(u-b)+(N+L-v) ≤ T ∧ 1 ≤ p ∧ p ≤ 3 ∧ 1 ≤ q ∧ q ≤ 3 ∧
    PeriodicOn x p a b ∧ PeriodicOn x q u v

/-- The word quantifier is inside the multiplier quantifier. -/
def CoversTwoBits (x : ℝ) (N L : ℕ) : Prop :=
  ∃ m ∈ ({1,3,5} : Finset ℕ), ∀ d < 2, ∀ e < 2,
    ∃ i, N ≤ i ∧ i < N+L ∧ OccursAt 2 ((m:ℝ)*x) [d,e] i

/-- The only finite-graph input consumed in the word theorems. -/
def TwoPieceExtraction (T : ℕ) : Prop :=
  ∀ x N L, ¬ CoversTwoBits x N L → HasTwoPeriodicPieces T x N L

theorem covers_of_dyadic {T K : ℕ} (H : TwoPieceExtraction T) {x κ c : ℝ}
    (hκ : 1 ≤ κ) (hc : 0 < c)
    (hlower : ∀ (P : ℤ) (a : ℕ), K ≤ a → c / (2:ℝ)^(κ*a) ≤ |21*x - P/2^a|) :
    ∃ D : ℝ, ∀ N L : ℕ, K ≤ N → κ^2*N+D < ((N+L:ℕ):ℝ) → CoversTwoBits x N L := by
  obtain ⟨D,hD⟩ := two_periodic_end_bound hκ hc hlower T
  refine ⟨D, fun N L hN hL => ?_⟩
  by_contra hbad
  obtain ⟨a,b,u,v,p,q,ha,hab,hbu,huv,hv,hg,hp,hp',hq,hq',hh,hh'⟩ := H x N L hbad
  exact (not_lt_of_ge (hD N L a b u v p q hN ha hab hbu huv hv hg hp hp' hq hq' hh hh')) hL

theorem pade_scaled_covers {T k : ℕ} (H : TwoPieceExtraction T)
    (lit : PadeControl.BennettBugeaudPadeTwo) (hk : 2 ≤ k) :
    ∃ D : ℝ, ∀ N L : ℕ, 9*k^3+1 ≤ N →
      (PadeControl.kappa k)^2*N + D < ((N+L:ℕ):ℝ) →
      CoversTwoBits (Real.sqrt (4^k+1)/21) N L := by
  apply covers_of_dyadic H (c := 1/10^7)
  · unfold PadeControl.kappa
    have := PadeControl.logb_48_pos
    have : 0 ≤ Real.logb 2 48 / k := by positivity
    linarith
  · norm_num
  · intro P a ha
    rw [show 21*(Real.sqrt (4^k+1)/21) = Real.sqrt (4^k+1) by ring]
    exact PadeControl.xi_dyadic lit hk P a ha

theorem bauer_scaled_covers {T K : ℕ} (H : TwoPieceExtraction T)
    (lit : SwitchBlock.BauerBennett 1 K) :
    ∃ D : ℝ, ∀ N L : ℕ, K ≤ N →
      (293/200:ℝ)^2*N + D < ((N+L:ℕ):ℝ) →
      CoversTwoBits (Real.sqrt 2/21) N L := by
  apply covers_of_dyadic H (c := 1) (by norm_num) (by norm_num)
  intro P a ha
  have h := lit a ha P
  rw [neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h
  simpa only [show 21*(Real.sqrt 2/21) = Real.sqrt 2 by ring, Nat.cast_one, one_mul, one_div] using h.le

/-- Every sufficiently late window of relative length ε covers the four two-bit words
in a single member of the literal sqrt(2), 3 sqrt(2), 5 sqrt(2) triple. -/
theorem sqrtTwo_covers_eventually {T : ℕ} (H : TwoPieceExtraction T)
    (lit : PairWindow.RidoutDyadic) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N L : ℕ, N₀ ≤ N → ε*N ≤ (L:ℝ) → CoversTwoBits (Real.sqrt 2) N L := by
  have hi : Irrational (21 * Real.sqrt 2) := by
    simpa using irrational_sqrt_two.natCast_mul (m := 21) (by norm_num)
  have halg : IsAlgebraic ℚ (21 * Real.sqrt 2) := by
    refine ⟨Polynomial.X^2-882, fun h => ?_, ?_⟩
    · have hd : (Polynomial.X^2-882 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [h] at hd; simp at hd
    · norm_num [map_ofNat, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  let δ : ℝ := min ε 1 / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith [min_le_right ε (1:ℝ)]
  have hδε : 8*δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (1:ℝ)]
  obtain ⟨c,hc,hl⟩ := lit _ halg hi δ hδ
  obtain ⟨D,hD⟩ := covers_of_dyadic H (K := 0) (x := Real.sqrt 2)
    (show 1 ≤ 1+δ by linarith) hc (fun P a _ => hl P a)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (D/δ)
  refine ⟨N₀, fun N L hN hL => hD N L (by omega) ?_⟩
  have hDN : D < (N:ℝ)*δ := (div_lt_iff₀ hδ).mp
    (hN₀.trans_le (by exact_mod_cast hN))
  have hκ : (1+δ)^2 + δ ≤ 1 + ε := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg N)]

end NormalNumbers.SqrtTwoRoutes.WindowedBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open Polynomial

/-- Liouville gives the literal triple a window ending at 4N + O(1) using
only the finite graph extraction. -/
theorem sqrtTwo_covers_four {T : ℕ} (H : TwoPieceExtraction T) :
    ∃ D : ℝ, ∀ N L : ℕ, 4*(N:ℝ) + D < ((N+L:ℕ):ℝ) → CoversTwoBits (Real.sqrt 2) N L := by
  let f : ℤ[X] := X^2-882
  have hd : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf : f ≠ 0 := by intro hz; rw [hz] at hd; simp at hd
  have hi : Irrational (21 * Real.sqrt 2) := by
    simpa using irrational_sqrt_two.natCast_mul (m := 21) (by norm_num)
  have hroot : eval (21 * Real.sqrt 2) (map (algebraMap ℤ ℝ) f) = 0 := by
    norm_num [f, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨A,hA,h⟩ := Liouville.exists_pos_real_of_irrational_root hi hf hroot
  have hdy : ∀ (P:ℤ) (a:ℕ), 0 ≤ a →
      (1/A) / (2:ℝ)^((2:ℝ)*a) ≤ |21*Real.sqrt 2-P/2^a| := by
    intro P a _
    have hb : ((2^a-1:ℕ):ℝ)+1 = 2^a := by
      push_cast [Nat.cast_sub Nat.one_le_two_pow]; ring
    have hL := h P (2^a-1)
    rw [hb,hd] at hL
    have he : (2:ℝ)^((2:ℝ)*a) = ((2:ℝ)^a)^2 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
    rw [he, div_le_iff₀ (by positivity), div_le_iff₀ hA]
    linarith only [hL]
  obtain ⟨D,hD⟩ := covers_of_dyadic H (by norm_num : (1:ℝ) ≤ 2) (by positivity) hdy
  exact ⟨D, fun N L hL => hD N L (Nat.zero_le _) (by norm_num at *; linarith)⟩

end NormalNumbers.SqrtTwoRoutes.WindowedBlock

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers TriplePin

/-- Convert the graph's two-bit integer code to the digit occurrence used in the number-theory statements. -/
theorem coversTwoBits_of_codes {x : ℝ} {N L : ℕ}
    (h : ∃ m ∈ ({1,3,5} : Finset ℕ), ∀ w < 4, ∃ i, N ≤ i ∧ i < N+L ∧
      2*dg ((m:ℝ)*x) i + dg ((m:ℝ)*x) (i+1) = w) : CoversTwoBits x N L := by
  obtain ⟨m,hm,hh⟩ := h
  refine ⟨m,hm,fun d hd e he => ?_⟩
  obtain ⟨i,hi,hi',hw⟩ := hh (2*d+e) (by omega)
  refine ⟨i,hi,hi',(occursAt_pair_iff _ _ _ _).2 ?_⟩
  have := dg_le ((m:ℝ)*x) (i+1)
  omega

/-- The ordered decomposition accounts for every missing position, even for empty pieces. -/
theorem pieces_of_length_sum {x : ℝ} {T N L a b u v p q : ℕ}
    (ha : N ≤ a) (hb : a ≤ b) (hu : b ≤ u) (hv : u ≤ v) (hend : v ≤ N+L)
    (hlen : L ≤ (b-a)+(v-u)+T) (hp : 1 ≤ p) (hp' : p ≤ 3) (hq : 1 ≤ q) (hq' : q ≤ 3)
    (h₁ : PeriodicOn x p a b) (h₂ : PeriodicOn x q u v) : HasTwoPeriodicPieces T x N L :=
  ⟨a,b,u,v,p,q,ha,hb,hu,hv,hend,by omega,hp,hp',hq,hq',h₁,h₂⟩

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
