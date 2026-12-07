/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.BandDfs
import NormalNumbers.BorelClass.CubeBlock

/-!
# The band of the pencil `x² - 2^L x + c` for every `c`, not only odd `c`

Lane E, lap 14.

`BandZero.band_hit` is stated for odd `c > 1`.  The parity hypothesis is not needed:

* `BandCut c`: the band test without the parity hypothesis (`c`, `c²` free ⇒ a pair in `2c³`
  above its lowest `⌊log₂ c⌋` bits, for both carries).
* `bandCut_two_mul`: `BandCut c → BandCut (2c)` (`2(2c)³ = 16c³`: the cut moves up by one bit and
  the number by four, so the cut of `2c` sees two more bits than the cut of `c`).
* `band_hit_of_cut`: the reduction of `band_hit_of_ok` with `BandCut` in place of `BandOK`.
* `hit_of_quarter`: `x² - 2^L x + 4c` rescales by `x = 2y` to `y² - 2^(L-1) y + c`.
* `band_hit_all_of_ok`, **`band_hit_all`**: under `BandZero`, for `L ≥ 15` and **every** `c ≥ 1`
  with `20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones.
  Odd `c > 1` is `band_hit`; `c ≡ 2 (mod 4)` is the odd case at `c/2`; `4 ∣ c` rescales; the
  powers of two end at `c ∈ {1, 2}`, which is the cube range (`CubeBlock.cubePencil_hit`).
* **`band_hit_all_dfs`**: the same for `15 ≤ L ≤ 86` with no hypothesis (`BandZero.dfs_cert`).
* `band_no_exception_dfs`: so no member of the pencil with `15 ≤ L ≤ 86`, `20c³ + 8c < 4^L` is
  an `Amplify.IsException`, at any height.

Why the family is not trivial: the first `11` of the root sits near bit `5L - 3 log₂ c` at the
earliest (block `2`), which is unbounded over the family; the family is not closed under the
shift.

What is not here: `BandZero` itself (open; equivalent to `BandCarry`), and the range
`c ≳ 2^(2L/3)`.
-/

namespace NormalNumbers.BorelClass.BandZero

open NormalNumbers
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.LacunaryQuadratic (blockY)
open NormalNumbers.BorelClass.LacunarySharp
open NormalNumbers.BorelClass.Amplify (IsException)
open NormalNumbers.SqrtTwoRoutes

/-! ## The cut test without parity -/

/-- The band test for one `c`, with no parity hypothesis: if `c` and `c²` have no two adjacent
ones, then `2c³` with its lowest `⌊log₂ c⌋` bits cut off has two adjacent ones, and so does its
successor. -/
def BandCut (c : ℕ) : Prop :=
  Free c → Free (c ^ 2) → ∀ ε ≤ 1, ¬ Free (2 * c ^ 3 / 2 ^ Nat.log 2 c + ε)

theorem bandCut_of_ok {c : ℕ} (hok : BandOK c) (hc : c % 2 = 1) (h1 : 1 < c) : BandCut c :=
  hok hc h1

/-- **Doubling.**  The cut test passes from `c` to `2c`. -/
theorem bandCut_two_mul {c : ℕ} (hc0 : 0 < c) (h : BandCut c) : BandCut (2 * c) := by
  intro hf hf2 ε hε hfree
  have hfc : Free c := by
    have := hf.div 1
    rwa [pow_one, Nat.mul_div_cancel_left c (by norm_num)] at this
  have hfc2 : Free (c ^ 2) := by
    have := hf2.div 2
    rwa [show (2 * c) ^ 2 = 2 ^ 2 * c ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by norm_num)] at this
  have hlog : Nat.log 2 (2 * c) = Nat.log 2 c + 1 := by
    rw [mul_comm]; exact Nat.log_mul_base (by norm_num) hc0.ne'
  rw [hlog] at hfree
  set m := Nat.log 2 c with hm
  have hpm : 0 < 2 ^ m := by positivity
  have e1 : 2 * (2 * c) ^ 3 / 2 ^ (m + 1) = 4 * (2 * c ^ 3) / 2 ^ m := by
    rw [show 2 * (2 * c) ^ 3 = 2 * (4 * (2 * c ^ 3)) by ring, pow_succ 2 m, mul_comm (2 ^ m) 2,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [e1] at hfree
  set A := 2 * c ^ 3 with hA
  have hdm := Nat.div_add_mod A (2 ^ m)
  have hs : A % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpm
  have e2 : 4 * A / 2 ^ m = 4 * (A / 2 ^ m) + 4 * (A % 2 ^ m) / 2 ^ m := by
    have : 4 * A = 2 ^ m * (4 * (A / 2 ^ m)) + 4 * (A % 2 ^ m) := by
      calc 4 * A = 4 * (2 ^ m * (A / 2 ^ m) + A % 2 ^ m) := by rw [hdm]
        _ = 2 ^ m * (4 * (A / 2 ^ m)) + 4 * (A % 2 ^ m) := by ring
    rw [this, Nat.mul_add_div hpm]
  have ht : 4 * (A % 2 ^ m) / 2 ^ m < 4 := by
    rw [Nat.div_lt_iff_lt_mul hpm]; omega
  rw [e2] at hfree
  have hdiv := hfree.div 2
  have e3 : (4 * (A / 2 ^ m) + 4 * (A % 2 ^ m) / 2 ^ m + ε) / 2 ^ 2
      = A / 2 ^ m + (4 * (A % 2 ^ m) / 2 ^ m + ε) / 4 := by
    generalize 4 * (A % 2 ^ m) / 2 ^ m = t at *
    generalize A / 2 ^ m = q at *
    omega
  rw [e3] at hdiv
  exact h hfc hfc2 _ (by omega) hdiv

/-! ## The reduction, without parity -/

/-- **The band, from the cut test.**  If `c ≥ 1` passes `BandCut` and `20c³ + 8c < 4^L`, then
every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones.  (The proof is that of
`band_hit_of_ok`, which did not use the parity of `c`.) -/
theorem band_hit_of_cut {L c : ℕ} (hcut : BandCut c) (hc0 : 0 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  push Not at hno
  have hfree := TopSquare.free_floor hx0.le hx1 hno (5 * L)
  set m := Nat.log 2 c with hm
  have hc0' : c ≠ 0 := by omega
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0'
  have hm2 : c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have hc2m : c ≤ 2 * 2 ^ m := by rw [pow_succ] at hm2; omega
  have hc3 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp at hS; omega
    · exact hL
  have h2a : 2 * 1 ≤ 2 ^ L := by
    calc 2 * 1 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  have hmk : 2 ^ m ≤ c * 4 ^ (L * 2) :=
    le_trans hm1 (Nat.le_mul_of_pos_right c (by positivity))
  have hSw : 2 * block 1 c (2 + 1) + 8 * 2 ^ m * (1 * c) < 2 ^ m * 4 ^ L := by
    have hb : block 1 c (2 + 1) = 5 * c ^ 4 := by
      simp [block, catalan_three]
    have e1 : 10 * c ^ 4 ≤ 20 * c ^ 3 * 2 ^ m := by
      calc 10 * c ^ 4 = 10 * c ^ 3 * c := by ring
        _ ≤ 10 * c ^ 3 * (2 * 2 ^ m) := Nat.mul_le_mul_left _ hc2m
        _ = 20 * c ^ 3 * 2 ^ m := by ring
    have e2 : 2 ^ m * (20 * c ^ 3 + 8 * c) < 2 ^ m * 4 ^ L :=
      Nat.mul_lt_mul_of_pos_left hS (by positivity)
    rw [hb]
    calc 2 * (5 * c ^ 4) + 8 * 2 ^ m * (1 * c) = 10 * c ^ 4 + 2 ^ m * (8 * c) := by ring
      _ ≤ 20 * c ^ 3 * 2 ^ m + 2 ^ m * (8 * c) := Nat.add_le_add_right e1 _
      _ = 2 ^ m * (20 * c ^ 3 + 8 * c) := by ring
      _ < 2 ^ m * 4 ^ L := e2
  have hroot1 : ((1 : ℕ) : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
    rw [Nat.cast_one, one_mul]; exact hroot
  obtain ⟨wlo, whi⟩ := floor_window 1 c L 2 m one_pos hc0 h2a hmk hSw x hx1 hroot1
  have h5 : (2 * 2 + 1) * L = 5 * L := by ring
  rw [h5] at wlo whi
  set N := ⌊(2 : ℝ) ^ (5 * L) * x⌋₊ with hN
  have hN1 : blockY 1 c L 2 ≤ N := Nat.le_floor (by exact_mod_cast wlo)
  have hN2 : N < blockY 1 c L 2 + 2 ^ m :=
    (Nat.floor_lt (by positivity)).2 (by exact_mod_cast whi)
  obtain ⟨T, hT⟩ : ∃ T, N = blockY 1 c L 2 + T := ⟨N - blockY 1 c L 2, by omega⟩
  have hTm : T < 2 ^ m := by omega
  rw [blockY_two] at hT
  have hlow : 2 * c ^ 3 + T < 4 ^ L := by omega
  have hc2 : c ^ 2 < 4 ^ L := by omega
  have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  have h4p : 0 < 4 ^ L := by positivity
  have hNe : N = 4 ^ L * (c * 4 ^ L + c ^ 2) + (2 * c ^ 3 + T) := by rw [hT]; ring
  have hmod1 : N % 4 ^ L = 2 * c ^ 3 + T := by
    rw [hNe, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
  have hdiv1 : N / 4 ^ L = c * 4 ^ L + c ^ 2 := by
    rw [hNe, Nat.mul_add_div h4p, Nat.div_eq_of_lt hlow, add_zero]
  have hmod2 : (N / 4 ^ L) % 4 ^ L = c ^ 2 := by
    rw [hdiv1, show c * 4 ^ L + c ^ 2 = 4 ^ L * c + c ^ 2 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc2]
  have hdiv2 : N / 4 ^ L / 4 ^ L = c := by
    rw [hdiv1, show c * 4 ^ L + c ^ 2 = 4 ^ L * c + c ^ 2 by ring, Nat.mul_add_div h4p,
      Nat.div_eq_of_lt hc2, add_zero]
  have fC : Free c := by
    have := (hfree.div (2 * L)).div (2 * L)
    rwa [← h4, hdiv2] at this
  have fC2 : Free (c ^ 2) := by
    have := (hfree.div (2 * L)).mod (2 * L)
    rwa [← h4, hmod2] at this
  have fLow : Free (2 * c ^ 3 + T) := by
    have := hfree.mod (2 * L)
    rwa [← h4, hmod1] at this
  have hpm : 0 < 2 ^ m := by positivity
  set A := 2 * c ^ 3 with hA
  have hsplit : A + T = 2 ^ m * (A / 2 ^ m) + (A % 2 ^ m + T) := by
    have := Nat.div_add_mod A (2 ^ m); omega
  have hcut' : (A + T) / 2 ^ m = A / 2 ^ m + (A % 2 ^ m + T) / 2 ^ m := by
    rw [hsplit, Nat.mul_add_div hpm]
  have hε : (A % 2 ^ m + T) / 2 ^ m ≤ 1 := by
    have h1' : A % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpm
    have : (A % 2 ^ m + T) / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpm]; omega
    omega
  have fCut : Free (A / 2 ^ m + (A % 2 ^ m + T) / 2 ^ m) := by
    rw [← hcut']; exact fLow.div m
  exact hcut fC fC2 _ hε fCut

/-! ## Rescaling and the bridge to `OccursAt` -/

/-- `OccursAt` gives the floor form used in this lane. -/
theorem nat_hit_of_occurs {x : ℝ} (hx0 : 0 ≤ x) (h : ∃ n, OccursAt 2 x [1, 1] n) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  obtain ⟨n, hn⟩ := h
  rw [QuadHeight.occurs_iff_floor] at hn
  have h0 : (0 : ℝ) ≤ 2 ^ (n + 2) * x := by positivity
  rw [← Int.natCast_floor_eq_floor h0] at hn
  exact ⟨n, by omega⟩

/-- The floor form gives `OccursAt`. -/
theorem occurs_of_nat_hit {x : ℝ} (hx0 : 0 ≤ x) (h : ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3) :
    ∃ n, OccursAt 2 x [1, 1] n := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [QuadHeight.occurs_iff_floor]
  have h0 : (0 : ℝ) ≤ 2 ^ (n + 2) * x := by positivity
  rw [← Int.natCast_floor_eq_floor h0]
  omega

/-- **Rescaling by four.**  A root `x ∈ (0,1)` of `x² - 2^L x + 4c` with no `11` gives the root
`x/2 ∈ (0,1)` of `y² - 2^(L-1) y + c` with no `11`; stated contrapositively. -/
theorem hit_of_quarter {L c : ℕ} (hL : 1 ≤ L) (x : ℝ) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + ((4 * c : ℕ) : ℝ) = 0)
    (hy : (x / 2) ^ 2 - 2 ^ (L - 1) * (x / 2) + (c : ℝ) = 0 →
      ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * (x / 2)⌋₊ % 4 = 3) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hyroot : (x / 2) ^ 2 - 2 ^ (L' + 1 - 1) * (x / 2) + (c : ℝ) = 0 := by
    rw [Nat.add_sub_cancel]
    push_cast at hroot
    rw [pow_succ] at hroot
    linear_combination hroot / 4
  obtain ⟨n, hn⟩ := hy hyroot
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exfalso
    have hlt : ⌊(2 : ℝ) ^ (0 + 2) * (x / 2)⌋₊ < 2 := by
      rcases le_or_gt 0 ((2 : ℝ) ^ (0 + 2) * (x / 2)) with hnn | hneg
      · rw [Nat.floor_lt hnn]; push_cast; linarith
      · rw [Nat.floor_of_nonpos hneg.le]; norm_num
    omega
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine ⟨n', ?_⟩
    have e : (2 : ℝ) ^ (n' + 1 + 2) * (x / 2) = 2 ^ (n' + 2) * x := by
      rw [pow_succ]; ring
    rw [e] at hn
    exact hn

/-! ## The band for every `c` -/

/-- **The band for every `c`, from the odd band tests below `c`.**  If `BandOK d` holds for every
`d ≤ c`, `20c³ + 8c < 4^L` and `4^10 c ≤ 4^L`, then every root `x ∈ (0,1)` of `x² - 2^L x + c` has
two adjacent ones. -/
theorem band_hit_all_of_ok : ∀ c : ℕ, 0 < c → (∀ d ≤ c, BandOK d) → ∀ L : ℕ,
    20 * c ^ 3 + 8 * c < 4 ^ L → 4 ^ 10 * c ≤ 4 ^ L → ∀ x : ℝ, 0 < x → x < 1 →
    x ^ 2 - 2 ^ L * x + c = 0 → ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc0 hok L hS h10 x hx0 hx1 hroot
    have hL10 : 10 ≤ L := by
      by_contra hlt
      push Not at hlt
      have h1 : (4 : ℕ) ^ L < 4 ^ 10 := Nat.pow_lt_pow_right (by norm_num) hlt
      have h2 : 4 ^ 10 * 1 ≤ 4 ^ 10 * c := Nat.mul_le_mul_left _ hc0
      omega
    have h410 : (4 : ℕ) ^ 10 ≤ 4 ^ L := Nat.pow_le_pow_right (by norm_num) hL10
    have hsmall : ∀ c₀ : ℕ, 0 < c₀ → c₀ ≤ 2 → c = c₀ →
        ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
      intro c₀ h0 h2 he
      subst he
      refine nat_hit_of_occurs hx0.le
        (CubeBlock.cubePencil_hit L c hL10 h0 ?_ x hx1 hroot)
      have : c ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left h2 4
      have h4 : (4 : ℕ) ^ 10 = 1048576 := by norm_num
      omega
    rcases Nat.lt_or_ge c 3 with hc3 | hc3
    · exact hsmall c hc0 (by omega) rfl
    have hmod : c % 2 = 1 ∨ c % 4 = 2 ∨ c % 4 = 0 := by omega
    rcases hmod with hodd | h2 | h4
    · exact band_hit_of_ok (hok c le_rfl) hodd (by omega) hS x hx0 hx1 hroot
    · obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      have hc'odd : c' % 2 = 1 := by omega
      have hc'1 : 1 < c' := by omega
      exact band_hit_of_cut
        (bandCut_two_mul (by omega) (bandCut_of_ok (hok c' (by omega)) hc'odd hc'1))
        hc0 hS x hx0 hx1 hroot
    · obtain ⟨c', rfl⟩ : ∃ c', c = 4 * c' := ⟨c / 4, by omega⟩
      have hc'0 : 0 < c' := by omega
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      refine hit_of_quarter (by omega) x hx1 hroot fun hyroot => ?_
      rw [Nat.add_sub_cancel] at hyroot
      have hS' : 20 * c' ^ 3 + 8 * c' < 4 ^ L' := by
        rw [pow_succ 4 L'] at hS
        have : 20 * (4 * c') ^ 3 = 4 * (320 * c' ^ 3) := by ring
        have h3 : 0 ≤ c' ^ 3 := Nat.zero_le _
        omega
      have h10' : 4 ^ 10 * c' ≤ 4 ^ L' := by
        rw [pow_succ 4 L'] at h10
        have : 4 ^ 10 * (4 * c') = 4 ^ 10 * c' * 4 := by ring
        omega
      exact ih c' (by omega) hc'0 (fun d hd => hok d (by omega)) L' hS' h10' (x / 2)
        (by positivity) (by linarith) hyroot

/-- `20c³ + 8c < 4^L` and `L ≥ 15` give `4^10 c ≤ 4^L`. -/
theorem size_of_band {L c : ℕ} (hL : 15 ≤ L) (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) :
    4 ^ 10 * c ≤ 4 ^ L := by
  by_contra hgt
  push Not at hgt
  obtain ⟨e, rfl⟩ : ∃ e, L = 15 + e := ⟨L - 15, by omega⟩
  -- `c > 4^(5+e)`, so `c³ > 4^(15+3e) ≥ 4^(15+e)`
  have hc : 4 ^ (5 + e) < c := by
    have e1 : (4 : ℕ) ^ (15 + e) = 4 ^ 10 * 4 ^ (5 + e) := by rw [← pow_add]; congr 1; omega
    rw [e1] at hgt
    exact Nat.lt_of_mul_lt_mul_left hgt
  have h3 : (4 ^ (5 + e)) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc.le 3
  have e2 : ((4 : ℕ) ^ (5 + e)) ^ 3 = 4 ^ (15 + e) * 4 ^ (2 * e) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h1 : 1 ≤ 4 ^ (2 * e) := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ (15 + e) * 1 ≤ 4 ^ (15 + e) * 4 ^ (2 * e) := Nat.mul_le_mul_left _ h1
  omega

/-- **The band for every `c`, under `BandZero`.**  For `L ≥ 15` and every `c ≥ 1` with
`20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
@[blueprint (title := "BandZero gives zero exceptions on x^2 - 2^L x + c for every c >= 1 with 20c^3 + 8c < 4^L, L >= 15")]
theorem band_hit_all (h : BandZero) {L c : ℕ} (hL : 15 ≤ L) (hc0 : 0 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 :=
  band_hit_all_of_ok c hc0 (fun d _ => h d) L hS (size_of_band hL hS) x hx0 hx1 hroot

/-- **The band for every `c` and `15 ≤ L ≤ 86`, unconditionally.** -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for every c >= 1 with 20c^3 + 8c < 4^L, 15 <= L <= 86")]
theorem band_hit_all_dfs {L c : ℕ} (hL : 15 ≤ L) (hL' : L ≤ 86) (hc0 : 0 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  have hcB : c < 2 ^ 56 := by
    by_contra hge
    push Not at hge
    have h3 : (2 ^ 56) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hge 3
    have h4 : 4 ^ L ≤ 4 ^ 86 := Nat.pow_le_pow_right (by norm_num) hL'
    have : (20 : ℕ) * (2 ^ 56) ^ 3 > 4 ^ 86 := by norm_num
    omega
  exact band_hit_all_of_ok c hc0 (fun d hd => bandOK_lt_dfs (by omega)) L hS
    (size_of_band hL hS) x hx0 hx1 hroot

/-- No member of the pencil with `15 ≤ L ≤ 86` and `20c³ + 8c < 4^L` is an
`Amplify.IsException`, at any height. -/
theorem band_no_exception_dfs {L c : ℕ} (H : ℕ) (hL : 15 ≤ L) (hL' : L ≤ 86) (hc0 : 0 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ¬ IsException H x := by
  rintro ⟨-, hx0, hx1, hfree, -⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le
    (band_hit_all_dfs hL hL' hc0 hS x hx0 hx1 hroot)
  exact hfree n hn

end NormalNumbers.BorelClass.BandZero
