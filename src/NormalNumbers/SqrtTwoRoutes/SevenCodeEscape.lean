/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SevenBitPullback
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord

/-!
# Seven seven-bit codes in `√2`, `3√2`, `5√2` force `11` in `√2` by `2n + 17`

* **`seven_sqrt_window`**: if any code in `{14, 47, 56, 59, 62, 98, 122}` occurs at position `n`
  in `m √2` for some `m ∈ {1, 3, 5}`, then `11` occurs in `√2` at a start in `[n, 2n + 17]`.
* **`sqrt_window_of_122`**: `122` distinct seven-bit codes, across the three streams at starts
  in `[N, B]`, give an unscaled `11` at a start in `[N, 2B + 17]`.  No common winning stream or
  pre-designated word is assumed.
* `ten_bit_controls`: each of the other `121` codes is produced from an `11`-free terminating
  ten-bit input by one of `m = 1, 3, 5`.  So `122` is sharp by cardinality for this generic
  implication; the aperiodic assembly realizing it is on paper, not formalized.

Mechanism: a partition into `1920` rational cells shows that a scaled hit pushes an unscaled
phase beyond `2/3` within seven steps.  Under `11`-avoidance the excess over `2/3` quadruples
every two digits, and `sqrtTwo_error_lower` at `H = 3` (`(y_p - 2/3) · 36 · 2^p ≥ 1`) bounds the
escape time.

**Weight.**  A sharp finite target that consumes `√2`'s arithmetic quantitatively.  It claims
no occurrence of any of the seven codes.
-/

namespace NormalNumbers.SqrtTwoRoutes.SevenCodeEscape
open NormalNumbers NormalNumbers.SqrtTwoRoutes.PellBeatty11

def targets : List ℤ := [14,47,56,59,62,98,122]

private def cellCode (j m : ℕ) : ℤ :=
  (j / (15/m) : ℕ) - (128:ℤ)*(j / (1920/m) : ℕ)

private def escapeCell (j i : ℕ) : Prop :=
  1920*(2^i*j/1920)+1280 ≤ 2^i*j ∧ 2^i*(j+1) ≤ 1920*(2^i*j/1920+1)

private instance (j i : ℕ) : Decidable (escapeCell j i) := by unfold escapeCell; infer_instance

set_option maxRecDepth 8192 in
private theorem cells : ∀ j : Fin 1920,
    (([1,3,5] : List ℕ).any fun m => targets.contains (cellCode j m)) →
    ∃ i : Fin 8, escapeCell j i := by decide

private theorem floor_scale (u : ℝ) (j s d : ℕ) (hd : 0 < d) (hs : s*d=1920)
    (hl : (j:ℝ) < 1920*u) (hh : 1920*u < j+1) : ⌊(s:ℝ)*u⌋ = (j/d : ℕ) := by
  have h₁ := Nat.div_mul_le_self j d
  have h₂ := Nat.lt_mul_div_succ j hd
  rw [Nat.mul_comm] at h₂
  have h₃ : j+1 ≤ (j/d+1)*d := by omega
  have h₁' : ((j/d:ℕ):ℝ)*d ≤ j := by exact_mod_cast h₁
  have h₃' : (j:ℝ)+1 ≤ (((j/d:ℕ):ℝ)+1)*d := by exact_mod_cast h₃
  have hsr : (s:ℝ)*d=1920 := by exact_mod_cast hs
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  rw [Int.floor_eq_iff]; simp only [Int.cast_natCast]
  constructor
  · apply le_of_mul_le_mul_right _ hdr
    nlinarith only [h₁',hl,congrArg (fun v : ℝ => v*u) hsr]
  · apply lt_of_mul_lt_mul_right _ hdr.le
    nlinarith only [h₃',hh,congrArg (fun v : ℝ => v*u) hsr]

theorem seven_implies_escape (u : ℝ) (hu : 0 ≤ u ∧ u < 1) (hir : Irrational u)
    (m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5) (hit : ⌊128*Int.fract ((m:ℝ)*u)⌋ ∈ targets) :
    ∃ i ≤ 7, 2/3 < Int.fract ((2:ℝ)^i*u) := by
  let j := ⌊1920*u⌋₊
  have hh : 1920*u < j+1 := Nat.lt_floor_add_one _
  have hl : (j:ℝ) < 1920*u := by
    have hir' := hir.natCast_mul (m:=1920) (by decide)
    exact lt_of_le_of_ne (Nat.floor_le (by linarith : 0 ≤ 1920*u)) (hir'.ne_nat j).symm
  have hj : j < 1920 := by exact_mod_cast (show (j:ℝ)<1920 by linarith)
  have hc : ⌊128*Int.fract ((m:ℝ)*u)⌋ = cellCode j m := by
    have he : 128*Int.fract ((m:ℝ)*u) = (128*m:ℕ)*u - ((128*⌊(m:ℝ)*u⌋:ℤ):ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [he, Int.floor_sub_intCast]
    have h₁ : 0 < 15/m ∧ (128*m)*(15/m)=1920 := by rcases hm with rfl|rfl|rfl <;> decide
    have h₂ : 0 < 1920/m ∧ m*(1920/m)=1920 := by rcases hm with rfl|rfl|rfl <;> decide
    rw [floor_scale u j _ _ h₁.1 h₁.2 hl hh, floor_scale u j _ _ h₂.1 h₂.2 hl hh]
    rfl
  rw [hc] at hit
  have hm' : m ∈ ([1,3,5] : List ℕ) := by simpa using hm
  have hsel : ([1,3,5] : List ℕ).any (fun m => targets.contains (cellCode j m)) :=
    List.any_eq_true.mpr ⟨m,hm',by simpa using hit⟩
  obtain ⟨i,hi⟩ := cells ⟨j,hj⟩ hsel
  set b := 2^i.val*j/1920
  obtain ⟨lo,up⟩ := hi
  have lo' : 1920*(b:ℝ)+1280 ≤ (2:ℝ)^i.val*j := by exact_mod_cast lo
  have up' : (2:ℝ)^i.val*(j+1) ≤ 1920*((b:ℝ)+1) := by exact_mod_cast up
  have hh' := mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ)<2^i.val)
  have hl' := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ)<2^i.val)
  have l : (b:ℝ)+2/3 < 2^i.val*u := by linarith only [lo',hl']
  have h : 2^i.val*u < (b:ℝ)+1 := by linarith only [up',hh']
  refine ⟨i.val,by omega,?_⟩
  rw [fract_eq_sub (b:ℤ) (by push_cast; linarith) (by push_cast; linarith)]
  push_cast; linarith

set_option maxRecDepth 8192 in
theorem ten_bit_controls : ∀ c : Fin 128, (c.val:ℤ) ∉ targets →
    ((List.range 1024).any fun a => (a &&& (a/2)) == 0 &&
      ([1,3,5] : List ℕ).any fun m => ((m*a)%1024)/8 == c.val) = true := by decide

open NormalNumbers.SqrtTwoRoutes.TwoFrequency
open NormalNumbers.SqrtTwoRoutes.WindowedBlock
open NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

theorem eleven_after (x : ℝ) (hx : Irrational x) (n m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5)
    (hit : ⌊128*orb ((m:ℝ)*x) n⌋ ∈ targets) :
    ∃ q ≥ n, OccursAt 2 x [1,1] q := by
  rw [orb_mul] at hit
  have hz : Irrational ((2:ℝ)^n*x) := by
    have := hx.natCast_mul (m:=2^n) (by positivity)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have hu : Irrational (orb x n) := hz.sub_intCast _
  obtain ⟨i,_,hi⟩ :=
    seven_implies_escape (orb x n) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hu m hm hit
  obtain ⟨q,hq,hh⟩ := escape_two_thirds x (n+i)
    (by rwa [NormalNumbers.SqrtTwoRoutes.HoleEntropyWall.orb_add])
  exact ⟨q,by omega,hh⟩

set_option maxRecDepth 4096 in
theorem of_122 (A : Finset (Fin 128)) (hA : 122 ≤ A.card) :
    ∃ c ∈ A, (c.val:ℤ) ∈ targets := by
  classical
  by_contra! H
  have hsub : A ⊆ Finset.univ.filter (fun c : Fin 128 => (c.val:ℤ) ∉ targets) :=
    fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, H c hc⟩
  have hcap : (Finset.univ.filter (fun c : Fin 128 => (c.val:ℤ) ∉ targets)).card = 121 := by decide
  have := Finset.card_le_card hsub
  omega

/-- Distance from the rational boundary, measured in units of 2^(-p). -/
theorem sqrt_margin (p : ℕ) (hp : 2/3 < y p) : 1 ≤ 36 * (2:ℝ)^p * (y p-2/3) := by
  have hz :=
    NormalNumbers.SqrtTwoRoutes.FurstenbergWord.sqrtTwo_error_lower (N:=p) (H:=3) (by decide)
  have hh := hz.trans (round_le _ (3*⌊(2:ℝ)^p*Real.sqrt 2⌋+2))
  have he : (3:ℝ)*2^p*Real.sqrt 2 - ((3*⌊(2:ℝ)^p*Real.sqrt 2⌋+2:ℤ):ℝ) = 3*(y p-2/3) := by
    unfold y Int.fract; push_cast; ring
  norm_num only [Nat.cast_ofNat] at hh
  rw [he, abs_of_pos (by linarith)] at hh
  have h := (div_le_iff₀ (by positivity)).mp hh
  linarith

/-- A phase above two thirds gives adjacent ones by 2p+3 at the latest. -/
theorem sqrt_escape_window (p : ℕ) (hp : 2/3 < y p) :
    ∃ q ≥ p, q ≤ 2*p+3 ∧ OccursAt 2 (Real.sqrt 2) [1,1] q := by
  by_contra! avoid
  let k := (p+3)/2
  have bound (i : ℕ) (hi : i ≤ k) : y (p+2*i) < 3/4 := by
    by_contra! high
    apply avoid (p+2*i) (by omega) (by dsimp [k] at hi; omega)
    exact (NormalNumbers.SqrtTwoRoutes.PellBeatty11.occurs11_iff _).mpr ⟨high,y_lt_one _⟩
  have lift (i : ℕ) : i ≤ k →
      2/3 < y (p+2*i) ∧ y (p+2*i)-2/3 = 4^i*(y p-2/3) := by
    induction i with
    | zero => simp [hp]
    | succ i ih =>
      intro hi
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hv := bound i (by omega)
      have he : y (p+2*(i+1)) = 4*y (p+2*i)-2 := by
        rw [show p+2*(i+1) = p+2*i+2 by ring,y_add]
        norm_num only [Nat.reducePow, OfNat.ofNat]
        change Int.fract (4*y (p+2*i)) = _
        exact fract_eq_sub (2:ℤ) (by norm_num; linarith) (by norm_num; linarith)
      rw [he,pow_succ]; constructor <;> linarith
  have hexp : 4*(2:ℝ)^p ≤ 4^k := by
    calc 4*(2:ℝ)^p = (2:ℝ)^(p+2) := by rw [pow_add]; ring
      _ ≤ 2^(2*k) := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
      _ = 4^k := by rw [pow_mul]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ y p-2/3)
  have hgap := sqrt_margin p hp
  have he := (lift k le_rfl).2
  have hlt := bound k le_rfl
  linarith

theorem seven_sqrt_window (n m : ℕ) (hm : m=1 ∨ m=3 ∨ m=5)
    (hit : ⌊128*orb ((m:ℝ)*Real.sqrt 2) n⌋ ∈ targets) :
    ∃ q ≥ n, q ≤ 2*n+17 ∧ OccursAt 2 (Real.sqrt 2) [1,1] q := by
  rw [orb_mul] at hit
  have hz : Irrational ((2:ℝ)^n*Real.sqrt 2) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      irrational_sqrt_two.natCast_mul (m:=2^n) (by positivity)
  have hu : Irrational (orb (Real.sqrt 2) n) := hz.sub_intCast _
  obtain ⟨i,hi,hy⟩ := seven_implies_escape _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hu m hm hit
  obtain ⟨q,hq,hmax,hh⟩ := sqrt_escape_window (n+i) (by rwa [y_add])
  exact ⟨q,by omega,by omega,hh⟩

/-- From a window with 122 distinct seven-bit codes across the three streams
to an explicit window for adjacent ones in sqrt(2) itself. -/
theorem sqrt_window_of_122 (N B : ℕ) (A : Finset (Fin 128)) (hA : 122 ≤ A.card)
    (hc : ∀ c ∈ A, ∃ m : ℕ, (m=1 ∨ m=3 ∨ m=5) ∧ ∃ n ≥ N, n ≤ B ∧
      ⌊128*orb ((m:ℝ)*Real.sqrt 2) n⌋ = (c.val:ℤ)) :
    ∃ q ≥ N, q ≤ 2*B+17 ∧ OccursAt 2 (Real.sqrt 2) [1,1] q := by
  obtain ⟨c,hcA,ht⟩ := of_122 A hA
  obtain ⟨m,hm,n,hn,hB,he⟩ := hc c hcA
  obtain ⟨q,hq,hu,hit⟩ := seven_sqrt_window n m hm (he ▸ ht)
  exact ⟨q,by omega,by omega,hit⟩

end NormalNumbers.SqrtTwoRoutes.SevenCodeEscape

