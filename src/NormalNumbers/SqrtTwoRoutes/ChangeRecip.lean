/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangeSqrt

/-!
# Every binary word `Ω(√T)` times in one `√2 / q`, `q` a positive integer 🧮

Goal: remove the unknown odd numerator `o` of `ChangeSqrt.word_fixed_multiplier`.

* `const_block`, `block_change'`: an `L`-bit block `0 < c < 2^L - 1` has an internal change.
* `Bg a b N = ⌊a 2^N / b⌋`.  `Bg_step`: if `b ∤ a 2^N` and `b < 2^L`, then the low `L`-bit block of
  `Bg (N + L) = 2^L Bg N + ⌊2^L r / b⌋` (`r = a 2^N mod b ≠ 0`) is neither `0` nor `2^L - 1`, so
  `V` grows by one.  No modular order and no reduction of `a / b` are needed.
  `Bg_lower`: `N / L ≤ V (Bg a b N)` when `b ∤ a 2^n` for every `n` (`a / b` non-dyadic).
* `near`: `0 ≤ u < 1/2`, `u² = a / b` give `A² / 2^N ≤ Bg a b N ≤ A² / 2^N + 2`, `A = ⌊2^N u⌋`.
* **`changes_of_sq`**: `N ≤ 11 L (changeCount u N + 1)²` for every such `u` and `N`.
* **`changes_sqrt_two_div`**: `u = √2 / (3M)`, `M ≥ 1`: `N ≤ 99 M² (changeCount u N + 1)²`.
* **`word_reciprocal`**: for every binary word `W` (length `k`, `H = cH k = (2^k)!`,
  `M = (3 · 2^k)!`), one positive integer `q` with `q · o = 3 H M` for some odd `o < 3 · 2^k` has
  `κ √T ≤ K · occCount (√2 / q) W (T + C)` at arbitrarily large `T`.

Weight.  The change bounds are special cases of Kaneko, J. Aust. Math. Soc. (2010), Theorem 1.1
(prior art), proved elementarily.  The word corollary is for `√2 / q` with `q` depending on `W`
and between `3HM / (3 · 2^k)` and `3HM`; it does not give `q = 1`, and nothing is said about `11` in
`√2` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.ChangeRecip

open NormalNumbers TriplePin ChangeTransfer OnesTransfer QuadraticOnes ChangeSqrt
open scoped Classical

/-! ## A non-constant block has an internal change -/

lemma const_block : ∀ L c, c < 2 ^ L →
    (∀ t, t + 1 < L → c / 2 ^ t % 2 = c / 2 ^ (t + 1) % 2) → c = 0 ∨ c = 2 ^ L - 1 := by
  intro L
  induction L with
  | zero => intro c hc _; left; simpa using hc
  | succ L ih =>
    intro c hc h
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp at hc ⊢; omega
    · have hc' : c / 2 < 2 ^ L := by rw [pow_succ] at hc; omega
      have h' : ∀ t, t + 1 < L → (c / 2) / 2 ^ t % 2 = (c / 2) / 2 ^ (t + 1) % 2 := by
        intro t ht
        have := h (t + 1) (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ']
        exact this
      have h0 := h 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0
      obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
      have hP : 0 < 2 ^ j := by positivity
      have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have e2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, pow_succ]; ring
      rcases ih (c / 2) hc' h' with e | e
      · left; omega
      · right; rw [e2]; rw [e1] at e; omega

lemma block_change' {L c : ℕ} (hc : c < 2 ^ L) (h0 : c ≠ 0) (h1 : c ≠ 2 ^ L - 1) :
    ∃ t, t + 1 < L ∧ c / 2 ^ t % 2 ≠ c / 2 ^ (t + 1) % 2 := by
  by_contra hne
  push Not at hne
  rcases const_block L c hc hne with e | e
  · exact h0 e
  · exact h1 e

/-! ## `⌊a 2^N / b⌋` for non-dyadic `a / b` -/

/-- `Bg a b N = ⌊a 2^N / b⌋`. -/
def Bg (a b N : ℕ) : ℕ := a * 2 ^ N / b

lemma Bg_step {a b L : ℕ} (N : ℕ) (hb : 0 < b) (hL : b < 2 ^ L) (hnd : ¬ b ∣ a * 2 ^ N) :
    V (Bg a b N) + 1 ≤ V (Bg a b (N + L)) := by
  set B := Bg a b N
  set r := a * 2 ^ N % b
  have hrb : r < b := Nat.mod_lt _ hb
  have hr0 : r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hdiv : a * 2 ^ N = b * B + r := (Nat.div_add_mod _ _).symm
  set P := 2 ^ L with hPdef
  have hP : 0 < P := by positivity
  set c := P * r / b
  have hBL : Bg a b (N + L) = P * B + c := by
    simp only [Bg]
    rw [pow_add, ← mul_assoc, hdiv,
      show (b * B + r) * P = P * r + b * (P * B) by ring, Nat.add_mul_div_left _ _ hb]
    omega
  have hcP : c < P := by
    rw [Nat.div_lt_iff_lt_mul hb]
    exact mul_lt_mul_of_pos_left hrb hP
  have hc0 : c ≠ 0 := by
    have : 1 ≤ c := by
      rw [Nat.le_div_iff_mul_le hb]
      have : P ≤ P * r := Nat.le_mul_of_pos_right P (by omega)
      omega
    omega
  have hc1 : c ≠ P - 1 := by
    have : c < P - 1 := by
      rw [Nat.div_lt_iff_lt_mul hb]
      have e : P * b = P * r + P * (b - r) := by rw [← Nat.mul_add]; congr 1; omega
      have h1 : P ≤ P * (b - r) := Nat.le_mul_of_pos_right P (by omega)
      have e2 : (P - 1) * b = P * b - b := by rw [Nat.sub_mul, one_mul]
      have h3 : b ≤ P * b := Nat.le_mul_of_pos_left b hP
      omega
    omega
  obtain ⟨t, ht, hbit⟩ := block_change' hcP hc0 hc1
  set n := P * B + c
  have key : ∀ s, s < L → n / 2 ^ s % 2 = c / 2 ^ s % 2 := by
    intro s hs
    have hsplit : P = 2 ^ s * 2 * 2 ^ (L - 1 - s) := by
      rw [hPdef, ← pow_succ, ← pow_add]; congr 1; omega
    have e : n = c + 2 ^ s * (2 * (2 ^ (L - 1 - s) * B)) := by
      simp only [n]; rw [hsplit]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity)]
    omega
  have hb1 := key t (by omega)
  have hb2 := key (t + 1) (by omega)
  have hch := V_change n t
  rw [if_neg (by rw [hb1, hb2]; exact hbit)] at hch
  have hsh : V B ≤ V (n / 2 ^ (t + 1)) := by
    have e : B = (n / 2 ^ (t + 1)) / 2 ^ (L - 1 - t) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show t + 1 + (L - 1 - t) = L by omega, ← hPdef]
      simp only [n]
      rw [show P * B + c = c + P * B by ring, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hcP]
      ring
    rw [e]; exact V_div_pow_le _ _
  rw [hBL]
  omega

lemma Bg_mono (a b N : ℕ) : V (Bg a b N) ≤ V (Bg a b (N + 1)) := by
  have e : Bg a b (N + 1) / 2 = Bg a b N := by
    simp only [Bg]
    rw [Nat.div_div_eq_div_mul, pow_succ, ← mul_assoc, Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [← e]; exact V_half_le _

lemma Bg_lower {a b L : ℕ} (hb : 0 < b) (hL : b < 2 ^ L) (hnd : ∀ n, ¬ b ∣ a * 2 ^ n) (N : ℕ) :
    N / L ≤ V (Bg a b N) := by
  have h6 : ∀ q, q ≤ V (Bg a b (L * q)) := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      have := Bg_step (L * q) hb hL (hnd _)
      rw [show L * (q + 1) = L * q + L by ring]; omega
  have hmono : ∀ x y, x ≤ y → V (Bg a b x) ≤ V (Bg a b y) := by
    intro x y hxy
    induction y with
    | zero => have : x = 0 := by omega
              subst this; exact le_rfl
    | succ y ih =>
      rcases Nat.lt_or_ge x (y + 1) with h | h
      · exact (ih (by omega)).trans (Bg_mono a b y)
      · have : x = y + 1 := by omega
        subst this; exact le_rfl
  have hle : L * (N / L) ≤ N := Nat.mul_div_le N L
  exact (h6 (N / L)).trans (hmono _ _ hle)

/-! ## The square `A²` and `Bg` -/

lemma Acode_eq' {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1 / 2) (N : ℕ) :
    (Acode u N : ℝ) = ⌊(2 : ℝ) ^ N * u⌋ := by
  rw [floor_code hu0 (by linarith)]
  unfold Acode; push_cast
  apply Finset.sum_congr rfl; intro j _; ring

/-- `A² / 2^N ≤ Bg a b N ≤ A² / 2^N + 2` when `u² = a / b`, `0 ≤ u < 1/2`. -/
lemma near {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1 / 2) {a b : ℕ} (hb : 0 < b)
    (hsq : u ^ 2 = (a : ℝ) / b) (N : ℕ) :
    Acode u N ^ 2 / 2 ^ N ≤ Bg a b N ∧ Bg a b N ≤ Acode u N ^ 2 / 2 ^ N + 2 := by
  set A := Acode u N
  have hA := Acode_eq' hu0 hu N
  have hlo : (A : ℝ) ≤ 2 ^ N * u := by rw [hA]; exact Int.floor_le _
  have hhi : 2 ^ N * u < (A : ℝ) + 1 := by rw [hA]; exact Int.lt_floor_add_one _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set P := 2 ^ N with hPdef
  have hP : 0 < P := by positivity
  have hPR : ((P : ℕ) : ℝ) = (2 : ℝ) ^ N := by simp [P]
  have hsq' : (2 ^ N * u) ^ 2 * b = a * ((P : ℝ) * P) := by
    rw [mul_pow, hsq, hPR]; field_simp
  have hu0' : (0 : ℝ) ≤ 2 ^ N * u := by positivity
  have f1 : b * A ^ 2 ≤ a * (P * P) := by
    have h := pow_le_pow_left₀ hA0 hlo 2
    have : ((b * A ^ 2 : ℕ) : ℝ) ≤ ((a * (P * P) : ℕ) : ℝ) := by
      push_cast; rw [← hsq']; nlinarith
    exact_mod_cast this
  have f2 : a * (P * P) < b * (A + 1) ^ 2 := by
    have h := pow_lt_pow_left₀ hhi hu0' (by norm_num : (2 : ℕ) ≠ 0)
    have : ((a * (P * P) : ℕ) : ℝ) < ((b * (A + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; rw [← hsq']; nlinarith
    exact_mod_cast this
  have f3 : 2 * A < P := by
    have h := mul_lt_mul_of_pos_left hu (by positivity : (0 : ℝ) < 2 ^ N)
    have : ((2 * A : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by push_cast; rw [hPR]; linarith
    exact_mod_cast this
  set Bq := A ^ 2 / P
  have q1 : Bq * P ≤ A ^ 2 := Nat.div_mul_le_self _ _
  have q2 : A ^ 2 < (Bq + 1) * P := by
    have := Nat.lt_mul_div_succ (A ^ 2) hP; rw [mul_comm] at this; exact this
  constructor
  · simp only [Bg]
    rw [Nat.le_div_iff_mul_le hb]
    have g : b * (Bq * P) ≤ b * A ^ 2 := Nat.mul_le_mul_left b q1
    have h1 : (Bq * b) * P ≤ (a * P) * P := by nlinarith
    exact Nat.le_of_mul_le_mul_right h1 hP
  · show a * P / b ≤ Bq + 2
    have hlt : a * P < (Bq + 3) * b := by
      have g1 : b * A ^ 2 < b * ((Bq + 1) * P) := mul_lt_mul_of_pos_left q2 hb
      have g2 : b * (2 * A) ≤ b * P := Nat.mul_le_mul_left b f3.le
      have g3 : b ≤ b * P := Nat.le_mul_of_pos_right b hP
      have h2 : (a * P) * P < ((Bq + 3) * b) * P := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right h2
    have := (Nat.div_lt_iff_lt_mul hb).2 hlt
    omega

/-- **`Ω(√N)` changes for every `u ∈ [0, 1/2)` with a non-dyadic rational square**:
`N ≤ 11 L (changeCount u N + 1)²` whenever `u² = a / b`, `b < 2^L`, and `b ∤ a 2^n` for all `n`. -/
theorem changes_of_sq {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1 / 2) {a b L : ℕ} (hb : 0 < b)
    (hL : b < 2 ^ L) (hsq : u ^ 2 = (a : ℝ) / b) (hnd : ∀ n, ¬ b ∣ a * 2 ^ n) (N : ℕ) :
    N ≤ 11 * L * (changeCount u N + 1) ^ 2 := by
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL; omega
    · exact h
  have hlow := Bg_lower hb hL hnd N
  obtain ⟨h1, h2⟩ := near hu0 hu hb hsq N
  have hV3 := V_sq_le u N
  set A := Acode u N
  have hV1 : V (Bg a b N) ≤ V (A ^ 2 / 2 ^ N) + 2 := by
    have e : Bg a b N = A ^ 2 / 2 ^ N + (Bg a b N - A ^ 2 / 2 ^ N) := by omega
    rw [e]
    have := V_add_le (A ^ 2 / 2 ^ N) (Bg a b N - A ^ 2 / 2 ^ N)
    omega
  have hV2 := V_div_pow_le (A ^ 2) N
  set ch := changeCount u N
  set X := (ch + 1) ^ 2
  have e1 : (ch + 2) ^ 2 ≤ 4 * X := by
    have := Nat.pow_le_pow_left (show ch + 2 ≤ 2 * (ch + 1) by omega) 2
    rwa [mul_pow] at this
  have e2 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hq : N / L ≤ 10 * X := by omega
  have hlt : N < L * (N / L + 1) := Nat.lt_mul_div_succ N hL0
  have h3 : L * (N / L + 1) ≤ L * (10 * X + 1) := Nat.mul_le_mul_left L (by omega)
  have h4 : L ≤ L * X := Nat.le_mul_of_pos_right L (by omega)
  have e3 : 11 * L * X = 10 * (L * X) + L * X := by ring
  have e4 : L * (10 * X + 1) = 10 * (L * X) + L := by ring
  omega

/-! ## `u = √2 / (3M)` -/

/-- `u = √2 / (3M)`. -/
noncomputable def uM (M : ℕ) : ℝ := Real.sqrt 2 / (3 * M)

lemma uM_pos {M : ℕ} (hM : 0 < M) : 0 < uM M := by
  unfold uM; have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

lemma uM_lt_half {M : ℕ} (hM : 0 < M) : uM M < 1 / 2 := by
  unfold uM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma uM_sq {M : ℕ} (hM : 0 < M) : uM M ^ 2 = ((2 : ℕ) : ℝ) / ((9 * M ^ 2 : ℕ) : ℝ) := by
  unfold uM
  have : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

lemma uM_nondyadic (M n : ℕ) : ¬ 9 * M ^ 2 ∣ 2 * 2 ^ n := by
  intro h
  have h3 : 3 ∣ 2 ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact (Dvd.intro 3 rfl : 3 ∣ 9).trans ((Dvd.intro _ rfl).trans h)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- **`Ω(√N)` changes in `√2 / (3M)`**: `N ≤ 99 M² (changeCount (√2/(3M)) N + 1)²`. -/
theorem changes_sqrt_two_div {M : ℕ} (hM : 0 < M) (N : ℕ) :
    N ≤ 11 * (9 * M ^ 2) * (changeCount (uM M) N + 1) ^ 2 :=
  changes_of_sq (uM_pos hM).le (uM_lt_half hM) (by positivity) (Nat.lt_two_pow_self)
    (uM_sq hM) (uM_nondyadic M) N

lemma uM_irrational {M : ℕ} (hM : 0 < M) : Irrational (uM M) := by
  unfold uM
  have : (3 * (M : ℝ)) = ((3 * M : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  exact irrational_sqrt_two.div_natCast (by omega)

theorem changes_sqrt_two_div_eventually {M : ℕ} (hM : 0 < M) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ changeCount (uM M) N := by
  refine sqrt_of_sq_bound (f := changeCount (uM M)) (K := ((11 * (9 * M ^ 2) : ℕ) : ℝ))
    (by have : 0 < 11 * (9 * M ^ 2) := by positivity
        exact_mod_cast this) fun N => ?_
  have h := changes_sqrt_two_div hM N
  have : ((N : ℕ) : ℝ) ≤ ((11 * (9 * M ^ 2) * (changeCount (uM M) N + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this ⊢; linarith

/-! ## Every word in one fixed `√2 / q` -/

/-- `M = (3 · 2^k)!`: every menu entry divides it. -/
def cM (k : ℕ) : ℕ := (3 * 2 ^ k).factorial

lemma cM_pos (k : ℕ) : 0 < cM k := Nat.factorial_pos _

lemma menu_dvd {k o : ℕ} (ho : o ∈ menu k) : o ∣ cM k := by
  simp only [menu, Finset.mem_filter, Finset.mem_range] at ho
  obtain ⟨h1, h2⟩ := ho
  have : 0 < o := h2.pos
  exact Nat.dvd_factorial this h1.le

/-- **Every binary word in one fixed `√2 / q`, `q` a positive integer.**  For every binary word `W`
(`k = |W|`), some odd `o < 3 · 2^k` and positive integer `q` with `q · o = 3 H M`
(`H = (2^k)!`, `M = (3 · 2^k)!`) have `κ √T ≤ K · occCount (√2 / q) W (T + C)` at arbitrarily
large `T`, `K = (C + 1) · |menu k|`. -/
theorem word_reciprocal (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ o ∈ menu W.length, ∃ q : ℕ, 0 < q ∧
      q * o = 3 * cH W.length * cM W.length ∧ ∀ T₀ : ℕ, ∃ T ≥ T₀,
      κ * Real.sqrt T ≤ ((cC W.length + 1) * (menu W.length).card : ℕ) *
        (ChangeTransfer.occCount (Real.sqrt 2 / q) W (T + cC W.length) : ℝ) := by
  set k := W.length
  set H := cH k
  set M := cM k
  have hH := cH_pos k
  have hM := cM_pos k
  obtain ⟨κ, hκ, N₀, hch⟩ := changes_sqrt_two_div_eventually hM
  set x : ℝ := Real.sqrt 2 / ((3 * H * M : ℕ) : ℝ)
  have hx : Irrational x := irrational_sqrt_two.div_natCast (by positivity)
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmul : (H : ℝ) * x = uM M := by
    simp only [x, uM]; push_cast; field_simp
  obtain ⟨o, ho, hfreq⟩ := fixed_multiplier W hW hx (g := fun T => κ * Real.sqrt T)
    ⟨N₀, fun T hT => by rw [hmul]; exact hch T hT⟩
  have hod : o ∣ M := menu_dvd ho
  have ho0 : 0 < o := Nat.pos_of_dvd_of_pos hod hM
  set q := 3 * H * (M / o)
  have hqo : q * o = 3 * H * M := by
    simp only [q]; rw [mul_assoc, Nat.div_mul_cancel hod]
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, zero_mul] at hqo
    have : 0 < 3 * H * M := by positivity
    omega
  have hox : (o : ℝ) * x = Real.sqrt 2 / q := by
    have hc : ((3 * H * M : ℕ) : ℝ) = (q : ℝ) * o := by exact_mod_cast hqo.symm
    have hoR : (o : ℝ) ≠ 0 := by exact_mod_cast ho0.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    simp only [x]; rw [hc]; field_simp
  refine ⟨κ, hκ, o, ho, q, hq0, hqo, fun T₀ => ?_⟩
  obtain ⟨T, hT, h⟩ := hfreq T₀
  rw [hox] at h
  exact ⟨T, hT, h⟩

end NormalNumbers.SqrtTwoRoutes.ChangeRecip
