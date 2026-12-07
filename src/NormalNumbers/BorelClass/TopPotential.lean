/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopQueue

/-!
# The potential argument for the queue form of the top-half joint tree

Lane E, lap 8; see `TopQueue.lean`.

Fix the stratum `St N s e` (`2^N ≤ μ < 2^(N+1)`, `μ` free, `Wout (N+1+s) μ e` free, fuzz `e ≤ 4`).

* `kap`, `kap_spec`: the carry `κ` of `out_split` as a function of `μ` and the depth.
* `fib E a κ`: the members of the stratum whose node at depth `E` is `(a, κ)` (`a = μ / 2^E`).
* `fib_step`: a member of `fib (E' + b) a κ` lies in `fib E' (a 2^b + i) κ'` with `κ' ≤ 2` and
  `i ∈ Adm b ζ κ κ' p q`, where `ζ`, `p`, `q` are functions of `(a, κ)`.
* `fib_card_le` (**the tree induction**): if a potential `Φ k a κ` satisfies the step inequality
  `5^b ∑_{κ'} ∑_{i ∈ Adm} Φ k (a 2^b + i) κ' ≤ 8^b Φ (k+1) a κ` along a grid `D`, then
  `5^(D k - D 0) · Lo · #fib (D k) a κ ≤ 2^(D 0) · 8^(D k - D 0) · Φ k a κ`.
* `stratum_generic`: hence the stratum bound, given the bounds on `Φ` at the two ends.
* `piece`, `piece_lt`: the pushed piece `G E - 2^b G (E + b)` is below `2^(b+1)`.
* `push_le`: the weight of the pushed piece of a child is at most `wPush` in the cell of the parent.
* `potQ`, `potQ_step`: the queue potential and its step from `QTile`.
* `potR`, `potR_step`: single-piece rows from `RTile`.
* `stratum_card_le`: `4^s 5^N #St N s e ≤ C 5^s 8^N` for every `s ≥ 3`.
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.SquareTile (top top_mod)

/-! ## Basics -/

theorem mem_Adm {b ζ κ κ' p q i : ℕ} : i ∈ Adm b ζ κ κ' p q ↔
    (i < 2 ^ b ∧ Free i) ∧ ¬ (p = 1 ∧ top b i = 1) ∧ (i + ζ + κ') / 2 ^ b = κ ∧
      Free ((i + ζ + κ') % 2 ^ b) ∧ ¬ (q = 1 ∧ top b ((i + ζ + κ') % 2 ^ b) = 1) := by
  simp [Adm, mem_F]

/-- Truncating at `E₁` does not change the quotient by `2^E` for `E ≥ E₁`. -/
theorem trunc_div (μ E₁ E : ℕ) (h : E₁ ≤ E) : μ / 2 ^ E₁ * 2 ^ E₁ / 2 ^ E = μ / 2 ^ E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity),
    Nat.div_div_eq_div_mul]

/-- `G` depends only on the prefix. -/
theorem G_trunc (N μ E₁ E : ℕ) (h : E₁ ≤ E) : G N (μ / 2 ^ E₁ * 2 ^ E₁) E = G N μ E := by
  unfold G
  rw [trunc_div μ E₁ E h]

/-- **Output with fuzz up to `4`**: the same as `out_split`, from depth `4` on. -/
theorem out_split4 (N s μ e E : ℕ) (hμ : μ < 2 ^ (N + 1)) (hf : Free μ) (he : e ≤ 4) (hE : 4 ≤ E) :
    ∃ κ ≤ 2, Wout (N + 1 + s) μ e / 2 ^ E = μ / 2 ^ E + G N μ (E + s) + κ := by
  unfold Wout G
  set K := E + s with hK
  set A := μ / 2 ^ K * 2 ^ K with hA
  set R' := μ % 2 ^ K with hR'
  have hμA : μ = A + R' := by rw [hA, hR']; exact (Nat.div_add_mod' μ (2 ^ K)).symm
  have h3μ : 3 * μ < 2 ^ (N + 2) := three_mul_lt_of_free (N + 1) μ hf hμ
  have h3R : 3 * R' < 2 ^ (K + 1) :=
    three_mul_lt_of_free K R' (hf.mod K) (Nat.mod_lt _ (by positivity))
  set M := 2 ^ (N + 1 + K) with hM
  have hMpos : 0 < M := by positivity
  have hD : (A + R') * (A + R') < A * A + M := by
    have h2 : R' * (2 * A + R') ≤ R' * (2 * μ) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 3 * R' * (3 * μ) < 4 * M := by
      have e : (2 : ℕ) ^ (K + 1) * 2 ^ (N + 2) = 4 * M := by rw [hM]; ring
      calc 3 * R' * (3 * μ) ≤ 2 ^ (K + 1) * (3 * μ) := Nat.mul_le_mul_right _ h3R.le
        _ < 2 ^ (K + 1) * 2 ^ (N + 2) := Nat.mul_lt_mul_of_pos_left h3μ (by positivity)
        _ = 4 * M := e
    nlinarith [h2, h3]
  have hsq : μ * μ = (A + R') * (A + R') := by rw [← hμA]
  set Gv := A * A / M with hG
  have hq1 : Gv ≤ μ * μ / M := Nat.div_le_div_right (by rw [hsq]; nlinarith)
  have hq2 : μ * μ / M ≤ Gv + 1 := by
    have hAA : A * A < M * (Gv + 1) := Nat.lt_mul_div_succ (A * A) hMpos
    have h1 : μ * μ < (Gv + 2) * M := by rw [hsq]; nlinarith
    have := (Nat.div_lt_iff_lt_mul hMpos).2 h1
    omega
  have hQ : μ * μ / 2 ^ (N + 1 + s) / 2 ^ E = μ * μ / M := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hM, hK]
    congr 2; omega
  set Q := μ * μ / 2 ^ (N + 1 + s) with hQdef
  have hpe : 0 < 2 ^ E := by positivity
  have hE4 : 16 ≤ 2 ^ E := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have h3R0 : 3 * (μ % 2 ^ E) < 2 ^ (E + 1) :=
    three_mul_lt_of_free E _ (hf.mod E) (Nat.mod_lt _ hpe)
  have hμd := Nat.div_add_mod μ (2 ^ E)
  have hQd := Nat.div_add_mod Q (2 ^ E)
  have hQm := Nat.mod_lt Q hpe
  have hW : (μ + Q + e) / 2 ^ E
      = μ / 2 ^ E + Q / 2 ^ E + (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E := by
    have : μ + Q + e = (μ % 2 ^ E + Q % 2 ^ E + e) + 2 ^ E * (μ / 2 ^ E + Q / 2 ^ E) := by
      rw [mul_add]; omega
    rw [this, Nat.add_mul_div_left _ _ hpe]; ring
  have hδ : (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E ≤ 1 := by
    have e1 : (2 : ℕ) ^ (E + 1) = 2 * 2 ^ E := by ring
    have : (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E < 2 := (Nat.div_lt_iff_lt_mul hpe).2 (by omega)
    omega
  refine ⟨μ * μ / M - Gv + (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E, by omega, ?_⟩
  rw [hW, hQ]
  omega

/-! ## The pushed piece -/

/-- The piece of the look-ahead pushed by the piece of `μ` at `[E, E + b)`. -/
def piece (N μ E b : ℕ) : ℕ := G N μ E - 2 ^ b * G N μ (E + b)

theorem G_step (N μ E b : ℕ) : 2 ^ b * G N μ (E + b) ≤ G N μ E := by
  unfold G
  set A := μ / 2 ^ (E + b) * 2 ^ (E + b) with hA
  set A' := μ / 2 ^ E * 2 ^ E with hA'
  have hAA' : A ≤ A' := by
    rw [hA, hA', pow_add, ← Nat.div_div_eq_div_mul, mul_comm (2 ^ E) (2 ^ b), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have e1 : (2 : ℕ) ^ (N + 1 + (E + b)) = 2 ^ (N + 1 + E) * 2 ^ b := by
    rw [← pow_add]; congr 1; omega
  calc 2 ^ b * (A * A / 2 ^ (N + 1 + (E + b)))
      = 2 ^ b * (A * A / 2 ^ (N + 1 + E) / 2 ^ b) := by rw [e1, Nat.div_div_eq_div_mul]
    _ ≤ A * A / 2 ^ (N + 1 + E) := Nat.mul_div_le _ _
    _ ≤ A' * A' / 2 ^ (N + 1 + E) := Nat.div_le_div_right (Nat.mul_le_mul hAA' hAA')

theorem piece_add (N μ E b : ℕ) : G N μ E = 2 ^ b * G N μ (E + b) + piece N μ E b := by
  have := G_step N μ E b
  unfold piece
  omega

theorem piece_trunc (N μ E₁ E b : ℕ) (h : E₁ ≤ E) :
    piece N (μ / 2 ^ E₁ * 2 ^ E₁) E b = piece N μ E b := by
  unfold piece
  rw [G_trunc N μ E₁ E h, G_trunc N μ E₁ (E + b) (by omega)]

/-- A pushed piece is below `2^(b+1)`. -/
theorem piece_lt (N μ E b : ℕ) (h3 : 3 * μ < 2 ^ (N + 2))
    (hi : 3 * (μ / 2 ^ E % 2 ^ b) < 2 ^ (b + 1)) : piece N μ E b < 2 ^ (b + 1) := by
  have hadd := piece_add N μ E b
  suffices h : G N μ E < 2 ^ b * G N μ (E + b) + 2 ^ (b + 1) by omega
  unfold G
  set i := μ / 2 ^ E % 2 ^ b with hi_def
  set A := μ / 2 ^ (E + b) * 2 ^ (E + b) with hA
  set A' := μ / 2 ^ E * 2 ^ E with hA'
  have hdm : μ / 2 ^ E = 2 ^ b * (μ / 2 ^ (E + b)) + i := by
    have := Nat.div_add_mod (μ / 2 ^ E) (2 ^ b)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at this
    exact this.symm
  have hAA' : A' = A + i * 2 ^ E := by
    calc A' = (2 ^ b * (μ / 2 ^ (E + b)) + i) * 2 ^ E := by rw [hA', ← hdm]
      _ = A + i * 2 ^ E := by rw [hA, pow_add]; ring
  have hA'μ : A' ≤ μ := Nat.div_mul_le_self _ _
  have hAle : A ≤ A' := by omega
  set P := 2 ^ (N + 1) with hP
  set M := 2 ^ (N + 1 + E) with hM
  have hMP : M = P * 2 ^ E := by rw [hM, hP, pow_add]
  have hMpos : 0 < M := by positivity
  have e2 : (2 : ℕ) ^ (N + 2) = 2 * P := by rw [hP]; ring
  have eb : (2 : ℕ) ^ (b + 1) = 2 * 2 ^ b := by ring
  have e1 : (2 : ℕ) ^ (N + 1 + (E + b)) = 2 ^ b * M := by
    rw [hM, ← pow_add]; congr 1; omega
  rw [e1]
  set g := A * A / (2 ^ b * M) with hg
  have hAAg : A * A < 2 ^ b * M * (g + 1) := Nat.lt_mul_div_succ (A * A) (by positivity)
  -- `3 A'² ≤ 3 A² + 4 i M`
  have hS : 3 * (A + A') ≤ 4 * P := by omega
  have hsq : A' * A' = A * A + i * 2 ^ E * (A + A') := by rw [hAA']; ring
  have h4 : 3 * (i * 2 ^ E * (A + A')) ≤ 4 * i * M := by
    calc 3 * (i * 2 ^ E * (A + A')) = i * 2 ^ E * (3 * (A + A')) := by ring
      _ ≤ i * 2 ^ E * (4 * P) := Nat.mul_le_mul_left _ hS
      _ = 4 * i * M := by rw [hMP]; ring
  have hkey : 3 * (A' * A') < 3 * ((2 ^ b * g + 2 ^ (b + 1)) * M) := by
    have h5 : 4 * i * M ≤ 3 * 2 ^ b * M := Nat.mul_le_mul_right _ (by omega)
    calc 3 * (A' * A') = 3 * (A * A) + 3 * (i * 2 ^ E * (A + A')) := by rw [hsq]; ring
      _ ≤ 3 * (A * A) + 4 * i * M := Nat.add_le_add_left h4 _
      _ ≤ 3 * (A * A) + 3 * 2 ^ b * M := Nat.add_le_add_left h5 _
      _ < 3 * (2 ^ b * M * (g + 1)) + 3 * 2 ^ b * M := by omega
      _ = 3 * ((2 ^ b * g + 2 ^ (b + 1)) * M) := by rw [eb]; ring
  exact (Nat.div_lt_iff_lt_mul hMpos).2 (by omega)

/-! ## Nodes and fibers -/

/-- The carry at depth `E`: `Wout / 2^E = μ / 2^E + G (E + s) + kap`. -/
def kap (N s e μ E : ℕ) : ℕ := Wout (N + 1 + s) μ e / 2 ^ E - μ / 2 ^ E - G N μ (E + s)

theorem kap_spec (N s e μ E : ℕ) (hμ : μ < 2 ^ (N + 1)) (hf : Free μ) (he : e ≤ 4) (hE : 4 ≤ E) :
    kap N s e μ E ≤ 2 ∧
      Wout (N + 1 + s) μ e / 2 ^ E = μ / 2 ^ E + G N μ (E + s) + kap N s e μ E := by
  obtain ⟨κ, hκ, h⟩ := out_split4 N s μ e E hμ hf he hE
  unfold kap
  rw [h]
  omega

/-- The members of the stratum whose node at depth `E` is `(a, κ)`. -/
def fib (N s e E a κ : ℕ) : Finset ℕ :=
  (St N s e).filter fun μ => μ / 2 ^ E = a ∧ kap N s e μ E = κ

theorem mem_fib {N s e E a κ μ : ℕ} :
    μ ∈ fib N s e E a κ ↔ μ ∈ St N s e ∧ μ / 2 ^ E = a ∧ kap N s e μ E = κ := by
  simp [fib]

theorem fib_card_le_pow (N s e E a κ : ℕ) : (fib N s e E a κ).card ≤ 2 ^ E := by
  have h : (fib N s e E a κ).card ≤ (Finset.range (2 ^ E)).card := by
    apply Finset.card_le_card_of_injOn (fun μ => μ % 2 ^ E)
    · intro μ _
      simp [Nat.mod_lt _ (show 0 < 2 ^ E by positivity)]
    · intro μ hμ μ' hμ' h
      have h1 := (mem_fib.1 (Finset.mem_coe.1 hμ)).2.1
      have h2 := (mem_fib.1 (Finset.mem_coe.1 hμ')).2.1
      have a1 := Nat.div_add_mod μ (2 ^ E)
      have a2 := Nat.div_add_mod μ' (2 ^ E)
      simp only at h
      rw [h1] at a1
      rw [h2, ← h] at a2
      omega
  simpa using h

/-- **One step down the tree.**  A member of the fiber of `(a, κ)` at depth `E' + b` lies in the
fiber of `(a 2^b + i, κ')` at depth `E'`, with `κ' ≤ 2` and `i` admissible for the popped piece
`ζ`, the carry `κ` and the bits `p, q`, all functions of `(a, κ)`. -/
theorem fib_step (N s e E' b a κ μ : ℕ) (he : e ≤ 4) (hE' : 4 ≤ E') (hb : 1 ≤ b) (hbs : b ≤ s)
    (hμ : μ ∈ fib N s e (E' + b) a κ) :
    kap N s e μ E' ≤ 2 ∧
    μ / 2 ^ E' % 2 ^ b ∈ Adm b (piece N (a * 2 ^ (E' + b)) (E' + s) b) κ (kap N s e μ E') (a % 2)
        ((a + G N (a * 2 ^ (E' + b)) (E' + b + s) + κ) % 2) ∧
    μ ∈ fib N s e E' (a * 2 ^ b + μ / 2 ^ E' % 2 ^ b) (kap N s e μ E') := by
  rw [mem_fib, mem_St] at hμ
  obtain ⟨⟨⟨hlo, hlt⟩, hf, hfW⟩, ha, hκ⟩ := hμ
  subst ha
  have hpb : 0 < 2 ^ b := by positivity
  obtain ⟨hκ'2, hW'⟩ := kap_spec N s e μ E' hlt hf he hE'
  obtain ⟨-, hW⟩ := kap_spec N s e μ (E' + b) hlt hf he (by omega)
  rw [hκ] at hW
  rw [piece_trunc N μ (E' + b) (E' + s) b (by omega), G_trunc N μ (E' + b) (E' + b + s) (by omega)]
  set κ' := kap N s e μ E' with hκ'def
  set i := μ / 2 ^ E' % 2 ^ b with hidef
  set ζ := piece N μ (E' + s) b with hζ
  set g := G N μ (E' + b + s) with hg
  set Wv := Wout (N + 1 + s) μ e with hWv
  have hdm : μ / 2 ^ E' = 2 ^ b * (μ / 2 ^ (E' + b)) + i := by
    have := Nat.div_add_mod (μ / 2 ^ E') (2 ^ b)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at this
    exact this.symm
  have hGadd : G N μ (E' + s) = 2 ^ b * g + ζ := by
    have := piece_add N μ (E' + s) b
    rw [show E' + s + b = E' + b + s by omega] at this
    exact this
  have h1 : Wv / 2 ^ E' = (2 ^ b * (μ / 2 ^ (E' + b)) + i) + (2 ^ b * g + ζ) + κ' := by
    rw [hW', hdm, hGadd]
  have h2 : Wv / 2 ^ E' / 2 ^ b = μ / 2 ^ (E' + b) + g + κ := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hW]
  obtain ⟨hc1, hc2⟩ := step_carry b (μ / 2 ^ (E' + b)) g i ζ κ κ' (Wv / 2 ^ E') h1 h2
  refine ⟨hκ'2, ?_, ?_⟩
  · rw [mem_Adm]
    refine ⟨⟨Nat.mod_lt _ hpb, (hf.div E').mod b⟩, ?_, hc1.symm, ?_, ?_⟩
    · have hb1 := hf.not_bits (E' + b - 1)
      rw [show E' + b - 1 + 1 = E' + b by omega] at hb1
      rw [hidef, top_mod b _ hb, Nat.div_div_eq_div_mul, ← pow_add,
        show E' + (b - 1) = E' + b - 1 by omega]
      exact fun h => hb1 ⟨h.2, h.1⟩
    · rw [← hc2]
      exact (hfW.div E').mod b
    · have hb1 := hfW.not_bits (E' + b - 1)
      rw [show E' + b - 1 + 1 = E' + b by omega] at hb1
      rw [← hc2, top_mod b _ hb, Nat.div_div_eq_div_mul, ← pow_add,
        show E' + (b - 1) = E' + b - 1 by omega, ← hW]
      exact fun h => hb1 ⟨h.2, h.1⟩
  · rw [mem_fib, mem_St]
    refine ⟨⟨⟨hlo, hlt⟩, hf, hfW⟩, ?_, rfl⟩
    rw [hdm]; ring

/-! ## The tree induction -/

theorem D_mono (D bs : ℕ → ℕ) (hD : ∀ k, D (k + 1) = D k + bs k) {j k : ℕ} (h : j ≤ k) :
    D j ≤ D k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h1 | h1
    · exact (ih (by omega)).trans (by rw [hD k]; omega)
    · rw [show j = k + 1 by omega]

/-- **The tree induction.**  A potential that satisfies the step inequality along the grid `D`
bounds the fibers. -/
theorem fib_card_le (N s e : ℕ) (he : e ≤ 4) (D bs : ℕ → ℕ) (Φ : ℕ → ℕ → ℕ → ℕ) (Lo T : ℕ)
    (hD0 : 4 ≤ D 0) (hD : ∀ k, D (k + 1) = D k + bs k) (hbs : ∀ k, 1 ≤ bs k ∧ bs k ≤ s)
    (hbase : ∀ a κ, (fib N s e (D 0) a κ).Nonempty → Lo ≤ Φ 0 a κ)
    (hstep : ∀ k < T, ∀ a κ, (fib N s e (D (k + 1)) a κ).Nonempty →
      5 ^ bs k * ∑ κ' ∈ Finset.range 3,
        ∑ i ∈ Adm (bs k) (piece N (a * 2 ^ D (k + 1)) (D k + s) (bs k)) κ κ' (a % 2)
            ((a + G N (a * 2 ^ D (k + 1)) (D (k + 1) + s) + κ) % 2),
          Φ k (a * 2 ^ bs k + i) κ'
        ≤ 8 ^ bs k * Φ (k + 1) a κ) :
    ∀ k ≤ T, ∀ a κ, 5 ^ (D k - D 0) * (Lo * (fib N s e (D k) a κ).card)
      ≤ 2 ^ D 0 * 8 ^ (D k - D 0) * Φ k a κ := by
  intro k
  induction k with
  | zero =>
    intro _ a κ
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
    rcases Finset.eq_empty_or_nonempty (fib N s e (D 0) a κ) with h | h
    · rw [h]; simp
    · calc Lo * (fib N s e (D 0) a κ).card ≤ Φ 0 a κ * 2 ^ D 0 :=
            Nat.mul_le_mul (hbase a κ h) (fib_card_le_pow N s e (D 0) a κ)
        _ = 2 ^ D 0 * Φ 0 a κ := by ring
  | succ k ih =>
    intro hk a κ
    rcases Finset.eq_empty_or_nonempty (fib N s e (D (k + 1)) a κ) with h | h
    · rw [h]; simp
    have hst := hstep k (by omega) a κ h
    have ih' := ih (by omega)
    set b := bs k with hb
    set ζ := piece N (a * 2 ^ D (k + 1)) (D k + s) b with hζ
    set p := a % 2 with hp
    set q := (a + G N (a * 2 ^ D (k + 1)) (D (k + 1) + s) + κ) % 2 with hq
    have hDk : D 0 ≤ D k := D_mono D bs hD (Nat.zero_le k)
    have hsub : fib N s e (D (k + 1)) a κ ⊆
        (Finset.range 3).biUnion fun κ' =>
          (Adm b ζ κ κ' p q).biUnion fun i => fib N s e (D k) (a * 2 ^ b + i) κ' := by
      intro μ hμ
      have hμ' : μ ∈ fib N s e (D k + b) a κ := by rw [← hD k]; exact hμ
      obtain ⟨h1, h2, h3⟩ := fib_step N s e (D k) b a κ μ he (by omega) (hbs k).1 (hbs k).2 hμ'
      rw [← hD k] at h2
      rw [Finset.mem_biUnion]
      refine ⟨kap N s e μ (D k), Finset.mem_range.2 (by omega), ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨_, h2, h3⟩
    have hcard : (fib N s e (D (k + 1)) a κ).card ≤
        ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
          (fib N s e (D k) (a * 2 ^ b + i) κ').card :=
      (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun κ' _ => Finset.card_biUnion_le
    have hexp : D (k + 1) - D 0 = (D k - D 0) + b := by rw [hD k]; omega
    rw [hexp, pow_add, pow_add]
    calc 5 ^ (D k - D 0) * 5 ^ b * (Lo * (fib N s e (D (k + 1)) a κ).card)
        ≤ 5 ^ (D k - D 0) * 5 ^ b * (Lo * ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
            (fib N s e (D k) (a * 2 ^ b + i) κ').card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ = 5 ^ b * ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
            5 ^ (D k - D 0) * (Lo * (fib N s e (D k) (a * 2 ^ b + i) κ').card) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ 5 ^ b * ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
            2 ^ D 0 * 8 ^ (D k - D 0) * Φ k (a * 2 ^ b + i) κ' :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun κ' _ => Finset.sum_le_sum fun i _ =>
            ih' (a * 2 ^ b + i) κ')
      _ = 2 ^ D 0 * 8 ^ (D k - D 0) * (5 ^ b * ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
            Φ k (a * 2 ^ b + i) κ') := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ 2 ^ D 0 * 8 ^ (D k - D 0) * (8 ^ b * Φ (k + 1) a κ) := Nat.mul_le_mul_left _ hst
      _ = 2 ^ D 0 * (8 ^ (D k - D 0) * 8 ^ b) * Φ (k + 1) a κ := by ring

/-- The stratum is covered by the fibers at depth `E`. -/
theorem St_card_le_of_fib (N s e E c B : ℕ) (he : e ≤ 4) (hE : 4 ≤ E)
    (h : ∀ a κ, c * (fib N s e E a κ).card ≤ B) :
    c * (St N s e).card ≤ 3 * 2 ^ (N + 1 - E) * B := by
  have hsub : St N s e ⊆ (Finset.range (2 ^ (N + 1 - E))).biUnion fun a =>
      (Finset.range 3).biUnion fun κ => fib N s e E a κ := by
    intro μ hμ
    have hμ' := mem_St.1 hμ
    obtain ⟨hk, -⟩ := kap_spec N s e μ E hμ'.1.2 hμ'.2.1 he hE
    rw [Finset.mem_biUnion]
    refine ⟨μ / 2 ^ E, Finset.mem_range.2 ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le hμ'.1.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Finset.mem_biUnion]
      exact ⟨kap N s e μ E, Finset.mem_range.2 (by omega), mem_fib.2 ⟨hμ, rfl, rfl⟩⟩
  have hcard : (St N s e).card ≤ ∑ a ∈ Finset.range (2 ^ (N + 1 - E)),
      ∑ κ ∈ Finset.range 3, (fib N s e E a κ).card :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
  calc c * (St N s e).card
      ≤ c * ∑ a ∈ Finset.range (2 ^ (N + 1 - E)), ∑ κ ∈ Finset.range 3,
          (fib N s e E a κ).card := Nat.mul_le_mul_left _ hcard
    _ = ∑ a ∈ Finset.range (2 ^ (N + 1 - E)), ∑ κ ∈ Finset.range 3,
          c * (fib N s e E a κ).card := by simp only [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.range (2 ^ (N + 1 - E)), ∑ κ ∈ Finset.range 3, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun κ _ => h a κ
    _ = 3 * 2 ^ (N + 1 - E) * B := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **The stratum bound from a potential.** -/
theorem stratum_generic (N s e : ℕ) (he : e ≤ 4) (D bs : ℕ → ℕ) (Φ : ℕ → ℕ → ℕ → ℕ)
    (Lo Hi T : ℕ)
    (hD0 : 4 ≤ D 0) (hD : ∀ k, D (k + 1) = D k + bs k) (hbs : ∀ k, 1 ≤ bs k ∧ bs k ≤ s)
    (hbase : ∀ a κ, (fib N s e (D 0) a κ).Nonempty → Lo ≤ Φ 0 a κ)
    (htop : ∀ a κ, (fib N s e (D T) a κ).Nonempty → Φ T a κ ≤ Hi)
    (hstep : ∀ k < T, ∀ a κ, (fib N s e (D (k + 1)) a κ).Nonempty →
      5 ^ bs k * ∑ κ' ∈ Finset.range 3,
        ∑ i ∈ Adm (bs k) (piece N (a * 2 ^ D (k + 1)) (D k + s) (bs k)) κ κ' (a % 2)
            ((a + G N (a * 2 ^ D (k + 1)) (D (k + 1) + s) + κ) % 2),
          Φ k (a * 2 ^ bs k + i) κ'
        ≤ 8 ^ bs k * Φ (k + 1) a κ) :
    5 ^ (D T - D 0) * Lo * (St N s e).card
      ≤ 3 * 2 ^ (N + 1 - D T) * (2 ^ D 0 * 8 ^ (D T - D 0) * Hi) := by
  have hDT : 4 ≤ D T := hD0.trans (D_mono D bs hD (Nat.zero_le T))
  refine St_card_le_of_fib N s e (D T) _ _ he hDT fun a κ => ?_
  rcases Finset.eq_empty_or_nonempty (fib N s e (D T) a κ) with h | h
  · rw [h]; simp
  · calc 5 ^ (D T - D 0) * Lo * (fib N s e (D T) a κ).card
        = 5 ^ (D T - D 0) * (Lo * (fib N s e (D T) a κ).card) := by ring
      _ ≤ 2 ^ D 0 * 8 ^ (D T - D 0) * Φ T a κ :=
          fib_card_le N s e he D bs Φ Lo T hD0 hD hbs hbase hstep T le_rfl a κ
      _ ≤ 2 ^ D 0 * 8 ^ (D T - D 0) * Hi := Nat.mul_le_mul_left _ (htop a κ h)

/-! ## Children of a node -/

theorem child_trunc (a b i E' : ℕ) (hi : i < 2 ^ b) :
    (a * 2 ^ b + i) * 2 ^ E' / 2 ^ (E' + b) * 2 ^ (E' + b) = a * 2 ^ (E' + b) := by
  have h : (a * 2 ^ b + i) * 2 ^ E' / 2 ^ (E' + b) = a := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), mul_comm a,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero]
  rw [h]

/-- Pieces at or above the parent's depth are the same for the child and the parent. -/
theorem child_piece (N a b i E' E₁ b₁ : ℕ) (hi : i < 2 ^ b) (h : E' + b ≤ E₁) :
    piece N ((a * 2 ^ b + i) * 2 ^ E') E₁ b₁ = piece N (a * 2 ^ (E' + b)) E₁ b₁ := by
  rw [← piece_trunc N _ (E' + b) E₁ b₁ h, child_trunc a b i E' hi]

/-- The boundary bits of a child. -/
theorem child_bits (N s a b i κ' E' : ℕ) (hb : 1 ≤ b) (hbs : b ≤ s) (hi : i < 2 ^ b) :
    (a * 2 ^ b + i) % 2 = i % 2 ∧
    ((a * 2 ^ b + i) + G N ((a * 2 ^ b + i) * 2 ^ E') (E' + s) + κ') % 2
      = (i + piece N (a * 2 ^ (E' + b)) (E' + s) b + κ') % 2 := by
  have hG : G N ((a * 2 ^ b + i) * 2 ^ E') (E' + s)
      = 2 ^ b * G N (a * 2 ^ (E' + b)) (E' + s + b) + piece N (a * 2 ^ (E' + b)) (E' + s) b := by
    rw [← G_trunc N _ (E' + b) (E' + s) (by omega), child_trunc a b i E' hi]
    exact piece_add _ _ _ _
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  constructor
  · rw [show a * 2 ^ (c + 1) + i = i + 2 * (a * 2 ^ c) by rw [pow_succ]; ring,
      Nat.add_mul_mod_self_left]
  · rw [hG]
    generalize piece N (a * 2 ^ (E' + (c + 1))) (E' + s) (c + 1) = ζ
    generalize G N (a * 2 ^ (E' + (c + 1))) (E' + s + (c + 1)) = g
    rw [show a * 2 ^ (c + 1) + i + (2 ^ (c + 1) * g + ζ) + κ'
        = (i + ζ + κ') + 2 * (a * 2 ^ c + 2 ^ c * g) by rw [pow_succ]; ring,
      Nat.add_mul_mod_self_left]

/-- **The pushed piece of a child lies in the cell of the parent.**  For any weight `w`, the
weight of the piece pushed by the child `a 2^b + i` is at most `wPush w` in the cell `(X, Pn)`
computed from the parent prefix `a 2^(E' + b)`. -/
theorem push_le (N b a E' i : ℕ) (w : ℕ → ℕ) (hi : i < 2 ^ b) (hN : E' + 3 * b + 3 ≤ N) :
    (a * 2 ^ (E' + b)) * (a * 2 ^ (E' + b)) % 2 ^ (N + 1 + (E' + b)) * 2 ^ 3 / 2 ^ (N + 1 + E')
        < 2 ^ (b + 3) ∧
    w (piece N ((a * 2 ^ b + i) * 2 ^ E') E' b) ≤
      wPush w b 3 ((a * 2 ^ (E' + b)) * (a * 2 ^ (E' + b)) % 2 ^ (N + 1 + (E' + b)) * 2 ^ 3
          / 2 ^ (N + 1 + E')) (a * 2 ^ (E' + b) / 2 ^ (N - b - 3)) i := by
  have hc := push_cell N b 3 ((a * 2 ^ b + i) * 2 ^ E') E' (by norm_num) (by omega) (by omega)
  have h1 := child_trunc a b i E' hi
  have h2 : (a * 2 ^ b + i) * 2 ^ E' / 2 ^ E' % 2 ^ b = i := by
    rw [Nat.mul_div_cancel _ (by positivity), Nat.mul_add_mod_of_lt hi]
  have h3 : (a * 2 ^ b + i) * 2 ^ E' / 2 ^ (N - b - 3)
      = a * 2 ^ (E' + b) / 2 ^ (N - b - 3) := by
    rw [← trunc_div _ (E' + b) (N - b - 3) (by omega), h1]
  rw [h1, h2, h3] at hc
  obtain ⟨hX, ζ, hG, hlo, hhi, hfz⟩ := hc
  refine ⟨hX, ?_⟩
  have hp : piece N ((a * 2 ^ b + i) * 2 ^ E') E' b = ζ := by
    unfold piece
    rw [hG, Nat.add_sub_cancel_left]
  rw [hp]
  generalize (a * 2 ^ (E' + b)) * (a * 2 ^ (E' + b)) % 2 ^ (N + 1 + (E' + b)) * 2 ^ 3
    / 2 ^ (N + 1 + E') = X at hlo hhi hfz ⊢
  generalize a * 2 ^ (E' + b) / 2 ^ (N - b - 3) = Pn at hlo hhi hfz ⊢
  unfold wPush
  rcases Nat.eq_or_lt_of_le hlo with h | h
  · rw [← h]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · have hz : ζ = pushV b 3 X Pn i + 1 := by omega
    rw [ite_eq_left (hfz hz), hz]
    exact le_max_right _ _

/-- Facts about the cell of a node with a non-empty fiber. -/
theorem cell_facts (N s e E b a κ : ℕ) (he : e ≤ 4) (hE : 4 ≤ E) (hN : E + b + 3 ≤ N)
    (hne : (fib N s e E a κ).Nonempty) :
    κ ≤ 2 ∧ 2 ^ (b + 3) ≤ a * 2 ^ E / 2 ^ (N - b - 3) ∧
      3 * (a * 2 ^ E / 2 ^ (N - b - 3)) < 2 ^ (b + 3 + 2) ∧ Free (a * 2 ^ E / 2 ^ (N - b - 3)) := by
  obtain ⟨μ, hμ⟩ := hne
  rw [mem_fib, mem_St] at hμ
  obtain ⟨⟨⟨hlo, hlt⟩, hf, -⟩, ha, hκ⟩ := hμ
  subst ha
  have hk := (kap_spec N s e μ E hlt hf he hE).1
  rw [hκ] at hk
  rw [trunc_div μ E (N - b - 3) (by omega)]
  have h3 : 3 * μ < 2 ^ (N + 2) := three_mul_lt_of_free (N + 1) μ hf hlt
  have hL : 0 < 2 ^ (N - b - 3) := by positivity
  have eN : (2 : ℕ) ^ N = 2 ^ (b + 3) * 2 ^ (N - b - 3) := by
    rw [← pow_add]; congr 1; omega
  have eN2 : (2 : ℕ) ^ (N + 2) = 2 ^ (b + 3 + 2) * 2 ^ (N - b - 3) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨hk, ?_, ?_, hf.div _⟩
  · rw [Nat.le_div_iff_mul_le hL, ← eN]; exact hlo
  · have h := Nat.div_mul_le_self μ (2 ^ (N - b - 3))
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (N - b - 3)) ?_
    calc 3 * (μ / 2 ^ (N - b - 3)) * 2 ^ (N - b - 3)
        = 3 * (μ / 2 ^ (N - b - 3) * 2 ^ (N - b - 3)) := by ring
      _ ≤ 3 * μ := Nat.mul_le_mul_left _ h
      _ < 2 ^ (N + 2) := h3
      _ = _ := eN2

/-- Every piece of a node with a non-empty fiber is below `2^(b+1)`. -/
theorem piece_fib_lt (N s e E a κ E₁ b : ℕ) (hE : E ≤ E₁) (hne : (fib N s e E a κ).Nonempty) :
    piece N (a * 2 ^ E) E₁ b < 2 ^ (b + 1) := by
  obtain ⟨μ, hμ⟩ := hne
  rw [mem_fib, mem_St] at hμ
  obtain ⟨⟨⟨-, hlt⟩, hf, -⟩, ha, -⟩ := hμ
  subst ha
  rw [piece_trunc N μ E E₁ b hE]
  exact piece_lt N μ E₁ b (three_mul_lt_of_free (N + 1) μ hf hlt)
    (three_mul_lt_of_free b _ ((hf.div E₁).mod b) (Nat.mod_lt _ (by positivity)))

/-! ## Single-piece rows -/

/-- The potential of a node for single-piece rows (`s = b`). -/
def potR (N s : ℕ) (D : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (k a κ : ℕ) : ℕ :=
  g κ (a % 2) ((a + G N (a * 2 ^ D k) (D k + s) + κ) % 2) (piece N (a * 2 ^ D k) (D k) s)

/-- **The step for single-piece rows**, from `RTile`. -/
theorem potR_step (N s e : ℕ) (D : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (he : e ≤ 4) (hs : 1 ≤ s)
    (hD0 : 4 ≤ D 0) (hD : ∀ k, D (k + 1) = D k + s)
    (hR : RTile s 3 g (8 ^ s) (5 ^ s))
    (k a κ : ℕ) (hk : D k + 3 * s + 3 ≤ N)
    (hne : (fib N s e (D (k + 1)) a κ).Nonempty) :
    5 ^ s * ∑ κ' ∈ Finset.range 3,
        ∑ i ∈ Adm s (piece N (a * 2 ^ D (k + 1)) (D k + s) s) κ κ' (a % 2)
            ((a + G N (a * 2 ^ D (k + 1)) (D (k + 1) + s) + κ) % 2),
          potR N s D g k (a * 2 ^ s + i) κ'
      ≤ 8 ^ s * potR N s D g (k + 1) a κ := by
  have hDk : 4 ≤ D k := hD0.trans (D_mono D (fun _ => s) hD (Nat.zero_le k))
  unfold potR
  rw [hD k] at hne ⊢
  obtain ⟨hκ, hP1, hP2, hP3⟩ := cell_facts N s e (D k + s) s a κ he (by omega) (by omega) hne
  have hX := fun i (hi : i < 2 ^ s) w => push_le N s a (D k) i w hi hk
  set ζ := piece N (a * 2 ^ (D k + s)) (D k + s) s with hζ
  set p := a % 2 with hp
  set q := (a + G N (a * 2 ^ (D k + s)) (D k + s + s) + κ) % 2 with hq
  set X := (a * 2 ^ (D k + s)) * (a * 2 ^ (D k + s)) % 2 ^ (N + 1 + (D k + s)) * 2 ^ 3
    / 2 ^ (N + 1 + D k) with hXdef
  set Pn := a * 2 ^ (D k + s) / 2 ^ (N - s - 3) with hPn
  have hXlt : X < 2 ^ (s + 3) := (hX 0 (by positivity) id).1
  have hT := hR X hXlt Pn hP1 hP2 hP3 ζ κ hκ p (by omega) q (by omega)
  refine le_trans (Nat.mul_le_mul_left _ ?_) hT
  refine Finset.sum_le_sum fun κ' _ => Finset.sum_le_sum fun i hi => ?_
  have hi' : i < 2 ^ s := (mem_Adm.1 hi).1.1
  obtain ⟨hb1, hb2⟩ := child_bits N s a s i κ' (D k) hs le_rfl hi'
  rw [hb1, hb2]
  exact (hX i hi' _).2

/-! ## The queue potential -/

/-- The potential of a node for rows cut into `M + 1 ≥ 2` pieces: the top piece of the queue
carries `ξ(p, q) · φ κ ζ`, the others `wsum φ ζ`. -/
def potQ (N s M : ℕ) (D bs : ℕ → ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (k a κ : ℕ) : ℕ :=
  xiQ (a % 2) ((a + G N (a * 2 ^ D k) (D k + s) + κ) % 2) *
    φ (bs (k + M)) κ (piece N (a * 2 ^ D k) (D (k + M)) (bs (k + M))) *
    ∏ j ∈ Finset.Ico k (k + M), wsum (φ (bs j)) (piece N (a * 2 ^ D k) (D j) (bs j))

/-- **The step for the queue potential**, from `QTile`. -/
theorem potQ_step (N s e M : ℕ) (D bs : ℕ → ℕ) (φ : ℕ → ℕ → ℕ → ℕ) (he : e ≤ 4) (hM : 1 ≤ M)
    (hD0 : 4 ≤ D 0) (hD : ∀ k, D (k + 1) = D k + bs k) (hDs : ∀ k, D (k + (M + 1)) = D k + s)
    (hbsP : ∀ k, bs (k + (M + 1)) = bs k) (hbs : ∀ k, 1 ≤ bs k ∧ bs k ≤ s)
    (hQ : ∀ k, QTile (bs k) 3 (φ (bs k)) (8 ^ bs k) (5 ^ bs k))
    (k a κ : ℕ) (hk : D k + 3 * bs k + 3 ≤ N)
    (hne : (fib N s e (D (k + 1)) a κ).Nonempty) :
    5 ^ bs k * ∑ κ' ∈ Finset.range 3,
        ∑ i ∈ Adm (bs k) (piece N (a * 2 ^ D (k + 1)) (D k + s) (bs k)) κ κ' (a % 2)
            ((a + G N (a * 2 ^ D (k + 1)) (D (k + 1) + s) + κ) % 2),
          potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
      ≤ 8 ^ bs k * potQ N s M D bs φ (k + 1) a κ := by
  have hDk : 4 ≤ D k := hD0.trans (D_mono D bs hD (Nat.zero_le k))
  obtain ⟨hb1, hbs'⟩ := hbs k
  -- the parent potential
  have hparent : potQ N s M D bs φ (k + 1) a κ
      = xiQ (a % 2) ((a + G N (a * 2 ^ (D k + bs k)) (D k + bs k + s) + κ) % 2) *
        φ (bs k) κ (piece N (a * 2 ^ (D k + bs k)) (D k + s) (bs k)) *
        ((∏ j ∈ Finset.Ico (k + 1) (k + M),
            wsum (φ (bs j)) (piece N (a * 2 ^ (D k + bs k)) (D j) (bs j))) *
          wsum (φ (bs (k + M))) (piece N (a * 2 ^ (D k + bs k)) (D (k + M)) (bs (k + M)))) := by
    unfold potQ
    rw [show k + 1 + M = k + (M + 1) by omega, hbsP k, hDs k, hD k,
      show k + (M + 1) = k + M + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
  -- the potential of a child
  have hchild : ∀ i < 2 ^ bs k, ∀ κ', potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
      = xiQ (i % 2) ((i + piece N (a * 2 ^ (D k + bs k)) (D k + s) (bs k) + κ') % 2) *
        φ (bs (k + M)) κ' (piece N (a * 2 ^ (D k + bs k)) (D (k + M)) (bs (k + M))) *
        (wsum (φ (bs k)) (piece N ((a * 2 ^ bs k + i) * 2 ^ D k) (D k) (bs k)) *
          ∏ j ∈ Finset.Ico (k + 1) (k + M),
            wsum (φ (bs j)) (piece N (a * 2 ^ (D k + bs k)) (D j) (bs j))) := by
    intro i hi κ'
    unfold potQ
    obtain ⟨hc1, hc2⟩ := child_bits N s a (bs k) i κ' (D k) hb1 hbs' hi
    have hDM : D k + bs k ≤ D (k + M) := by
      rw [← hD k]; exact D_mono D bs hD (by omega)
    rw [hc1, hc2, child_piece N a (bs k) i (D k) (D (k + M)) _ hi hDM,
      Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hDj : D k + bs k ≤ D j := by
      rw [← hD k]; exact D_mono D bs hD (Finset.mem_Ico.1 hj).1
    rw [child_piece N a (bs k) i (D k) (D j) _ hi hDj]
  rw [hparent, hD k] at *
  obtain ⟨hκ, hP1, hP2, hP3⟩ :=
    cell_facts N s e (D k + bs k) (bs k) a κ he (by omega) (by omega) hne
  have hX := fun i (hi : i < 2 ^ bs k) w => push_le N (bs k) a (D k) i w hi hk
  set ζ := piece N (a * 2 ^ (D k + bs k)) (D k + s) (bs k) with hζ
  set p := a % 2 with hp
  set q := (a + G N (a * 2 ^ (D k + bs k)) (D k + bs k + s) + κ) % 2 with hq
  set X := (a * 2 ^ (D k + bs k)) * (a * 2 ^ (D k + bs k)) % 2 ^ (N + 1 + (D k + bs k)) * 2 ^ 3
    / 2 ^ (N + 1 + D k) with hXdef
  set Pn := a * 2 ^ (D k + bs k) / 2 ^ (N - bs k - 3) with hPn
  set R := ∏ j ∈ Finset.Ico (k + 1) (k + M),
    wsum (φ (bs j)) (piece N (a * 2 ^ (D k + bs k)) (D j) (bs j)) with hR
  set ζn := piece N (a * 2 ^ (D k + bs k)) (D (k + M)) (bs (k + M)) with hζn
  have hXlt : X < 2 ^ (bs k + 3) := (hX 0 (by positivity) id).1
  have hT := fun κ' (hκ' : κ' ≤ 2) =>
    hQ k X hXlt Pn hP1 hP2 hP3 ζ κ hκ κ' hκ' p (by omega) q (by omega)
  -- one carry `κ'`
  have hone : ∀ κ' ∈ Finset.range 3,
      5 ^ bs k * ∑ i ∈ Adm (bs k) ζ κ κ' p q, potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
        ≤ φ (bs (k + M)) κ' ζn * (R * (8 ^ bs k * (xiQ p q * φ (bs k) κ ζ))) := by
    intro κ' hκ'
    have h1 : ∑ i ∈ Adm (bs k) ζ κ κ' p q, potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
        ≤ φ (bs (k + M)) κ' ζn * R * ∑ i ∈ Adm (bs k) ζ κ κ' p q,
            xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum (φ (bs k))) (bs k) 3 X Pn i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < 2 ^ bs k := (mem_Adm.1 hi).1.1
      rw [hchild i hi' κ']
      have hw := (hX i hi' (wsum (φ (bs k)))).2
      calc xiQ (i % 2) ((i + ζ + κ') % 2) * φ (bs (k + M)) κ' ζn *
            (wsum (φ (bs k)) (piece N ((a * 2 ^ bs k + i) * 2 ^ D k) (D k) (bs k)) * R)
          = φ (bs (k + M)) κ' ζn * R * xiQ (i % 2) ((i + ζ + κ') % 2) *
            wsum (φ (bs k)) (piece N ((a * 2 ^ bs k + i) * 2 ^ D k) (D k) (bs k)) := by ring
        _ ≤ φ (bs (k + M)) κ' ζn * R * xiQ (i % 2) ((i + ζ + κ') % 2) *
            wPush (wsum (φ (bs k))) (bs k) 3 X Pn i := Nat.mul_le_mul_left _ hw
        _ = _ := by ring
    calc 5 ^ bs k * ∑ i ∈ Adm (bs k) ζ κ κ' p q, potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
        ≤ 5 ^ bs k * (φ (bs (k + M)) κ' ζn * R * ∑ i ∈ Adm (bs k) ζ κ κ' p q,
            xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum (φ (bs k))) (bs k) 3 X Pn i) :=
          Nat.mul_le_mul_left _ h1
      _ = φ (bs (k + M)) κ' ζn * R * (5 ^ bs k * ∑ i ∈ Adm (bs k) ζ κ κ' p q,
            xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum (φ (bs k))) (bs k) 3 X Pn i) := by ring
      _ ≤ φ (bs (k + M)) κ' ζn * R * (8 ^ bs k * (xiQ p q * φ (bs k) κ ζ)) :=
          Nat.mul_le_mul_left _ (hT κ' (by have := Finset.mem_range.1 hκ'; omega))
      _ = _ := by ring
  calc 5 ^ bs k * ∑ κ' ∈ Finset.range 3,
        ∑ i ∈ Adm (bs k) ζ κ κ' p q, potQ N s M D bs φ k (a * 2 ^ bs k + i) κ'
      = ∑ κ' ∈ Finset.range 3, 5 ^ bs k *
          ∑ i ∈ Adm (bs k) ζ κ κ' p q, potQ N s M D bs φ k (a * 2 ^ bs k + i) κ' := by
        rw [Finset.mul_sum]
    _ ≤ ∑ κ' ∈ Finset.range 3,
          φ (bs (k + M)) κ' ζn * (R * (8 ^ bs k * (xiQ p q * φ (bs k) κ ζ))) :=
        Finset.sum_le_sum hone
    _ = wsum (φ (bs (k + M))) ζn * (R * (8 ^ bs k * (xiQ p q * φ (bs k) κ ζ))) := by
        rw [← Finset.sum_mul]
        congr 1
        simp [Finset.sum_range_succ, wsum]
    _ = 8 ^ bs k * (xiQ p q * φ (bs k) κ ζ * (R * wsum (φ (bs (k + M))) ζn)) := by ring

/-! ## Assembly: the stratum bound -/

theorem one_le_xiQ (p q : ℕ) : 1 ≤ xiQ p q := by unfold xiQ; split_ifs <;> omega

theorem xiQ_le (p q : ℕ) : xiQ p q ≤ 10 := by unfold xiQ; split_ifs <;> omega

theorem phi_le_wsum (φ : ℕ → ℕ → ℕ) (κ ζ : ℕ) (hκ : κ ≤ 2) : φ κ ζ ≤ wsum φ ζ := by
  unfold wsum
  interval_cases κ <;> omega

theorem fib_kap_le (N s e E a κ : ℕ) (he : e ≤ 4) (hE : 4 ≤ E)
    (hne : (fib N s e E a κ).Nonempty) : κ ≤ 2 := by
  obtain ⟨μ, hμ⟩ := hne
  rw [mem_fib, mem_St] at hμ
  obtain ⟨⟨⟨-, hlt⟩, hf, -⟩, -, hκ⟩ := hμ
  rw [← hκ]
  exact (kap_spec N s e μ E hlt hf he hE).1

/-- The arithmetic of the two ends: the top `t ≤ 24` bits and the bottom `4` bits are counted
trivially. -/
theorem assemble (N d t Lo Hi card : ℕ) (hdN : d ≤ N) (hN : N ≤ d + 27) (ht : t ≤ 24)
    (h : 5 ^ d * Lo * card ≤ 3 * 2 ^ t * (2 ^ 4 * 8 ^ d * Hi)) :
    5 ^ N * (Lo * card) ≤ 5 ^ 27 * 3 * 2 ^ 28 * Hi * 8 ^ N := by
  have h1 : (5 : ℕ) ^ N ≤ 5 ^ (d + 27) := Nat.pow_le_pow_right (by norm_num) hN
  have h2 : (2 : ℕ) ^ t ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) ht
  have h3 : (8 : ℕ) ^ d ≤ 8 ^ N := Nat.pow_le_pow_right (by norm_num) hdN
  calc 5 ^ N * (Lo * card) ≤ 5 ^ (d + 27) * (Lo * card) := Nat.mul_le_mul_right _ h1
    _ = 5 ^ 27 * (5 ^ d * Lo * card) := by rw [pow_add]; ring
    _ ≤ 5 ^ 27 * (3 * 2 ^ t * (2 ^ 4 * 8 ^ d * Hi)) := Nat.mul_le_mul_left _ h
    _ ≤ 5 ^ 27 * (3 * 2 ^ 24 * (2 ^ 4 * 8 ^ N * Hi)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)))
    _ = 5 ^ 27 * 3 * 2 ^ 28 * Hi * 8 ^ N := by
        rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 2 ^ 4 by norm_num]; ring

/-- **Single-piece strata** (`3 ≤ s ≤ 7`). -/
theorem stratum_card_le_R (s : ℕ) (hs3 : 3 ≤ s) (hs7 : s ≤ 7) (hR : RTileAt s) :
    ∃ C : ℕ, ∀ N e, e ≤ 4 → 5 ^ N * (St N s e).card ≤ C * 8 ^ N := by
  obtain ⟨g, hg1, ⟨hi, hghi⟩, hT⟩ := hR
  refine ⟨5 ^ 27 * 3 * 2 ^ 28 * hi, fun N e he => ?_⟩
  set D : ℕ → ℕ := fun k => 4 + s * k with hDdef
  have hD0 : D 0 = 4 := by simp [hDdef]
  have hD : ∀ k, D (k + 1) = D k + s := fun k => by simp only [hDdef]; ring
  obtain ⟨T, hT1, hT2⟩ : ∃ T, (∀ k < T, D k + 3 * s + 3 ≤ N) ∧ N < D T + 3 * s + 3 := by
    have hex : ∃ k, N < D k + 3 * s + 3 := ⟨N, by simp only [hDdef]; nlinarith⟩
    exact ⟨Nat.find hex, fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  have key := stratum_generic N s e he D (fun _ => s) (potR N s D g) 1 hi T (by omega) hD
    (fun _ => ⟨by omega, le_rfl⟩) (fun a κ _ => hg1 _ _ _ _) (fun a κ _ => hghi _ _ _ _)
    (fun k hk a κ hne => potR_step N s e D g he (by omega) (by omega) hD hT k a κ (hT1 k hk) hne)
  have hDT : D T = 4 + s * T := rfl
  have hdN : D T - D 0 ≤ N := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h]; omega
    · have h1 := hT1 (T - 1) (by omega)
      have h2 := hD (T - 1)
      rw [show T - 1 + 1 = T by omega] at h2
      omega
  rw [hD0] at key
  have := assemble N (D T - 4) (N + 1 - D T) 1 hi (St N s e).card (by omega) (by omega) (by omega) key
  simpa using this

theorem exists_grid (s : ℕ) (hs : 8 ≤ s) : ∃ M : ℕ, ∃ bs : ℕ → ℕ, 1 ≤ M ∧
    (∀ k, 4 ≤ bs k ∧ bs k ≤ 7) ∧ (∀ k, bs (k + (M + 1)) = bs k) ∧
    ∑ j ∈ Finset.range (M + 1), bs j = s := by
  have hK : s / 4 - 1 + 1 = s / 4 := by omega
  refine ⟨s / 4 - 1, fun k => if k % (s / 4) = 0 then 4 + s % 4 else 4, by omega, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> omega
  · intro k
    simp only [hK, Nat.add_mod_right]
  · rw [Finset.sum_range_succ']
    have h4 : ∀ j ∈ Finset.range (s / 4 - 1),
        (if (j + 1) % (s / 4) = 0 then 4 + s % 4 else 4) = 4 := by
      intro j hj
      have := Finset.mem_range.1 hj
      rw [ite_eq_right]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Finset.sum_congr rfl h4]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.zero_mod, ite_true]
    omega

theorem prod_Ico_periodic (f : ℕ → ℕ) (K : ℕ) (hf : ∀ k, f (k + K) = f k) (T : ℕ) :
    ∏ j ∈ Finset.Ico T (T + K), f j = ∏ j ∈ Finset.range K, f j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [← ih, show T + 1 + K = T + K + 1 by omega, Finset.prod_Ico_succ_top (by omega),
        Finset.prod_eq_prod_Ico_succ_bot (show T < T + K by omega), hf T, mul_comm]

theorem sum_range_periodic (f : ℕ → ℕ) (K : ℕ) (hf : ∀ k, f (k + K) = f k) (k : ℕ) :
    ∑ j ∈ Finset.range (k + K), f j
      = ∑ j ∈ Finset.range k, f j + ∑ j ∈ Finset.range K, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + K = k + K + 1 by omega, Finset.sum_range_succ, ih, hf k,
      Finset.sum_range_succ]
    ring

/-- **Strata cut into several pieces** (`s ≥ 8`). -/
theorem stratum_card_le_Q (hQ : ∀ b, 4 ≤ b → b ≤ 7 → QTileAt b) :
    ∃ C : ℕ, ∀ N s e, 8 ≤ s → e ≤ 4 → 4 ^ s * 5 ^ N * (St N s e).card ≤ C * 5 ^ s * 8 ^ N := by
  simp only [QTileAt] at hQ
  choose! φ hφ1 hex hφQ using hQ
  choose! lo hi hlo0 hratio hrange using hex
  set LO := lo 4 + lo 5 + lo 6 + lo 7 with hLO
  have hloLO : ∀ b, 4 ≤ b → b ≤ 7 → lo b ≤ LO := by
    intro b h4 h7
    interval_cases b <;> omega
  refine ⟨5 ^ 27 * 3 * 2 ^ 28 * 10 * LO, fun N s e hs he => ?_⟩
  obtain ⟨M, bs, hM, hbr, hper, hsum⟩ := exists_grid s hs
  set D : ℕ → ℕ := fun k => 4 + ∑ j ∈ Finset.range k, bs j with hDdef
  have hD0 : D 0 = 4 := by simp [hDdef]
  have hD : ∀ k, D (k + 1) = D k + bs k := fun k => by
    simp only [hDdef, Finset.sum_range_succ]; ring
  have hDs : ∀ k, D (k + (M + 1)) = D k + s := fun k => by
    simp only [hDdef]
    rw [sum_range_periodic bs (M + 1) hper k, hsum]; ring
  have hbs : ∀ k, 1 ≤ bs k ∧ bs k ≤ s := fun k => by
    have := hbr k
    exact ⟨by omega, by omega⟩
  have hDge : ∀ k, k ≤ D k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => rw [hD k]; have := hbr k; omega
  obtain ⟨T, hT1, hT2⟩ : ∃ T, (∀ k < T, D k + 24 ≤ N) ∧ N < D T + 24 := by
    have hex : ∃ k, N < D k + 24 := ⟨N, by have := hDge N; omega⟩
    exact ⟨Nat.find hex, fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  set Lo := ∏ j ∈ Finset.range M, lo (bs j) with hLo
  set H := ∏ j ∈ Finset.range (M + 1), hi (bs j) with hH
  have hbase : ∀ a κ, (fib N s e (D 0) a κ).Nonempty → Lo ≤ potQ N s M D bs φ 0 a κ := by
    intro a κ hne
    unfold potQ
    rw [zero_add, ← Finset.range_eq_Ico]
    calc Lo = 1 * 1 * Lo := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (one_le_xiQ _ _)
          (hφ1 _ (hbr M).1 (hbr M).2 _ _)) (Finset.prod_le_prod fun j _ =>
            (hrange (bs j) (hbr j).1 (hbr j).2 _
              (piece_fib_lt N s e (D 0) a κ (D j) (bs j)
                (D_mono D bs hD (Nat.zero_le j)) hne)).1)
  have htop : ∀ a κ, (fib N s e (D T) a κ).Nonempty → potQ N s M D bs φ T a κ ≤ 10 * H := by
    intro a κ hne
    have hκ := fib_kap_le N s e (D T) a κ he
      (by have := D_mono D bs hD (Nat.zero_le T); omega) hne
    have hHT : H = (∏ j ∈ Finset.Ico T (T + M), hi (bs j)) * hi (bs (T + M)) := by
      rw [hH, ← prod_Ico_periodic (fun j => hi (bs j)) (M + 1) (fun k => by rw [hper k]) T,
        show T + (M + 1) = T + M + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
    unfold potQ
    rw [hHT]
    have h1 : φ (bs (T + M)) κ (piece N (a * 2 ^ D T) (D (T + M)) (bs (T + M)))
        ≤ hi (bs (T + M)) :=
      (phi_le_wsum _ _ _ hκ).trans
        (hrange (bs (T + M)) (hbr _).1 (hbr _).2 _
          (piece_fib_lt N s e (D T) a κ (D (T + M)) (bs (T + M))
            (D_mono D bs hD (by omega)) hne)).2
    have h2 : ∏ j ∈ Finset.Ico T (T + M), wsum (φ (bs j)) (piece N (a * 2 ^ D T) (D j) (bs j))
        ≤ ∏ j ∈ Finset.Ico T (T + M), hi (bs j) :=
      Finset.prod_le_prod fun j hj =>
        (hrange (bs j) (hbr j).1 (hbr j).2 _
          (piece_fib_lt N s e (D T) a κ (D j) (bs j)
            (D_mono D bs hD (Finset.mem_Ico.1 hj).1) hne)).2
    calc _ ≤ 10 * hi (bs (T + M)) * ∏ j ∈ Finset.Ico T (T + M), hi (bs j) :=
          Nat.mul_le_mul (Nat.mul_le_mul (xiQ_le _ _) h1) h2
      _ = _ := by ring
  have key := stratum_generic N s e he D bs (potQ N s M D bs φ) Lo (10 * H) T (by omega) hD hbs
    hbase htop
    (fun k hk a κ hne => potQ_step N s e M D bs φ he hM (by omega) hD hDs hper hbs
      (fun k => hφQ (bs k) (hbr k).1 (hbr k).2) k a κ
      (by have := hT1 k hk; have := hbr k; omega) hne)
  have hdN : D T - D 0 ≤ N := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h]; omega
    · have h1 := hT1 (T - 1) (by omega)
      have h2 := hD (T - 1)
      have h3 := hbr (T - 1)
      rw [show T - 1 + 1 = T by omega] at h2
      omega
  rw [hD0] at key
  have hD4 : 4 ≤ D T := by have := D_mono D bs hD (Nat.zero_le T); omega
  have hA := assemble N (D T - 4) (N + 1 - D T) Lo (10 * H) (St N s e).card (by omega) (by omega)
    (by omega) key
  -- the ratio of the weights over one period
  set Lall := ∏ j ∈ Finset.range (M + 1), lo (bs j) with hLall
  have hLall' : Lall = Lo * lo (bs M) := by rw [hLall, Finset.prod_range_succ]
  have hLpos : 0 < Lall := Finset.prod_pos fun j _ => hlo0 (bs j) (hbr j).1 (hbr j).2
  have hHL : H * 4 ^ s ≤ Lall * 5 ^ s := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, hH, hLall,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j _ => hratio (bs j) (hbr j).1 (hbr j).2
  have hlM := hloLO (bs M) (hbr M).1 (hbr M).2
  refine Nat.le_of_mul_le_mul_left (c := Lall) ?_ hLpos
  calc Lall * (4 ^ s * 5 ^ N * (St N s e).card)
      = 4 ^ s * lo (bs M) * (5 ^ N * (Lo * (St N s e).card)) := by rw [hLall']; ring
    _ ≤ 4 ^ s * lo (bs M) * (5 ^ 27 * 3 * 2 ^ 28 * (10 * H) * 8 ^ N) :=
        Nat.mul_le_mul_left _ hA
    _ = 5 ^ 27 * 3 * 2 ^ 28 * 10 * lo (bs M) * 8 ^ N * (H * 4 ^ s) := by ring
    _ ≤ 5 ^ 27 * 3 * 2 ^ 28 * 10 * LO * 8 ^ N * (Lall * 5 ^ s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlM)) hHL
    _ = Lall * (5 ^ 27 * 3 * 2 ^ 28 * 10 * LO * 5 ^ s * 8 ^ N) := by ring

/-- **The stratum bound**: queue certificates for `4 … 7` bits and single-piece row certificates
for `3 … 7` bits bound every stratum `s ≥ 3` by `C (5/4)^s (8/5)^N`. -/
@[blueprint (title := "Stratum bound from the tiles: #St N s e <= C (5/4)^s (8/5)^N for every s >= 3")]
theorem stratum_card_le (hQ : ∀ b, 4 ≤ b → b ≤ 7 → QTileAt b)
    (hR : ∀ b, 3 ≤ b → b ≤ 7 → RTileAt b) :
    ∃ C : ℕ, ∀ N s e, 3 ≤ s → e ≤ 4 →
      4 ^ s * 5 ^ N * (St N s e).card ≤ C * 5 ^ s * 8 ^ N := by
  obtain ⟨CQ, hCQ⟩ := stratum_card_le_Q hQ
  obtain ⟨C3, h3⟩ := stratum_card_le_R 3 (by norm_num) (by norm_num) (hR 3 (by norm_num) (by norm_num))
  obtain ⟨C4, h4⟩ := stratum_card_le_R 4 (by norm_num) (by norm_num) (hR 4 (by norm_num) (by norm_num))
  obtain ⟨C5, h5⟩ := stratum_card_le_R 5 (by norm_num) (by norm_num) (hR 5 (by norm_num) (by norm_num))
  obtain ⟨C6, h6⟩ := stratum_card_le_R 6 (by norm_num) (by norm_num) (hR 6 (by norm_num) (by norm_num))
  obtain ⟨C7, h7⟩ := stratum_card_le_R 7 (by norm_num) (by norm_num) (hR 7 (by norm_num) (by norm_num))
  refine ⟨CQ + C3 + C4 + C5 + C6 + C7, fun N s e hs he => ?_⟩
  rcases Nat.lt_or_ge s 8 with hlt | hge
  · have hsmall : ∀ C', 5 ^ N * (St N s e).card ≤ C' * 8 ^ N →
        C' ≤ CQ + C3 + C4 + C5 + C6 + C7 →
        4 ^ s * 5 ^ N * (St N s e).card ≤ (CQ + C3 + C4 + C5 + C6 + C7) * 5 ^ s * 8 ^ N := by
      intro C' h hC'
      have h45 : (4 : ℕ) ^ s ≤ 5 ^ s := Nat.pow_le_pow_left (by norm_num) s
      calc 4 ^ s * 5 ^ N * (St N s e).card = 4 ^ s * (5 ^ N * (St N s e).card) := by ring
        _ ≤ 5 ^ s * (C' * 8 ^ N) := Nat.mul_le_mul h45 h
        _ ≤ 5 ^ s * ((CQ + C3 + C4 + C5 + C6 + C7) * 8 ^ N) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC')
        _ = _ := by ring
    interval_cases s
    · exact hsmall C3 (h3 N e he) (by omega)
    · exact hsmall C4 (h4 N e he) (by omega)
    · exact hsmall C5 (h5 N e he) (by omega)
    · exact hsmall C6 (h6 N e he) (by omega)
    · exact hsmall C7 (h7 N e he) (by omega)
  · calc 4 ^ s * 5 ^ N * (St N s e).card ≤ CQ * 5 ^ s * 8 ^ N := hCQ N s e hge he
      _ ≤ (CQ + C3 + C4 + C5 + C6 + C7) * 5 ^ s * 8 ^ N :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end NormalNumbers.BorelClass.TopQueue
