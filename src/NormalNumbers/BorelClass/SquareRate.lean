/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareTile
import NormalNumbers.BorelClass.JointRate

/-!
# The joint square rate is at most `3/2`

Lane E, lap 5; see `SquareTile.lean` (the tile inequality
and its certificates) and `JointRate.lean` (lap 4: rate `8/5`, strata, `Bodd`).

`J k` is the set of `r < 2^k` with `r` and `r² mod 2^k` both free of adjacent ones; it is
`CubeBlock.jointRes k`.  `Bodd k` is the odd part of the tree `B k` (modulus `2^(k+1)`).

* `Bodd_card_le32`: **`2^k · #(Bodd k) ≤ (2^20 + 138) · 3^k`**.
* `J_card_le`: **`2^k · #(J k) ≤ 12 (2^20 + 138) · 3^k`**, which is `CubeBlock.SquareJointRate`
  (`SquareJointRateProved.lean`).

**Proof.**  An odd free `r ≠ 1` is `1 + 2^α y`, `y` odd, `α ≥ 2`.
* `α ∈ {2, 3}` (class `PB4`): every window of `10` bits has at most `57` continuations and
  `57 · 2^10 ≤ 3^10` (`certB4_true`, `W10_le`, `classB4_bound`); this is lap 4's window step.
* `α ≥ 4` (class `PS α`): a node `ρ` at level `K ≥ 2α + 1` carries the potential
  `pot = ξ(p, q) · min(w(L), w(L - 1))`, where `L = ⌊ρ²/2^(K+1)⌋ mod 2^α` is its look-ahead,
  `p` is bit `K - 1` of `ρ`, `q` is bit `K` of `ρ²`, and `w` is the tile weight of the multiplier
  `v = ⌊ρ/2^α⌋ mod 2^α`.  A row `h` of `α` new bits has output row `(L + h) mod 2^α`
  (`out_row`) and new look-ahead `(D + v h + ⌊(L + h)/2^α⌋) mod 2^α` with `D` depending on `ρ`
  only (`look_row`), so the nodes above `ρ` are admissible rows of the tile and the tile
  inequality gives `fiber_le`, hence `pot_step`: **the total potential contracts by `(3/2)^α`
  per `α` levels**.  The minimum over `L` and `L - 1` is the pending carry: the tile wants the
  look-ahead as `c + κ`, and a child's look-ahead is `(v h + d) + κ'` with `κ'` its row's carry.
  Below level `3α` the stratum is counted by `fib` (`stratum_card_le`), which with the weight
  ratio `(5/4)^α` leaves the factor `(845/864)^α` (`stratum_bound32`); the strata sum
  geometrically (`geom32`).
* All residues: an even member of `J (k + 2)` halves into `J k` and an odd one truncates into
  `Bodd (k + 1)`, each two-to-one (`J_card_rec`), and `9 - 2 · 4 = 1` (`J_card_le_of_odd`).

**Weight.**  The rate `3/2` is the node's, not the truth: the tree grows like `1.35^k` at
`k = 30` (`experiments/ruler_zero/probe4_chain.py`), and the tile inequalities hold with room
(the row map's rate is about `1.41` per bit at `4` to `7` bits, `probe5_genu.py`).  Over `𝔽₂`
the count is `fib (k + 2)`.  The result bounds exceptions in the pencils `x² - 2^L x + c` on the
range where only `c` and `c²` are displayed; it does not move `ExceptionCount`.

**Trust.**  Six compiled finite checks: `SquareTile.certT_4 … certT_7`, `certB4_true`, and none
of lap 4's (this file uses `JointRate` only for `PS`, `Bodd`, `stratum_card_le`,
`stratum_empty`, `card_Bc_le`).
-/

namespace NormalNumbers.BorelClass.SquareRate

open NormalNumbers.BorelClass.SquareWindow NormalNumbers.BorelClass.SquareTile

/-! ## Look-ahead and potential -/

/-- The look-ahead of `ρ` at level `K`: bits `[K + 1, K + 1 + α)` of `ρ²`. -/
def Lk (α K ρ : ℕ) : ℕ := ρ ^ 2 / 2 ^ (K + 1) % 2 ^ α

/-- Bit `K - 1` of `ρ`. -/
def pbit (K ρ : ℕ) : ℕ := ρ / 2 ^ (K - 1) % 2

/-- Bit `K` of `ρ²`. -/
def qbit (K ρ : ℕ) : ℕ := ρ ^ 2 / 2 ^ K % 2

/-- The multiplier of `ρ` in the stratum `α`: bits `[α, 2α)` of `ρ`. -/
def vof (α ρ : ℕ) : ℕ := ρ / 2 ^ α % 2 ^ α

/-- The weight of a look-ahead `L`, minimized over its two representations `c + κ`, `κ ≤ 1`. -/
def wmin (α : ℕ) (w : ℕ → ℕ) (L : ℕ) : ℕ := min (w L) (w ((L + 2 ^ α - 1) % 2 ^ α))

/-- The potential of a node `ρ` at level `K`. -/
def pot (α : ℕ) (w : ℕ → ℕ → ℕ) (K ρ : ℕ) : ℕ :=
  xi (pbit K ρ) (qbit K ρ) * wmin α (w (vof α ρ)) (Lk α K ρ)

theorem wmin_le (α : ℕ) (w : ℕ → ℕ) (c κ L : ℕ) (hc : c < 2 ^ α) (hκ : κ ≤ 1)
    (hL : L = (c + κ) % 2 ^ α) : wmin α w L ≤ w c := by
  unfold wmin
  have hκ' : κ = 0 ∨ κ = 1 := by omega
  rcases hκ' with rfl | rfl
  · rw [add_zero, Nat.mod_eq_of_lt hc] at hL
    rw [hL]; exact min_le_left _ _
  · have : (L + 2 ^ α - 1) % 2 ^ α = c := by
      rcases Nat.lt_or_ge (c + 1) (2 ^ α) with h | h
      · rw [Nat.mod_eq_of_lt h] at hL
        rw [hL, show c + 1 + 2 ^ α - 1 = c + 2 ^ α by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hc]
      · have h1 : c + 1 = 2 ^ α := by omega
        rw [h1, Nat.mod_self] at hL
        rw [hL, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [this]; exact min_le_right _ _

/-! ## One row of the square -/

/-- **Master identity.**  For `K = 2α + 1 + e` and `ρ ≡ 1 (mod 2^α)`, the square of
`ρ + 2^K h` above bit `K + 1`, split at `α` bits. -/
theorem master (α e ρ h : ℕ) (hρ : ρ % 2 ^ α = 1) :
    (ρ + 2 ^ (2 * α + 1 + e) * h) ^ 2 / 2 ^ (2 * α + 1 + e + 1)
      = (ρ ^ 2 / 2 ^ (2 * α + 1 + e + 1) % 2 ^ α + h) +
        2 ^ α * (ρ ^ 2 / 2 ^ (2 * α + 1 + e + 1) / 2 ^ α + ρ / 2 ^ α * h +
          2 ^ α * (2 ^ e * h ^ 2)) := by
  set E := ρ ^ 2 / 2 ^ (2 * α + 1 + e + 1) with hE
  have e1 : (ρ + 2 ^ (2 * α + 1 + e) * h) ^ 2
      = ρ ^ 2 + 2 ^ (2 * α + 1 + e + 1) * (ρ * h + 2 ^ (2 * α + e) * h ^ 2) := by
    rw [show 2 * α + 1 + e + 1 = (2 * α + e) + 2 by omega,
      show 2 * α + 1 + e = (2 * α + e) + 1 by omega, pow_add, pow_add]
    ring
  rw [e1, Nat.add_mul_div_left _ _ (by positivity), ← hE]
  have h1 := Nat.mod_add_div E (2 ^ α)
  have h2 := Nat.mod_add_div ρ (2 ^ α)
  rw [hρ] at h2
  have e2 : ρ * h = h + 2 ^ α * (ρ / 2 ^ α * h) := by
    nth_rewrite 1 [← h2]; ring
  have e3 : (2 : ℕ) ^ (2 * α + e) = 2 ^ α * (2 ^ α * 2 ^ e) := by
    rw [two_mul, pow_add, pow_add]; ring
  rw [e2, e3]
  nth_rewrite 1 [← h1]
  ring

/-- The output row: bits `[K + 1, K + 1 + α)` of `(ρ + 2^K h)²`. -/
theorem out_row (α K ρ h : ℕ) (hK : 2 * α + 1 ≤ K) (hρ : ρ % 2 ^ α = 1) :
    (ρ + 2 ^ K * h) ^ 2 / 2 ^ (K + 1) % 2 ^ α = (Lk α K ρ + h) % 2 ^ α := by
  obtain ⟨e, rfl⟩ : ∃ e, K = 2 * α + 1 + e := ⟨K - (2 * α + 1), by omega⟩
  rw [master α e ρ h hρ, Nat.add_mul_mod_self_left]
  rfl

/-- The new look-ahead. -/
theorem look_row (α K ρ h : ℕ) (hK : 2 * α + 1 ≤ K) (hρ : ρ % 2 ^ α = 1) :
    Lk α (K + α) (ρ + 2 ^ K * h)
      = (ρ ^ 2 / 2 ^ (K + 1) / 2 ^ α % 2 ^ α + vof α ρ * h + (Lk α K ρ + h) / 2 ^ α) % 2 ^ α := by
  obtain ⟨e, rfl⟩ : ∃ e, K = 2 * α + 1 + e := ⟨K - (2 * α + 1), by omega⟩
  unfold Lk vof
  have e0 : (2 : ℕ) ^ (2 * α + 1 + e + α + 1) = 2 ^ (2 * α + 1 + e + 1) * 2 ^ α := by
    rw [← pow_add]; congr 1; omega
  rw [e0, ← Nat.div_div_eq_div_mul, master α e ρ h hρ, Nat.add_mul_div_left _ _ (by positivity)]
  set E := ρ ^ 2 / 2 ^ (2 * α + 1 + e + 1)
  set A := (E % 2 ^ α + h) / 2 ^ α
  have key : A + (E / 2 ^ α + ρ / 2 ^ α * h + 2 ^ α * (2 ^ e * h ^ 2))
      ≡ E / 2 ^ α % 2 ^ α + ρ / 2 ^ α % 2 ^ α * h + A [MOD 2 ^ α] := by
    have m1 : E / 2 ^ α ≡ E / 2 ^ α % 2 ^ α [MOD 2 ^ α] := (Nat.mod_modEq _ _).symm
    have m2 : ρ / 2 ^ α * h ≡ ρ / 2 ^ α % 2 ^ α * h [MOD 2 ^ α] :=
      ((Nat.mod_modEq _ _).symm).mul_right h
    have m3 : 2 ^ α * (2 ^ e * h ^ 2) ≡ 0 [MOD 2 ^ α] :=
      (Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _)
    have := (Nat.ModEq.refl A).add ((m1.add m2).add m3)
    rw [add_zero] at this
    exact this.trans (by rw [add_comm])
  exact key

/-! ## The stratum and its potential -/

theorem mem_Bc {P : ℕ → Prop} [DecidablePred P] {m k r : ℕ} :
    r ∈ Bc P m k ↔ (r < 2 ^ k ∧ Free r ∧ Free (r ^ 2 % 2 ^ (k + 1))) ∧ P (r % 2 ^ m) := by
  simp [Bc, mem_B]

/-- Truncation maps the class at level `K + a` to the class at level `K`. -/
theorem trunc_mem {P : ℕ → Prop} [DecidablePred P] {m K a r : ℕ} (hmK : m ≤ K) (hK : 1 ≤ K)
    (hr : r ∈ Bc P m (K + a)) : r % 2 ^ K ∈ Bc P m K := by
  rw [mem_Bc] at hr ⊢
  obtain ⟨⟨-, hf, hs⟩, hP⟩ := hr
  refine ⟨⟨Nat.mod_lt _ (by positivity), hf.mod K, ?_⟩, ?_⟩
  · rw [sq_mod_lift r K hK]
    have : r ^ 2 % 2 ^ (K + 1) = r ^ 2 % 2 ^ (K + a + 1) % 2 ^ (K + 1) :=
      (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))).symm
    rw [this]
    exact hs.mod _
  · rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hmK)]

theorem stratum_facts {α m K ρ : ℕ} (hα : 1 ≤ α) (hm : α + 1 ≤ m)
    (hρ : ρ ∈ Bc (PS α) m K) :
    ρ % 2 ^ α = 1 ∧ vof α ρ % 2 = 1 ∧ Free (vof α ρ) := by
  rw [mem_Bc] at hρ
  obtain ⟨⟨-, hf, -⟩, hP⟩ := hρ
  unfold PS at hP
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)] at hP
  have h2α : 2 ≤ 2 ^ α :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
  have hsplit : ρ % (2 ^ α * 2) = ρ % 2 ^ α + 2 ^ α * (ρ / 2 ^ α % 2) := Nat.mod_mul
  rw [← pow_succ, hP] at hsplit
  have h0 : ρ % 2 ^ α < 2 ^ α := Nat.mod_lt _ (by positivity)
  have hodd : ρ / 2 ^ α % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (ρ / 2 ^ α) with h | h
    · rw [h] at hsplit; omega
    · exact h
  refine ⟨by rw [hodd] at hsplit; omega, ?_, (hf.div α).mod α⟩
  unfold vof
  rw [mod_two_of_mod_pow _ _ hα]; exact hodd

/-- **The fiber inequality.**  Above a node `ρ` of the stratum at level `K ≥ 2α + 1`, the
potentials of the nodes `α` levels up sum to at most `num/den` times the potential of `ρ`. -/
theorem fiber_le (α m K : ℕ) (hα : 1 ≤ α) (hm : α + 1 ≤ m) (hK : 2 * α + 1 ≤ K)
    (w : ℕ → ℕ → ℕ) (num den ρ : ℕ) (hρ : ρ ∈ Bc (PS α) m K)
    (hT : Tile α (vof α ρ) (w (vof α ρ)) num den) :
    den * ∑ ρ' ∈ (Bc (PS α) m (K + α)).filter (fun ρ' => ρ' % 2 ^ K = ρ), pot α w (K + α) ρ'
      ≤ num * pot α w K ρ := by
  have hpos : 0 < 2 ^ α := by positivity
  obtain ⟨hρ1, -, -⟩ := stratum_facts hα hm hρ
  set v := vof α ρ with hv
  set L := Lk α K ρ with hL
  set p := pbit K ρ with hp
  set q := qbit K ρ with hq
  set D := ρ ^ 2 / 2 ^ (K + 1) / 2 ^ α % 2 ^ α with hD
  have hLlt : L < 2 ^ α := Nat.mod_lt _ hpos
  -- a representation `c + κ` of the look-ahead attaining the minimum
  obtain ⟨c, κ, hc, hκ, hcL, hw⟩ : ∃ c κ, c < 2 ^ α ∧ κ ≤ 1 ∧ (c + κ) % 2 ^ α = L ∧
      wmin α (w v) L = w v c := by
    by_cases hle : w v L ≤ w v ((L + 2 ^ α - 1) % 2 ^ α)
    · exact ⟨L, 0, hLlt, by omega, by rw [add_zero, Nat.mod_eq_of_lt hLlt], min_eq_left hle⟩
    · refine ⟨(L + 2 ^ α - 1) % 2 ^ α, 1, Nat.mod_lt _ hpos, le_refl _, ?_,
        min_eq_right (by omega)⟩
      rw [Nat.mod_add_mod, show L + 2 ^ α - 1 + 1 = L + 2 ^ α by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hLlt]
  set κ₀ := (c + κ) / 2 ^ α with hκ₀
  have hκ₀le : κ₀ ≤ 1 := by
    have : (c + κ) / 2 ^ α < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
    omega
  have hcκ : c + κ = L + 2 ^ α * κ₀ := by
    have := Nat.mod_add_div (c + κ) (2 ^ α)
    rw [hcL] at this
    exact this.symm
  set d := (D + 2 ^ α - κ₀) % 2 ^ α with hd
  -- the two row facts in terms of the representation
  have hout : ∀ h, (c + κ + h) % 2 ^ α = (ρ + 2 ^ K * h) ^ 2 / 2 ^ (K + 1) % 2 ^ α := by
    intro h
    rw [out_row α K ρ h hK hρ1, hcκ, add_right_comm, Nat.add_mul_mod_self_left]
  have hlook : ∀ h, Lk α (K + α) (ρ + 2 ^ K * h)
      = ((v * h + d) % 2 ^ α + (c + κ + h) / 2 ^ α) % 2 ^ α := by
    intro h
    have e0 : (c + κ + h) / 2 ^ α = κ₀ + (L + h) / 2 ^ α := by
      rw [hcκ, show L + 2 ^ α * κ₀ + h = (L + h) + 2 ^ α * κ₀ by ring,
        Nat.add_mul_div_left _ _ hpos, add_comm]
    rw [look_row α K ρ h hK hρ1, e0, Nat.mod_add_mod, ← hv, ← hL, ← hD, hd]
    set A := (L + h) / 2 ^ α
    have e1 : v * h + (D + 2 ^ α - κ₀) % 2 ^ α + (κ₀ + A)
        = (D + 2 ^ α - κ₀) % 2 ^ α + (v * h + A + κ₀) := by ring
    rw [e1, Nat.mod_add_mod,
      show D + 2 ^ α - κ₀ + (v * h + A + κ₀) = D + v * h + A + 2 ^ α by omega, Nat.add_mod_right]
  -- the sum over the fiber is a sum over admissible rows
  have hsum : ∑ ρ' ∈ (Bc (PS α) m (K + α)).filter (fun ρ' => ρ' % 2 ^ K = ρ), pot α w (K + α) ρ'
      ≤ ∑ h ∈ Adm α c κ p q,
          xi (top α h) (top α ((c + κ + h) % 2 ^ α)) * w v ((v * h + d) % 2 ^ α) := by
    have key : ∀ ρ' ∈ (Bc (PS α) m (K + α)).filter (fun ρ' => ρ' % 2 ^ K = ρ),
        ρ' / 2 ^ K ∈ Adm α c κ p q ∧
        pot α w (K + α) ρ' ≤ xi (top α (ρ' / 2 ^ K)) (top α ((c + κ + ρ' / 2 ^ K) % 2 ^ α)) *
          w v ((v * (ρ' / 2 ^ K) + d) % 2 ^ α) := by
      intro ρ' hρ'
      rw [Finset.mem_filter, mem_Bc] at hρ'
      obtain ⟨⟨⟨hlt, hf, hs⟩, -⟩, hmod⟩ := hρ'
      set h := ρ' / 2 ^ K with hh
      have hρ'eq : ρ' = ρ + 2 ^ K * h := by
        rw [← hmod]; exact (Nat.mod_add_div ρ' _).symm
      have hhlt : h < 2 ^ α := by
        rw [hh, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hlt
      have ho : (c + κ + h) % 2 ^ α = ρ' ^ 2 / 2 ^ (K + 1) % 2 ^ α := by
        rw [hout h, ← hρ'eq]
      have hs' : Free (ρ' ^ 2 % 2 ^ (K + 1 + α)) := by
        rw [show K + 1 + α = K + α + 1 by omega]; exact hs
      refine ⟨?_, ?_⟩
      · rw [mem_Adm]
        refine ⟨⟨hhlt, hf.div K⟩, ?_, ?_, ?_⟩
        · have := hf.not_bits (K - 1)
          rw [show K - 1 + 1 = K by omega] at this
          rw [hp]
          unfold pbit
          rw [← hmod, bit_mod _ _ _ (by omega)]
          exact this
        · rw [ho, ← mod_add_div_pow]
          exact hs'.div (K + 1)
        · rw [ho, mod_two_of_mod_pow _ _ hα, hq]
          unfold qbit
          have hb := hs'.not_bits K
          rw [bit_mod _ _ _ (by omega), bit_mod _ _ _ (by omega)] at hb
          have e : ρ ^ 2 / 2 ^ K % 2 = ρ' ^ 2 / 2 ^ K % 2 := by
            rw [← bit_mod (ρ ^ 2) (K + 1) K (by omega), ← bit_mod (ρ' ^ 2) (K + 1) K (by omega),
              ← hmod, sq_mod_lift ρ' K (by omega)]
          rw [e]
          exact hb
      · unfold pot
        have e1 : pbit (K + α) ρ' = top α h := by
          unfold pbit
          rw [top_of_lt α h hα hhlt, hh, Nat.div_div_eq_div_mul, ← pow_add,
            show K + (α - 1) = K + α - 1 by omega]
        have e2 : qbit (K + α) ρ' = top α ((c + κ + h) % 2 ^ α) := by
          unfold qbit
          rw [ho, top_mod _ _ hα, Nat.div_div_eq_div_mul, ← pow_add,
            show K + 1 + (α - 1) = K + α by omega]
        have e3 : vof α ρ' = v := by
          rw [hv]
          unfold vof
          obtain ⟨e, rfl⟩ : ∃ e, K = α + α + e := ⟨K - (α + α), by omega⟩
          rw [hρ'eq, show (2 : ℕ) ^ (α + α + e) * h = 2 ^ α * (2 ^ α * (2 ^ e * h)) by
            rw [pow_add, pow_add]; ring, Nat.add_mul_div_left _ _ hpos,
            Nat.add_mul_mod_self_left]
        rw [e1, e2, e3]
        refine Nat.mul_le_mul_left _ ?_
        refine wmin_le α (w v) _ ((c + κ + h) / 2 ^ α) _ (Nat.mod_lt _ hpos) ?_ ?_
        · have : (c + κ + h) / 2 ^ α < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
          omega
        · rw [hρ'eq, hlook h]
    refine sum_le_sum_of_inj (fun ρ' => ρ' / 2 ^ K) _ _ (fun ρ' hρ' => (key ρ' hρ').1) ?_
      (fun ρ' hρ' => (key ρ' hρ').2)
    intro r hr r' hr' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr hr'
    have a1 := Nat.mod_add_div r (2 ^ K)
    have a2 := Nat.mod_add_div r' (2 ^ K)
    simp only at heq
    rw [hr.2, heq] at a1
    rw [hr'.2] at a2
    omega
  have hple : p ≤ 1 := by rw [hp]; unfold pbit; omega
  have hqle : q ≤ 1 := by rw [hq]; unfold qbit; omega
  calc den * ∑ ρ' ∈ (Bc (PS α) m (K + α)).filter (fun ρ' => ρ' % 2 ^ K = ρ), pot α w (K + α) ρ'
      ≤ den * ∑ h ∈ Adm α c κ p q,
          xi (top α h) (top α ((c + κ + h) % 2 ^ α)) * w v ((v * h + d) % 2 ^ α) :=
        Nat.mul_le_mul_left _ hsum
    _ ≤ num * (xi p q * w v c) := hT c hc d (Nat.mod_lt _ hpos) κ hκ p hple q hqle
    _ = num * pot α w K ρ := by
        unfold pot
        rw [← hv, ← hL, ← hp, ← hq, hw]

/-- **The potential contracts.**  If every multiplier of the stratum has a tile inequality with
ratio `num/den`, the total potential at level `K + α` is at most `num/den` times that at level
`K`, for `K ≥ 2α + 1`. -/
@[blueprint (title := "Stratum potential contracts by num/den per alpha levels from level 2 alpha + 1")]
theorem pot_step (α m K : ℕ) (hα : 1 ≤ α) (hm : α + 1 ≤ m) (hmK : m ≤ K) (hK : 2 * α + 1 ≤ K)
    (w : ℕ → ℕ → ℕ) (num den : ℕ)
    (hT : ∀ ρ ∈ Bc (PS α) m K, Tile α (vof α ρ) (w (vof α ρ)) num den) :
    den * ∑ ρ' ∈ Bc (PS α) m (K + α), pot α w (K + α) ρ'
      ≤ num * ∑ ρ ∈ Bc (PS α) m K, pot α w K ρ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ' => ρ' % 2 ^ K)
    (fun ρ' hρ' => trunc_mem hmK (by omega) hρ'), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun ρ hρ => fiber_le α m K hα hm hK w num den ρ hρ (hT ρ hρ)

/-! ## The stratum bound -/

theorem key_gen (A B α j : ℕ) (h : A * 676 ≤ B * 576) (hj : j ≤ 2 * α) :
    A ^ α * 26 ^ j ≤ B ^ α * 24 ^ j := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * α = j + d := ⟨2 * α - j, by omega⟩
  have h' : A * 26 ^ 2 ≤ B * 24 ^ 2 := by norm_num; exact h
  have h0 : A ^ α * 26 ^ (2 * α) ≤ B ^ α * 24 ^ (2 * α) := by
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h' α
  rw [hd, pow_add, pow_add] at h0
  refine Nat.le_of_mul_le_mul_right (c := 24 ^ d) ?_ (by positivity)
  calc A ^ α * 26 ^ j * 24 ^ d ≤ A ^ α * 26 ^ j * 26 ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
    _ = A ^ α * (26 ^ j * 26 ^ d) := by ring
    _ ≤ B ^ α * (24 ^ j * 24 ^ d) := h0
    _ = B ^ α * 24 ^ j * 24 ^ d := by ring

theorem pot_bounds (α m K lo hi : ℕ) (hα : 1 ≤ α) (hm : α + 1 ≤ m) (w : ℕ → ℕ → ℕ)
    (hw : ∀ v, v % 2 = 1 → Free v → ∀ c < 2 ^ α, lo ≤ w v c ∧ w v c ≤ hi) (ρ : ℕ)
    (hρ : ρ ∈ Bc (PS α) m K) : 2 * lo ≤ pot α w K ρ ∧ pot α w K ρ ≤ 3 * hi := by
  obtain ⟨-, hodd, hfree⟩ := stratum_facts hα hm hρ
  have hpos : 0 < 2 ^ α := by positivity
  have h1 := hw _ hodd hfree (Lk α K ρ) (Nat.mod_lt _ hpos)
  have h2 := hw _ hodd hfree ((Lk α K ρ + 2 ^ α - 1) % 2 ^ α) (Nat.mod_lt _ hpos)
  unfold pot wmin
  exact ⟨Nat.mul_le_mul (two_le_xi _ _) (le_min h1.1 h2.1),
    Nat.mul_le_mul (xi_le _ _) ((min_le_left _ _).trans h1.2)⟩

/-- From level `K₀ ≥ 2α + 1` on, the stratum grows by at most `(3/2)^α` per `α` levels, up to
the ratio of the weights. -/
theorem stratum_pot (α m lo hi : ℕ) (hα : 1 ≤ α) (hm : α + 1 ≤ m) (hm2 : m ≤ 2 * α + 1)
    (H : ∀ v, v % 2 = 1 → Free v → TileOK α v lo hi) (K₀ n : ℕ) (hK : 2 * α + 1 ≤ K₀) :
    2 * lo * 2 ^ (α * n) * (Bc (PS α) m (K₀ + α * n)).card
      ≤ 3 * hi * 3 ^ (α * n) * (Bc (PS α) m K₀).card := by
  classical
  let w : ℕ → ℕ → ℕ := fun v =>
    if h : v % 2 = 1 ∧ Free v then Classical.choose (H v h.1 h.2) else fun _ => 0
  have hwT : ∀ v, v % 2 = 1 → Free v →
      Tile α v (w v) (3 ^ α) (2 ^ α) ∧ ∀ c < 2 ^ α, lo ≤ w v c ∧ w v c ≤ hi := by
    intro v h1 h2
    have := Classical.choose_spec (H v h1 h2)
    simp only [w, dif_pos (And.intro h1 h2)]
    exact this
  have hΦ : ∀ n, 2 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n), pot α w (K₀ + α * n) ρ
      ≤ 3 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m K₀, pot α w K₀ ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := pot_step α m (K₀ + α * n) hα hm (by omega) (by omega) w (3 ^ α) (2 ^ α)
        (fun ρ hρ => by
          obtain ⟨-, hodd, hfree⟩ := stratum_facts hα hm hρ
          exact (hwT _ hodd hfree).1)
      rw [show K₀ + α * (n + 1) = K₀ + α * n + α by ring, show α * (n + 1) = α * n + α by ring,
        pow_add, pow_add]
      calc 2 ^ (α * n) * 2 ^ α * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n + α), pot α w (K₀ + α * n + α) ρ
          = 2 ^ (α * n) * (2 ^ α * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n + α),
              pot α w (K₀ + α * n + α) ρ) := by ring
        _ ≤ 2 ^ (α * n) * (3 ^ α * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n), pot α w (K₀ + α * n) ρ) :=
            Nat.mul_le_mul_left _ hs
        _ = 3 ^ α * (2 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n), pot α w (K₀ + α * n) ρ) := by
            ring
        _ ≤ 3 ^ α * (3 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m K₀, pot α w K₀ ρ) :=
            Nat.mul_le_mul_left _ ih
        _ = 3 ^ (α * n) * 3 ^ α * ∑ ρ ∈ Bc (PS α) m K₀, pot α w K₀ ρ := by ring
  have hlow : (Bc (PS α) m (K₀ + α * n)).card * (2 * lo)
      ≤ ∑ ρ ∈ Bc (PS α) m (K₀ + α * n), pot α w (K₀ + α * n) ρ := by
    have := Finset.card_nsmul_le_sum (Bc (PS α) m (K₀ + α * n)) (pot α w (K₀ + α * n)) (2 * lo)
      (fun ρ hρ => (pot_bounds α m _ lo hi hα hm w (fun v h1 h2 => (hwT v h1 h2).2) ρ hρ).1)
    rwa [smul_eq_mul] at this
  have hup : ∑ ρ ∈ Bc (PS α) m K₀, pot α w K₀ ρ ≤ (Bc (PS α) m K₀).card * (3 * hi) := by
    have := Finset.sum_le_card_nsmul (Bc (PS α) m K₀) (pot α w K₀) (3 * hi)
      (fun ρ hρ => (pot_bounds α m _ lo hi hα hm w (fun v h1 h2 => (hwT v h1 h2).2) ρ hρ).2)
    rwa [smul_eq_mul] at this
  calc 2 * lo * 2 ^ (α * n) * (Bc (PS α) m (K₀ + α * n)).card
      = 2 ^ (α * n) * ((Bc (PS α) m (K₀ + α * n)).card * (2 * lo)) := by ring
    _ ≤ 2 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m (K₀ + α * n), pot α w (K₀ + α * n) ρ :=
        Nat.mul_le_mul_left _ hlow
    _ ≤ 3 ^ (α * n) * ∑ ρ ∈ Bc (PS α) m K₀, pot α w K₀ ρ := hΦ n
    _ ≤ 3 ^ (α * n) * ((Bc (PS α) m K₀).card * (3 * hi)) := Nat.mul_le_mul_left _ hup
    _ = 3 * hi * 3 ^ (α * n) * (Bc (PS α) m K₀).card := by ring

/-- **Stratum bound at rate `3/2`.**  For `α ≥ 4` the stratum `r ≡ 1 + 2^α (mod 2^(α+1))` of the
tree has at most `3 (845/864)^α (3/2)^k` members below `2^k`. -/
@[blueprint (title := "Stratum alpha >= 4 of the square tree: at most 3 (845/864)^alpha (3/2)^k members")]
theorem stratum_bound32 (α : ℕ) (hα : 4 ≤ α) (k : ℕ) :
    864 ^ α * 2 ^ k * (Bc (PS α) (2 * α) k).card ≤ 3 * 845 ^ α * 3 ^ k := by
  rcases Nat.lt_or_ge α k with hlt | hge
  swap
  · rw [stratum_empty α (2 * α) k hge (by omega)]
    simp
  rcases Nat.lt_or_ge (3 * α) k with hbig | hsmall
  swap
  · -- `α < k ≤ 3α`: count the free continuations
    obtain ⟨j, rfl⟩ : ∃ j, k = α + 1 + j := ⟨k - (α + 1), by omega⟩
    have hc := stratum_card_le α (2 * α) (α + 1 + j) (by omega) (by omega)
    rw [show α + 1 + j - (α + 1) = j by omega] at hc
    have hfib := fib_mul_le (j + 2)
    have hkey := key_gen 1728 2535 α j (by norm_num) (by omega)
    refine Nat.le_of_mul_le_mul_right (c := 8 ^ (j + 2)) ?_ (by positivity)
    calc 864 ^ α * 2 ^ (α + 1 + j) * (Bc (PS α) (2 * α) (α + 1 + j)).card * 8 ^ (j + 2)
        ≤ 864 ^ α * 2 ^ (α + 1 + j) * Nat.fib (j + 2) * 8 ^ (j + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 864 ^ α * 2 ^ (α + 1 + j) * (Nat.fib (j + 2) * 8 ^ (j + 2)) := by ring
      _ ≤ 864 ^ α * 2 ^ (α + 1 + j) * 13 ^ (j + 2) := Nat.mul_le_mul_left _ hfib
      _ = 338 * (1728 ^ α * 26 ^ j) := by
          rw [show (1728 : ℕ) = 864 * 2 by norm_num, show (26 : ℕ) = 2 * 13 by norm_num, mul_pow,
            mul_pow]
          ring
      _ ≤ 576 * (2535 ^ α * 24 ^ j) := Nat.mul_le_mul (by norm_num) hkey
      _ = 3 * 845 ^ α * 3 ^ (α + 1 + j) * 8 ^ (j + 2) := by
          rw [show (2535 : ℕ) = 845 * 3 by norm_num, show (24 : ℕ) = 3 * 8 by norm_num, mul_pow,
            mul_pow]
          ring
  · -- `k > 3α`: the potential
    obtain ⟨lo, hi, hlo, hR, H⟩ := tileOK_all α hα
    obtain ⟨r, n, hr, rfl⟩ : ∃ r n, r < α ∧ k = α + 1 + (α + r) + α * n := by
      refine ⟨(k - (2 * α + 1)) % α, (k - (2 * α + 1)) / α, Nat.mod_lt _ (by omega), ?_⟩
      have := Nat.mod_add_div (k - (2 * α + 1)) α
      omega
    have hpot := stratum_pot α (2 * α) lo hi (by omega) (by omega) (by omega) H
      (α + 1 + (α + r)) n (by omega)
    have hc := stratum_card_le α (2 * α) (α + 1 + (α + r)) (by omega) (by omega)
    rw [show α + 1 + (α + r) - (α + 1) = α + r by omega] at hc
    have hfib := fib_mul_le (α + r + 2)
    have hkey := key_gen 8640 10140 α (α + r) (by norm_num) (by omega)
    set X := (Bc (PS α) (2 * α) (α + 1 + (α + r) + α * n)).card
    set Y := (Bc (PS α) (2 * α) (α + 1 + (α + r))).card
    refine Nat.le_of_mul_le_mul_right (c := 2 * lo * 4 ^ α * 8 ^ (α + r + 2)) ?_ (by positivity)
    calc 864 ^ α * 2 ^ (α + 1 + (α + r) + α * n) * X * (2 * lo * 4 ^ α * 8 ^ (α + r + 2))
        = 864 ^ α * 2 ^ (α + 1 + (α + r)) * 4 ^ α * 8 ^ (α + r + 2) *
            (2 * lo * 2 ^ (α * n) * X) := by ring
      _ ≤ 864 ^ α * 2 ^ (α + 1 + (α + r)) * 4 ^ α * 8 ^ (α + r + 2) *
            (3 * hi * 3 ^ (α * n) * Y) := Nat.mul_le_mul_left _ hpot
      _ ≤ 864 ^ α * 2 ^ (α + 1 + (α + r)) * 4 ^ α * 8 ^ (α + r + 2) *
            (3 * hi * 3 ^ (α * n) * Nat.fib (α + r + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = 864 ^ α * 2 ^ (α + 1 + (α + r)) * (3 * 3 ^ (α * n)) *
            ((hi * 4 ^ α) * (Nat.fib (α + r + 2) * 8 ^ (α + r + 2))) := by ring
      _ ≤ 864 ^ α * 2 ^ (α + 1 + (α + r)) * (3 * 3 ^ (α * n)) *
            ((lo * 5 ^ α) * 13 ^ (α + r + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hR hfib)
      _ = 3 * 3 ^ (α * n) * lo * (338 * (8640 ^ α * 26 ^ (α + r))) := by
          rw [show (8640 : ℕ) = 864 * 5 * 2 by norm_num, show (26 : ℕ) = 2 * 13 by norm_num,
            mul_pow, mul_pow, mul_pow]
          ring
      _ ≤ 3 * 3 ^ (α * n) * lo * (384 * (10140 ^ α * 24 ^ (α + r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num) hkey)
      _ = 3 * 845 ^ α * 3 ^ (α + 1 + (α + r) + α * n) * (2 * lo * 4 ^ α * 8 ^ (α + r + 2)) := by
          rw [show (10140 : ℕ) = 845 * 3 * 4 by norm_num, show (24 : ℕ) = 3 * 8 by norm_num,
            mul_pow, mul_pow, mul_pow]
          ring

/-! ## The short strata `α = 2, 3`: a window certificate at rate `3/2` -/

/-- `class_bound` at a general rate `b/a`. -/
theorem class_bound_gen (a b m μ D C : ℕ) (P : ℕ → Prop) [DecidablePred P] (hm : 1 ≤ m)
    (hμ : ∀ u T, Free u → P (u % 2 ^ m) → (W m T u).card ≤ μ) (hrate : μ * a ^ m ≤ b ^ m)
    (hbase : ∀ k, k ≤ 2 * m → D * a ^ k * (Bc P m k).card ≤ C * b ^ k) (k : ℕ) :
    D * a ^ k * (Bc P m k).card ≤ C * b ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 2 * m
    · exact hbase k hk
    · obtain ⟨K, rfl⟩ : ∃ K, k = K + m := ⟨k - m, by omega⟩
      have hs := step m K μ P (by omega) hμ
      have ih' := ih K (by omega)
      calc D * a ^ (K + m) * (Bc P m (K + m)).card
          ≤ D * a ^ (K + m) * (μ * (Bc P m K).card) := Nat.mul_le_mul_left _ hs
        _ = (μ * a ^ m) * (D * a ^ K * (Bc P m K).card) := by ring
        _ ≤ b ^ m * (C * b ^ K) := Nat.mul_le_mul hrate ih'
        _ = C * b ^ (K + m) := by ring

/-- Low bits of the strata `2, 3`: `x ≡ 1 (mod 4)` and `x ≢ 1 (mod 16)`. -/
def PB4 (x : ℕ) : Prop := x % 4 = 1 ∧ x % 16 ≠ 1

instance : DecidablePred PB4 := fun x => inferInstanceAs (Decidable (x % 4 = 1 ∧ x % 16 ≠ 1))

/-- Certificate for the class `u ≡ 1 (mod 4)`, `u ≢ 1 (mod 16)` at window `10`: at most `57`
continuations, and `57 · 2^10 ≤ 3^10`. -/
def certB4 : Bool :=
  (List.range 1024).all fun u =>
    !(freeB u && u % 4 == 1 && u % 16 != 1) ||
      (List.range 1024).all fun T =>
        Nat.ble ((freeList 10).countP fun h => freeB ((T + u * h) % 2 ^ 10)) 57

theorem certB4_true : certB4 = true := by native_decide

theorem W10_le (u T : ℕ) (hf : Free u) (hP : PB4 (u % 2 ^ 10)) : (W 10 T u).card ≤ 57 := by
  rw [W_mod, W_card]
  have h := certB4_true
  simp only [certB4, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  have hu : u % 2 ^ 10 < 1024 := Nat.mod_lt _ (by norm_num)
  rcases h (u % 2 ^ 10) hu with h1 | h1
  · exfalso
    have hfb := (freeB_iff _).2 (hf.mod 10)
    obtain ⟨h4, h16⟩ := hP
    rw [hfb] at h1
    norm_num at h1 h4 h16
    omega
  · exact Nat.le_of_ble_eq_true (h1 (T % 2 ^ 10) (Nat.mod_lt _ (by norm_num)))

theorem classB4_bound (k : ℕ) : 2 ^ k * (Bc PB4 10 k).card ≤ 2 ^ 20 * 3 ^ k := by
  have hbase : ∀ k, k ≤ 2 * 10 → 1 * 2 ^ k * (Bc PB4 10 k).card ≤ 2 ^ 20 * 3 ^ k := by
    intro k hk
    have h1 := card_Bc_le PB4 10 k
    have h2 : (2 : ℕ) ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 1 * 2 ^ k * (Bc PB4 10 k).card ≤ 1 * 3 ^ k * 2 ^ 20 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1 h3) (h1.trans h2)
      _ = 2 ^ 20 * 3 ^ k := by ring
  have h := class_bound_gen 2 3 10 57 1 (2 ^ 20) PB4 (by norm_num) W10_le (by norm_num) hbase k
  rwa [one_mul] at h

/-! ## Assembly: the odd part of the tree at rate `3/2` -/

theorem Bodd_subset4 (k : ℕ) :
    Bodd k ⊆ ({1} ∪ Bc PB4 10 k) ∪
      ((Finset.range k).filter (4 ≤ ·)).biUnion fun α => Bc (PS α) (2 * α) k := by
  intro r hr
  simp only [Bodd, Finset.mem_filter] at hr
  obtain ⟨hB, hodd⟩ := hr
  have hB' := mem_B.1 hB
  have h4 : r % 4 = 1 := by
    have := hB'.2.1.mod_four_ne
    omega
  by_cases h16 : r % 16 = 1
  · by_cases h1 : r = 1
    · simp [h1]
    · obtain ⟨α, y, hy, hry⟩ := Nat.exists_eq_two_pow_mul_odd (n := r - 1) (by omega)
      obtain ⟨t, rfl⟩ := hy
      have hr' : r = (2 ^ α + 1) + 2 ^ (α + 1) * t := by
        have : r = 1 + 2 ^ α * (2 * t + 1) := by omega
        rw [this]; ring
      have hmod : r % 2 ^ (α + 1) = (2 ^ α + 1) % 2 ^ (α + 1) := by
        rw [hr', Nat.add_mul_mod_self_left]
      have h1lt : 1 < 2 ^ (α + 1) := Nat.one_lt_two_pow (by omega)
      have hα : 4 ≤ α := by
        by_contra hcon
        have hdvd : (2 : ℕ) ^ (α + 1) ∣ 16 := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
          exact pow_dvd_pow 2 (by omega)
        have e := Nat.mod_mod_of_dvd r hdvd
        rw [h16, Nat.mod_eq_of_lt h1lt] at e
        rcases Nat.eq_zero_or_pos α with rfl | hpos
        · norm_num at hmod e
          omega
        · have h2 : 2 ≤ 2 ^ α :=
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hpos
          have h3 : 2 ^ α + 1 < 2 ^ (α + 1) := by rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt h3] at hmod
          omega
      have h2 : 2 ≤ 2 ^ α :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ α + 1 < 2 ^ (α + 1) := by rw [pow_succ]; omega
      rw [Nat.mod_eq_of_lt h3] at hmod
      have hαk : α < k := by
        have hle : 2 ^ α + 1 ≤ r := by rw [hr']; exact Nat.le_add_right _ _
        have : (2 : ℕ) ^ α < 2 ^ k := by have := hB'.1; omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      rw [Finset.mem_union]
      right
      rw [Finset.mem_biUnion]
      refine ⟨α, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hαk, hα⟩
      · simp only [Bc, Finset.mem_filter]
        refine ⟨hB, ?_⟩
        unfold PS
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
        exact hmod
  · rw [Finset.mem_union]
    left
    rw [Finset.mem_union]
    right
    simp only [Bc, Finset.mem_filter]
    refine ⟨hB, ?_, ?_⟩
    · rw [show (2 : ℕ) ^ 10 = 4 * 256 by norm_num, Nat.mod_mul_right_mod]; exact h4
    · rw [show (2 : ℕ) ^ 10 = 16 * 64 by norm_num, Nat.mod_mul_right_mod]; exact h16

theorem geom32 (k : ℕ) :
    19 * (∑ α ∈ Finset.range k, 845 ^ α * 864 ^ (k - α)) + 864 * 845 ^ k ≤ 864 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ α ∈ Finset.range k, 845 ^ α * 864 ^ (k + 1 - α)
        = 864 * ∑ α ∈ Finset.range k, 845 ^ α * 864 ^ (k - α) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α hα
      rw [Finset.mem_range] at hα
      rw [show k + 1 - α = (k - α) + 1 by omega, pow_succ]
      ring
    rw [e, show k + 1 - k = 1 by omega, pow_one]
    have e2 : (864 : ℕ) ^ (k + 1 + 1) = 864 * 864 ^ (k + 1) := by ring
    have e3 : (845 : ℕ) ^ (k + 1) = 845 * 845 ^ k := by ring
    rw [e2, e3]
    omega

/-- **The odd part of the tree grows at most like `(3/2)^k`.** -/
@[blueprint (title := "Odd r < 2^k with r and r^2 mod 2^(k+1) both 11-free: at most (2^20 + 138) (3/2)^k")]
theorem Bodd_card_le32 (k : ℕ) : 2 ^ k * (Bodd k).card ≤ (2 ^ 20 + 138) * 3 ^ k := by
  set S := (Finset.range k).filter (4 ≤ ·) with hS
  have hsub : (Bodd k).card ≤
      (({1} ∪ Bc PB4 10 k) ∪ S.biUnion fun α => Bc (PS α) (2 * α) k).card :=
    Finset.card_le_card (Bodd_subset4 k)
  have hu := Finset.card_union_le ({1} ∪ Bc PB4 10 k) (S.biUnion fun α => Bc (PS α) (2 * α) k)
  have hu2 := Finset.card_union_le ({1} : Finset ℕ) (Bc PB4 10 k)
  have hbi := Finset.card_biUnion_le (s := S) (t := fun α => Bc (PS α) (2 * α) k)
  have hB := classB4_bound k
  have hsum : 19 * (2 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card) ≤ 2592 * 3 ^ k := by
    refine Nat.le_of_mul_le_mul_left (c := 864 ^ k) ?_ (by positivity)
    calc 864 ^ k * (19 * (2 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card))
        = 19 * ∑ α ∈ S, 864 ^ k * 2 ^ k * (Bc (PS α) (2 * α) k).card := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
      _ ≤ 19 * ∑ α ∈ S, 3 * 3 ^ k * (845 ^ α * 864 ^ (k - α)) := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)
          intro α hα
          rw [hS, Finset.mem_filter, Finset.mem_range] at hα
          have h := stratum_bound32 α hα.2 k
          have e : 864 ^ k = 864 ^ (k - α) * 864 ^ α := by
            rw [← pow_add]; congr 1; omega
          calc 864 ^ k * 2 ^ k * (Bc (PS α) (2 * α) k).card
              = 864 ^ (k - α) * (864 ^ α * 2 ^ k * (Bc (PS α) (2 * α) k).card) := by rw [e]; ring
            _ ≤ 864 ^ (k - α) * (3 * 845 ^ α * 3 ^ k) := Nat.mul_le_mul_left _ h
            _ = 3 * 3 ^ k * (845 ^ α * 864 ^ (k - α)) := by ring
      _ ≤ 19 * ∑ α ∈ Finset.range k, 3 * 3 ^ k * (845 ^ α * 864 ^ (k - α)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = 3 * 3 ^ k * (19 * ∑ α ∈ Finset.range k, 845 ^ α * 864 ^ (k - α)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 3 * 3 ^ k * 864 ^ (k + 1) := Nat.mul_le_mul_left _ (by have := geom32 k; omega)
      _ = 864 ^ k * (2592 * 3 ^ k) := by ring
  have h1 : (Bodd k).card ≤ 1 + (Bc PB4 10 k).card + ∑ α ∈ S, (Bc (PS α) (2 * α) k).card := by
    rw [Finset.card_singleton] at hu2
    omega
  have h23 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : 2 ^ k * (Bodd k).card
      ≤ 2 ^ k + 2 ^ k * (Bc PB4 10 k).card + 2 ^ k * ∑ α ∈ S, (Bc (PS α) (2 * α) k).card := by
    calc 2 ^ k * (Bodd k).card
        ≤ 2 ^ k * (1 + (Bc PB4 10 k).card + ∑ α ∈ S, (Bc (PS α) (2 * α) k).card) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  norm_num at hB ⊢
  omega

/-! ## All residues, modulus `2^k` -/

/-- Residues `r < 2^k` with `r` and `r² mod 2^k` both free (this is `CubeBlock.jointRes`). -/
def J (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r => Free r ∧ Free (r * r % 2 ^ k)

theorem mem_J {k r : ℕ} : r ∈ J k ↔ r < 2 ^ k ∧ Free r ∧ Free (r * r % 2 ^ k) := by
  simp [J]

/-- **Even residues halve, odd residues truncate.** -/
theorem J_card_rec (k : ℕ) : (J (k + 2)).card ≤ 2 * (J k).card + 2 * (Bodd (k + 1)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := J (k + 2)) (fun x => x % 2 = 0)
  have hpos : 0 < 2 ^ k := by positivity
  have hE : ((J (k + 2)).filter (fun x => x % 2 = 0)).card ≤ 2 * (J k).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun r => r / 2 % 2 ^ k) ?_ 2 ?_
    · intro r hr
      rw [Finset.mem_filter, mem_J] at hr
      obtain ⟨⟨hlt, hf, hs⟩, hev⟩ := hr
      rw [mem_J]
      have hf2 : Free (r / 2) := by simpa using hf.div 1
      refine ⟨Nat.mod_lt _ hpos, hf2.mod k, ?_⟩
      have hr2 : r = 2 * (r / 2) := by omega
      have e1 : r * r % 2 ^ (k + 2) = 4 * (r / 2 * (r / 2) % 2 ^ k) := by
        rw [show (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k by ring, ← Nat.mul_mod_mul_left]
        congr 1
        nth_rewrite 1 [hr2]
        nth_rewrite 2 [hr2]
        ring
      rw [e1] at hs
      have hs2 := hs.div 2
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_div_cancel_left _ (by norm_num)] at hs2
      rw [Nat.mul_mod] at hs2
      exact hs2
    · intro a _
      refine le_trans (Finset.card_le_card_of_injOn (fun r => r / 2 / 2 ^ k) (t := Finset.range 2)
        ?_ ?_) (by simp)
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_J] at hr
        rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hpos]
        have := hr.1.1.1
        rw [show (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k by ring] at this
        omega
      · intro r hr r' hr' heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hr hr'
        have a1 := Nat.mod_add_div (r / 2) (2 ^ k)
        have a2 := Nat.mod_add_div (r' / 2) (2 ^ k)
        have b1 := hr.1.2
        have b2 := hr'.1.2
        have c1 := hr.2
        have c2 := hr'.2
        simp only at heq c1 c2
        rw [c1, heq] at a1
        rw [c2] at a2
        omega
  have hO : ((J (k + 2)).filter (fun x => ¬ x % 2 = 0)).card ≤ 2 * (Bodd (k + 1)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun r => r % 2 ^ (k + 1)) ?_ 2 ?_
    · intro r hr
      rw [Finset.mem_filter, mem_J] at hr
      obtain ⟨⟨hlt, hf, hs⟩, hodd⟩ := hr
      simp only [Bodd, Finset.mem_filter, mem_B]
      refine ⟨⟨Nat.mod_lt _ (by positivity), hf.mod _, ?_⟩, ?_⟩
      · rw [sq_mod_lift r (k + 1) (by omega), sq]; exact hs
      · rw [mod_two_of_mod_pow _ _ (by omega)]; omega
    · intro a _
      refine le_trans (Finset.card_le_card_of_injOn (fun r => r / 2 ^ (k + 1))
        (t := Finset.range 2) ?_ ?_) (by simp)
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_J] at hr
        rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity)]
        have := hr.1.1.1
        rw [show (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) by ring] at this
        omega
      · intro r hr r' hr' heq
        rw [Finset.mem_coe, Finset.mem_filter] at hr hr'
        have a1 := Nat.mod_add_div r (2 ^ (k + 1))
        have a2 := Nat.mod_add_div r' (2 ^ (k + 1))
        have c1 := hr.2
        have c2 := hr'.2
        simp only at heq c1 c2
        rw [c1, heq] at a1
        rw [c2] at a2
        omega
  omega

/-- **Transfer.**  A bound `C (3/2)^k` for the odd part of the tree gives `12 C (3/2)^k` for all
residues with `r` and `r² mod 2^k` free: `9 - 2 · 4 = 1`. -/
@[blueprint (title := "Odd tree bound C (3/2)^k gives 12 C (3/2)^k for all residues")]
theorem J_card_le_of_odd (C : ℕ) (hC : 1 ≤ C) (hodd : ∀ k, 2 ^ k * (Bodd k).card ≤ C * 3 ^ k)
    (k : ℕ) : 2 ^ k * (J k).card ≤ 12 * C * 3 ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have : (J 0).card ≤ 1 := by
      calc (J 0).card ≤ (Finset.range (2 ^ 0)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    simp only [pow_zero, one_mul, mul_one]
    omega
  | one =>
    have : (J 1).card ≤ 2 := by
      calc (J 1).card ≤ (Finset.range (2 ^ 1)).card := Finset.card_filter_le _ _
        _ = 2 := by simp
    simp only [pow_one]
    omega
  | more k ih1 _ =>
    have hrec := J_card_rec k
    have ho := hodd (k + 1)
    calc 2 ^ (k + 2) * (J (k + 2)).card
        ≤ 2 ^ (k + 2) * (2 * (J k).card + 2 * (Bodd (k + 1)).card) := Nat.mul_le_mul_left _ hrec
      _ = 8 * (2 ^ k * (J k).card) + 4 * (2 ^ (k + 1) * (Bodd (k + 1)).card) := by ring
      _ ≤ 8 * (12 * C * 3 ^ k) + 4 * (C * 3 ^ (k + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ho)
      _ = 12 * C * 3 ^ (k + 2) := by ring

/-- **The joint square rate is at most `3/2`.** -/
@[blueprint (title := "r < 2^k with r and r^2 mod 2^k both 11-free: at most 12 (2^20 + 138) (3/2)^k")]
theorem J_card_le (k : ℕ) : 2 ^ k * (J k).card ≤ 12 * (2 ^ 20 + 138) * 3 ^ k :=
  J_card_le_of_odd _ (by norm_num) Bodd_card_le32 k

end NormalNumbers.BorelClass.SquareRate
