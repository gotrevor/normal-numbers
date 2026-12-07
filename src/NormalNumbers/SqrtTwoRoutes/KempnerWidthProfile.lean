/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DyadicLevels
import NormalNumbers.SqrtTwoRoutes.TrioLanguageWords

/-!
# Recurrent-word profiles of multiples of the Kempner number

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").

* **`exact_dictionary`**: for `m < 2^b` and `k > 0`, the `k`-bit words recurring in `m K` are
  exactly a computable finite dictionary of padded factors of `m` (bridging
  `DyadicLevels.recurs_iff_kempner` to the numeric `RecK`).
* **`uniform_cap`**: one irrational real `K` (**`irrational_K`**) caps every `m < 2^b` at
  `k + b` recurrent `k`-bit words, for all `k ≥ 1` at once.
* **`four_bit_winners`**: on the E14 menu only `93` and `121` reach eleven recurrent four-bit
  words in `m K`; **`attains`**: both have exactly `k + 7` recurrent `k`-bit words for every
  `k ≥ 4`.
These concern recurring words on `K`; finite occurrences are controlled per width elsewhere
(`sparse_cap`).
-/

namespace NormalNumbers.SqrtTwoRoutes.KempnerWidthProfile

open NormalNumbers DyadicLevels RecurrentComplexity TriplePin

private theorem digit_dg (x : ℝ) (n : ℕ) : digit x (n+1) = dg x n := by
  have h := dg_eq x n
  have h' := dg_le x n
  unfold Adder.rdigit at h
  unfold digit
  rw [mul_comm _ x]
  omega

def bits (k w j : ℕ) : Bool := w.testBit (k-1-j)

private theorem bit_at (x : ℝ) {k j : ℕ} (hj : j < k) (n : ℕ) :
    digit x (n+1+j) = if bits k (qk x k n) j then 1 else 0 := by
  apply digit_eq_of_div
  rw [show n+1+j=n+j+1 by omega,digit_dg]
  have h := TrioLanguageWords.bit_qk x hj n
  rw [Nat.shiftRight_eq_div_pow] at h
  exact_mod_cast h.symm

private theorem same_bit {a b : Bool}
    (h : (if a then (1:ℤ) else 0) = if b then 1 else 0) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem bits_inj {k u v : ℕ} (hu : u<2^k) (hv : v<2^k)
    (he : ∀ j<k, bits k u j = bits k v j) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<k
  · simpa [bits,show k-1-(k-1-i)=i by omega] using he (k-1-i) (by omega)
  · have h : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hu.trans_le h),Nat.testBit_lt_two_pow (hv.trans_le h)]

private theorem rec_iff {x : ℝ} {k w : ℕ} (hw : w<2^k) :
    RecK x k w ↔ Recurs x (bits k w) k := by
  constructor
  · intro h M
    obtain ⟨n,hn,e⟩ := h M
    refine ⟨n+1,by omega,fun j hj => ?_⟩
    simpa [e] using bit_at x hj n
  · intro h M
    obtain ⟨n,hn,e⟩ := h (M+1)
    refine ⟨n-1,by omega,bits_inj (qk_lt _ _ _) hw ?_⟩
    intro j hj
    have hb := bit_at x hj (n-1)
    rw [show n-1+1=n by omega] at hb
    exact same_bit (hb.symm.trans (e j hj))

/-- The finite list of padded word starts, in bit coordinates descending from the top. -/
def agrees (m k w e : ℕ) : Bool :=
  (List.range k).all fun j => bits k w j == bitZ m ((e:ℤ)-j)

def dictionary (m b k : ℕ) : Finset ℕ :=
  (Finset.range (2^k)).filter fun w => (List.range (b+k)).any (agrees m k w)

private theorem agrees_spec {m k w e : ℕ} : agrees m k w e = true ↔
    ∀ j<k, bits k w j = bitZ m ((e:ℤ)-j) := by
  simp [agrees]

private theorem compressed {m b k w : ℕ} (hm : m<2^b) (hk : 0<k) :
    Factor m (bits k w) k ↔ ∃ e<b+k, agrees m k w e = true := by
  constructor
  · rintro ⟨e,h⟩
    by_cases he : 0 ≤ e ∧ e < (b+k:ℕ)
    · refine ⟨e.toNat,by omega,agrees_spec.mpr ?_⟩
      simpa [Int.toNat_of_nonneg he.1] using h
    · refine ⟨b+k-1,by omega,agrees_spec.mpr ?_⟩
      intro j hj
      rw [h j hj,bitZ_false_of_le hm (show (b:ℤ) ≤ ((b+k-1:ℕ):ℤ)-j by omega)]
      by_cases hn : e<0
      · unfold bitZ
        rw [if_neg (by omega)]
      · exact bitZ_false_of_le hm (by omega)
  · rintro ⟨e,_,h⟩
    exact ⟨e,agrees_spec.mp h⟩

/-- A computable exact dictionary for every multiplier of the same real K and every width. -/
theorem exact_dictionary {m b k : ℕ} (hm : m<2^b) (hk : 0<k) :
    recK ((m:ℝ)*K) k = dictionary m b k := by
  ext w
  simp only [dictionary,mem_recK,Finset.mem_filter,Finset.mem_range,List.any_eq_true,
    List.mem_range]
  apply and_congr_right
  intro hw
  exact (rec_iff hw).trans ((recurs_iff_kempner _ _ _).trans (compressed hm hk))

theorem uniform_cap {m b k : ℕ} (hm : m<2^b) (hk : 0<k) :
    (recK ((m:ℝ)*K) k).card ≤ k+b := by
  classical
  rw [exact_dictionary hm hk]
  have h (w) (hw : w ∈ dictionary m b k) : ∃ e ∈ Finset.range (b+k), agrees m k w e = true := by
    exact (List.any_eq_true.mp (Finset.mem_filter.mp hw).2).imp fun e he =>
      ⟨Finset.mem_range.mpr (List.mem_range.mp he.1),he.2⟩
  choose! off hoff hag using h
  have inj : Set.InjOn off (dictionary m b k) := by
    intro u hu v hv he
    apply bits_inj (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
    intro j hj
    rw [agrees_spec.mp (hag u hu) j hj,agrees_spec.mp (hag v hv) j hj,he]
  simpa [Nat.add_comm] using Finset.card_le_card_of_injOn off hoff inj

/-- An isolated 1 followed by arbitrarily many zeros contradicts every rational period. -/
theorem irrational_K : Irrational K := by
  by_contra h
  obtain ⟨s,p,hp,per⟩ := PeriodicSound.digit_period_of_rational h
  let W : ℕ → Bool := fun j => decide (j=0)
  have fac : Factor 1 W (p+1) := by
    refine ⟨0,fun j _ => ?_⟩
    by_cases hj : j=0
    · simp [W,hj,bitZ]
    · simp [W,hj,bitZ]
  have hrecur := (recurs_iff_kempner 1 (p+1) W).mpr fac
  rw [Nat.cast_one,one_mul] at hrecur
  obtain ⟨n,hn,e⟩ := hrecur (s+1)
  have e₀ := e 0 (by omega)
  have eₚ := e p (by omega)
  simp [W] at e₀
  simp [W,hp.ne'] at eₚ
  have hper := per (n-1-s)
  rw [show n-1-s+s=n-1 by omega] at hper
  have d₀ := digit_dg K (n-1)
  have dₚ := digit_dg K (n-1+p)
  rw [show n-1+1=n by omega] at d₀
  rw [show n-1+p+1=n+p by omega] at dₚ
  omega

def menu : List ℕ := [1,3,5,43,53,61,69,75,93,103,113,117,121,125]
theorem four_bit_winners :
    menu.filter (fun m => decide (11 ≤ (dictionary m 7 4).card)) = [93,121] := by
  decide +kernel

/-- On K itself, both multipliers attain the cap at all larger widths. -/
theorem attains {m k : ℕ} (hm : m=93 ∨ m=121) (hk : 4≤k) :
    (recK ((m:ℝ)*K) k).card = k+7 := by
  have hp : 0 < m := by omega
  have hs : m < 2^7 := by rcases hm with rfl|rfl <;> decide
  have base : (recK ((m:ℝ)*K) 4).card = 11 := by
    rw [exact_dictionary hs (by decide)]
    rcases hm with rfl|rfl <;> decide +kernel
  have up := uniform_cap hs (by omega : 0<k)
  have grow := card_add (irrational_K.natCast_mul hp.ne') (by decide : 2≤4) (k-4)
  rw [base, show 4+(k-4)=k by omega] at grow
  omega

end NormalNumbers.SqrtTwoRoutes.KempnerWidthProfile
