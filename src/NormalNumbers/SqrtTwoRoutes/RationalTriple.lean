/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# No rational number meets the optimal E7 triple

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E7).

`triple_no_rational`: no rational `x` is eventually `11`-free with `x²`, `x² − 2x` eventually
`00`-free and `x² + 6x` eventually `11`-free.  With `FamilyFloor.tripleRigid_irrational_iff_E5`
this makes `TripleRigid` equivalent to the E5 endpoint on all reals (`tripleRigid_iff_E5`).

Proof, splitting on `TriplePin.triple_pin`:
* a dyadic `x` has `x²` dyadic, whose digits end in zeros (`not_avoids00_of_dyadic`);
* a late disagreement forces a period-2 tail, so `x = K / (3·2^n)`; for `3 ∤ K`,
  `fract (4^n x²) = r/9` with `r ∈ {1, 4, 7}`, whose period-6 expansion has `00`;
* no late disagreement gives the link, hence `(x + 1)²` dyadic (the `triple_family` argument with
  "non-dyadic" in place of "irrational"), and a rational with dyadic square is dyadic.
-/

namespace NormalNumbers.SqrtTwoRoutes.RationalTriple

open NormalNumbers MultiImageRigidity TriplePin FamilyFloor

/-- `y` is a dyadic rational. -/
def IsDyadic (y : ℝ) : Prop := ∃ (m : ℤ) (k : ℕ), y = m / 2 ^ k

/-- Complement digits without irrationality: it suffices that `w` is not dyadic. -/
theorem digitOf_one_sub_of_not_dyadic {w : ℝ} (hw : ¬ IsDyadic w) (h0 : 0 < w) (h1 : w < 1)
    (i : ℕ) : digitOf 2 (1 - w) i = 1 - digitOf 2 w i := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  set y : ℝ := w * (2 : ℝ) ^ (i + 1) with hy
  set f : ℤ := ⌊y⌋ with hf
  have hy0 : 0 ≤ y := by positivity
  have hylt : y < (2 : ℝ) ^ (i + 1) := by
    rw [hy]; have : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    nlinarith
  have hne : y ≠ (f : ℝ) := by
    intro h
    apply hw
    refine ⟨f, i + 1, ?_⟩
    rw [← h, hy]
    field_simp
  have hfle : (f : ℝ) ≤ y := Int.floor_le y
  have hflt : (f : ℝ) < y := lt_of_le_of_ne hfle (Ne.symm hne)
  have hyf : y < f + 1 := Int.lt_floor_add_one y
  have hf0 : 0 ≤ f := Int.floor_nonneg.2 hy0
  have hfN : f < 2 ^ (i + 1) := by
    have : (f : ℝ) < (2 : ℝ) ^ (i + 1) := lt_of_le_of_lt hfle hylt
    exact_mod_cast this
  have key : ⌊(1 - w) * (2 : ℝ) ^ (i + 1)⌋ = 2 ^ (i + 1) - 1 - f := by
    rw [Int.floor_eq_iff]
    push_cast
    have e : (1 - w) * (2 : ℝ) ^ (i + 1) = 2 ^ (i + 1) - y := by rw [hy]; ring
    rw [e]
    constructor <;> linarith
  rw [key]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f = n := ⟨f.toNat, (Int.toNat_of_nonneg hf0).symm⟩
  have hn2 : n < 2 ^ (i + 1) := by exact_mod_cast (hn ▸ hfN)
  rw [hn]
  have hpow : ((2 : ℤ) ^ (i + 1)) = ((2 ^ (i + 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [hpow, show ((2 ^ (i + 1) : ℕ) : ℤ) - 1 - (n : ℤ) = ((2 ^ (i + 1) - 1 - n : ℕ) : ℤ) by
    push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + n ≤ 2 ^ (i + 1))]; ring]
  rw [Int.toNat_natCast, Int.toNat_natCast]
  have hev : 2 ^ (i + 1) % 2 = 0 := by
    rw [pow_succ]; exact Nat.mul_mod_left _ _
  omega

theorem dg_zero (i : ℕ) : dg 0 i = 0 := by simp [dg, digitOf]

/-- A dyadic rational does not eventually avoid `00`: its digits end in zeros. -/
theorem not_avoids00_of_dyadic {y : ℝ} (hy : IsDyadic y) : ¬ Avoids00 y := by
  obtain ⟨m, k, rfl⟩ := hy
  rintro ⟨M, hM⟩
  apply hM (M + k) (by omega)
  rw [occursAt_pair_iff]
  have e : ∀ i, k ≤ i → dg ((m : ℝ) / 2 ^ k) i = 0 := fun i hi => by
    have := dg_add_dyadic 0 m hi
    rwa [zero_add, dg_zero] at this
  exact ⟨e _ (by omega), e _ (by omega)⟩

theorem isDyadic_sq {x : ℝ} (hx : IsDyadic x) : IsDyadic (x ^ 2) := by
  obtain ⟨m, k, rfl⟩ := hx
  exact ⟨m ^ 2, 2 * k, by push_cast; rw [div_pow, ← pow_mul, mul_comm k 2]⟩

/-- A rational whose square is dyadic is dyadic. -/
theorem rat_dyadic_of_sq {q : ℚ} {N : ℤ} {k : ℕ} (h : q * q = N / 2 ^ k) :
    ∃ (m : ℤ) (j : ℕ), q = m / 2 ^ j := by
  have hd : ((q * q).den : ℤ) ∣ 2 ^ k := by
    rw [h, show ((N : ℚ) / 2 ^ k) = Rat.divInt N (2 ^ k) by
      rw [Rat.divInt_eq_div]; push_cast; rfl]
    exact Rat.den_dvd N (2 ^ k)
  rw [Rat.mul_self_den] at hd
  have hd' : q.den ∣ 2 ^ k := by
    have h2 : q.den * q.den ∣ 2 ^ k := by exact_mod_cast hd
    exact (Dvd.intro _ rfl).trans h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd'
  refine ⟨q.num, j, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q]
  rw [hj]
  push_cast
  rfl

/-- Digits of `r/9` have period 6. -/
theorem dg_ninth_periodic (r : ℤ) (i : ℕ) : dg ((r : ℝ) / 9) (i + 6) = dg ((r : ℝ) / 9) i := by
  rw [← dg_two_pow_mul]
  unfold dg
  rw [show (2 : ℝ) ^ 6 * (r / 9) = r / 9 + ((7 * r : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

theorem dg_ninth_periodic' (r : ℤ) (i j : ℕ) :
    dg ((r : ℝ) / 9) (i + 6 * j) = dg ((r : ℝ) / 9) i := by
  induction j with
  | zero => simp
  | succ j ih => rw [show i + 6 * (j + 1) = i + 6 * j + 6 by ring, dg_ninth_periodic, ih]

/-- Concrete digits: `1/9 = .000111…`, `4/9 = .011100…`, `7/9 = .110001…`. -/
theorem dg_ninth_concrete (a b : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : ⌊q * 2 ^ (a + 1)⌋ = 0 ∨ ⌊q * 2 ^ (a + 1)⌋ % 2 = 0)
    (hb : ⌊q * 2 ^ (b + 1)⌋ % 2 = 0) : dg q a = 0 ∧ dg q b = 0 := by
  have hf : Int.fract q = q := Int.fract_eq_self.2 ⟨hq0, hq1⟩
  unfold dg digitOf
  rw [hf]
  simp only [Nat.cast_ofNat]
  have hna : 0 ≤ ⌊q * 2 ^ (a + 1)⌋ := Int.floor_nonneg.2 (by positivity)
  have hnb : 0 ≤ ⌊q * 2 ^ (b + 1)⌋ := Int.floor_nonneg.2 (by positivity)
  constructor
  · rcases ha with h | h
    · rw [h]; rfl
    · omega
  · omega

theorem ninth_has_00 (r : ℤ) (hr : r = 1 ∨ r = 4 ∨ r = 7) :
    ∃ o, dg ((r : ℝ) / 9) o = 0 ∧ dg ((r : ℝ) / 9) (o + 1) = 0 := by
  rcases hr with rfl | rfl | rfl
  · refine ⟨0, dg_ninth_concrete 0 1 _ (by norm_num) (by norm_num) (Or.inl ?_) ?_⟩
    · rw [Int.floor_eq_iff]; norm_num
    · rw [show ⌊((1 : ℤ) : ℝ) / 9 * 2 ^ (1 + 1)⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]; rfl
  · refine ⟨4, dg_ninth_concrete 4 5 _ (by norm_num) (by norm_num) (Or.inr ?_) ?_⟩
    · rw [show ⌊((4 : ℤ) : ℝ) / 9 * 2 ^ (4 + 1)⌋ = 14 by rw [Int.floor_eq_iff]; norm_num]; rfl
    · rw [show ⌊((4 : ℤ) : ℝ) / 9 * 2 ^ (5 + 1)⌋ = 28 by rw [Int.floor_eq_iff]; norm_num]; rfl
  · refine ⟨2, dg_ninth_concrete 2 3 _ (by norm_num) (by norm_num) (Or.inr ?_) ?_⟩
    · rw [show ⌊((7 : ℤ) : ℝ) / 9 * 2 ^ (2 + 1)⌋ = 6 by rw [Int.floor_eq_iff]; norm_num]; rfl
    · rw [show ⌊((7 : ℤ) : ℝ) / 9 * 2 ^ (3 + 1)⌋ = 12 by rw [Int.floor_eq_iff]; norm_num]; rfl

/-- A period-2 binary tail from `n` makes `x = K / (3·2^n)`. -/
theorem third_of_period_two {x : ℝ} {n : ℕ} (hno : ∀ j, n ≤ j → dg x (j + 2) = dg x j) :
    ∃ K : ℤ, x = K / (3 * 2 ^ n) := by
  have hf0 := Int.fract_nonneg x
  obtain ⟨m, hm⟩ := CofiniteLink.dyadic_of_tail_eq (Int.fract_nonneg (Int.fract x * 2 ^ 2)) hf0
    (M := n) fun i hi => by
      rw [CofiniteLink.digitOf_fract_shift hf0 2 i, show 2 + i = i + 2 by ring]
      exact hno i hi
  have h4 : Int.fract (Int.fract x * 2 ^ 2) = 4 * Int.fract x - ⌊Int.fract x * 2 ^ 2⌋ := by
    rw [Int.fract]; ring
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  refine ⟨m + ⌊Int.fract x * 2 ^ 2⌋ * 2 ^ n + 3 * 2 ^ n * ⌊x⌋, ?_⟩
  have hpos : (0 : ℝ) < 3 * 2 ^ n := by positivity
  rw [eq_div_iff hpos.ne']
  rw [h4] at hm
  push_cast
  linear_combination hm - 3 * 2 ^ n * hfx

/-- **No rational meets the optimal triple.** -/
theorem triple_no_rational (r : ℚ) (h1 : Avoids11 (r : ℝ)) (h2 : Avoids00 ((r : ℝ) ^ 2))
    (h3 : Avoids00 ((r : ℝ) ^ 2 - 2 * (r : ℝ))) (h4 : Avoids11 ((r : ℝ) ^ 2 + 6 * (r : ℝ))) :
    False := by
  set x : ℝ := (r : ℝ) with hxr
  have hnd : ¬ IsDyadic x := fun hd => not_avoids00_of_dyadic (isDyadic_sq hd) h2
  obtain ⟨M, hM⟩ := triple_pin x h1 h2 h3 h4
  by_cases hd : ∃ k0, M ≤ k0 ∧ dg (x ^ 2 - 2 * x) k0 ≠ 1 - dg x (k0 + 2)
  · -- a late disagreement: period-2 tail, so `x = K/(3·2^n)`
    obtain ⟨k0, hk0, hne⟩ := hd
    have hper : ∀ j, k0 + 3 ≤ j → dg x (j + 2) = dg x j := by
      intro j hj
      rcases hM k0 hk0 hne with h | h
      · rw [h j hj, h (j + 2) (by omega)]
      · have a := h j hj
        have b : dg x (j + 1) + dg x (j + 2) = 1 := h (j + 1) (by omega)
        omega
    obtain ⟨K, hK⟩ := third_of_period_two hper
    set n := k0 + 3
    by_cases h3K : (3 : ℤ) ∣ K
    · obtain ⟨K', rfl⟩ := h3K
      exact hnd ⟨K', n, by rw [hK]; push_cast; field_simp⟩
    · have hr : K ^ 2 % 9 = 1 ∨ K ^ 2 % 9 = 4 ∨ K ^ 2 % 9 = 7 := by
        have h9 : K % 9 = 1 ∨ K % 9 = 2 ∨ K % 9 = 4 ∨ K % 9 = 5 ∨ K % 9 = 7 ∨ K % 9 = 8 := by
          omega
        rcases h9 with h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
      obtain ⟨o, ho0, ho1⟩ := ninth_has_00 (K ^ 2 % 9) hr
      have e := Int.emod_add_mul_ediv (K ^ 2) 9
      have e' : (K : ℝ) ^ 2 = 9 * ((K ^ 2 / 9 : ℤ) : ℝ) + ((K ^ 2 % 9 : ℤ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) e
        push_cast at this
        linarith
      have hsq : ∀ i, dg (x ^ 2) (i + 2 * n) = dg (((K ^ 2 % 9 : ℤ) : ℝ) / 9) i := by
        intro i
        rw [← dg_two_pow_mul]
        have h29 : (2 : ℝ) ^ (2 * n) * x ^ 2
            = ((K ^ 2 % 9 : ℤ) : ℝ) / 9 + ((K ^ 2 / 9 : ℤ) : ℝ) := by
          rw [hK, div_pow, mul_pow, pow_mul]
          field_simp
          rw [e', ← pow_mul, ← pow_mul]
          ring
        unfold dg
        rw [h29, Int.fract_add_intCast]
      obtain ⟨M2, hM2⟩ := h2
      apply hM2 (o + 6 * M2 + 2 * n) (by omega)
      rw [occursAt_pair_iff, hsq, show o + 6 * M2 + 2 * n + 1 = (o + 1) + 6 * M2 + 2 * n by ring,
        hsq, dg_ninth_periodic', dg_ninth_periodic']
      exact ⟨ho0, ho1⟩
  · -- no late disagreement: the link, so `(x + 1)²` is dyadic, so `x` is dyadic
    push Not at hd
    set t := Int.fract (Int.fract x * 2 ^ 2) with ht
    have h4t : t = 4 * Int.fract x - ⌊Int.fract x * 2 ^ 2⌋ := by rw [ht, Int.fract]; ring
    have hfx : Int.fract x = x - ⌊x⌋ := rfl
    have htnd : ¬ IsDyadic t := by
      rintro ⟨m, j, hmj⟩
      apply hnd
      refine ⟨m + (⌊Int.fract x * 2 ^ 2⌋ + 4 * ⌊x⌋) * 2 ^ j, j + 2, ?_⟩
      have hpos : (0 : ℝ) < 2 ^ j := by positivity
      rw [eq_div_iff (by positivity)]
      push_cast
      have : t * 2 ^ j = m := by rw [hmj]; field_simp
      rw [pow_add]
      linear_combination this - 2 ^ j * h4t - 4 * 2 ^ j * hfx
    have ht0 : 0 < t := by
      rcases (Int.fract_nonneg (Int.fract x * 2 ^ 2)).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨0, 0, by rw [ht, ← h]; simp⟩ htnd
    have ht1 : t < 1 := Int.fract_lt_one _
    have hw0 : 0 ≤ 1 - t := by linarith
    obtain ⟨N, hN⟩ := CofiniteLink.dyadic_of_tail_eq (Int.fract_nonneg (x ^ 2 - 2 * x)) hw0
      (M := M) fun i hi => by
        rw [digitOf_one_sub_of_not_dyadic htnd ht0 ht1, ht,
          CofiniteLink.digitOf_fract_shift (Int.fract_nonneg x) 2 i, show 2 + i = i + 2 by ring]
        exact hd i hi
    have hpos : (0 : ℝ) < 2 ^ M := by positivity
    have hfu : Int.fract (x ^ 2 - 2 * x) = x ^ 2 - 2 * x - ⌊x ^ 2 - 2 * x⌋ := rfl
    set G : ℤ := N + (⌊x ^ 2 - 2 * x⌋ + 4 * ⌊x⌋ + ⌊Int.fract x * 2 ^ 2⌋) * 2 ^ M
    have hfam0 : (x + 1) * (x + 1) * 2 ^ M = ((2 * 2 ^ M + G : ℤ) : ℝ) := by
      simp only [G]
      push_cast
      linear_combination hN - 2 ^ M * hfu - 2 ^ M * h4t - 4 * 2 ^ M * hfx
    have hfam : ((r : ℝ) + 1) * ((r : ℝ) + 1) * 2 ^ M = ((2 * 2 ^ M + G : ℤ) : ℝ) := by
      rw [hxr] at hfam0; exact hfam0
    have hq : (r + 1) * (r + 1) = ((2 * 2 ^ M + G : ℤ) : ℚ) / 2 ^ M := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast hfam
    obtain ⟨m, j, hmj⟩ := rat_dyadic_of_sq hq
    apply hnd
    refine ⟨m - 2 ^ j, j, ?_⟩
    have := congrArg (fun q : ℚ => (q : ℝ)) hmj
    push_cast at this
    rw [hxr, eq_div_iff (by positivity)]
    rw [eq_div_iff (by positivity)] at this
    push_cast
    linarith

/-- **`TripleRigid` is exactly the E5 endpoint** (on all reals). -/
theorem tripleRigid_iff_E5 :
    TripleRigid ↔ ¬ IntermittentLink.IntermittentSibling (fun _ => False) := by
  constructor
  · exact tripleRigid_E5
  · intro h x h1 h2 h3 h4
    by_cases hx : Irrational x
    · exact tripleRigid_irrational_iff_E5.2 h x hx h1 h2 h3 h4
    · simp only [Irrational, Set.mem_range, not_not] at hx
      obtain ⟨r, rfl⟩ := hx
      exact triple_no_rational r h1 h2 h3 h4

end NormalNumbers.SqrtTwoRoutes.RationalTriple
