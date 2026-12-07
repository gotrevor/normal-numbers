/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadTail

/-!
# One `11`-free quadratic irrational forces Fibonacci-many of bounded height

`exceptions H` is the set of irrational quadratic roots in `(0, 1)` of height at most `H`
whose binary expansion has no `11` anywhere.  If `x` is one, then so is `(W + x) / 2^(m+1)`
for every `11`-free word of length `m + 1` ending in `0` with value `W`; there are
`Nat.fib (m + 2)` such words, they give distinct numbers, and substituting `x = 2^(m+1) y - W`
bounds the height by `12 H 4^m` (`prefix_exception`, `amplify`).

**Headline (`allQuadHit_iff_sparse`).**  `QuadTail.AllQuadHit` (every irrational quadratic in
`(0, 1)` has an `11`; equivalent to recurrence by `QuadTail.allQuadHit_iff`) holds iff for every
`H > 0` some `m` has fewer than `Nat.fib (m + 2)` exceptions of height `≤ 12 H 4^m`.  So the
individual statement follows from a count: `o(H^θ)` exceptions with `θ = log φ / log 4 ≈ 0.347`.

**Weight: a ruler, not a route.**  The family has about `H³` members; the count needed is
`H^0.347`.  Nothing here bounds the count.
-/

namespace NormalNumbers.BorelClass.Amplify

open NormalNumbers SqrtTwoRoutes

/-- An irrational quadratic root in `(0, 1)` of height at most `H` with no binary `11`. -/
def IsException (H : ℕ) (x : ℝ) : Prop :=
  Irrational x ∧ 0 < x ∧ x < 1 ∧ (∀ n, ¬ OccursAt 2 x [1, 1] n) ∧
    ∃ a b c : ℤ, a ≠ 0 ∧ |a| ≤ H ∧ |b| ≤ H ∧ |c| ≤ H ∧ a * x ^ 2 + b * x + c = 0

/-- The exceptions of height at most `H`. -/
def exceptions (H : ℕ) : Set ℝ := {x | IsException H x}

/-- The Fibonacci family of length-`m` binary words with no adjacent ones. -/
private def fibWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[0], [1]}
  | m + 2 => (fibWords (m + 1)).image (0 :: ·) ∪ (fibWords m).image (1 :: 0 :: ·)

private def FreeWord (w : List ℕ) : Prop :=
  (∀ d ∈ w, d < 2) ∧ w.IsChain (fun a b => ¬ (a = 1 ∧ b = 1))

private theorem fibWords_length : ∀ m w, w ∈ fibWords m → w.length = m
  | 0, w, hw => by simpa [fibWords] using congrArg List.length (Finset.mem_singleton.mp hw)
  | 1, w, hw => by simp only [fibWords, Finset.mem_insert, Finset.mem_singleton] at hw
                   rcases hw with rfl | rfl <;> rfl
  | m + 2, w, hw => by
      simp only [fibWords, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · simp [fibWords_length (m + 1) u hu]
      · simp [fibWords_length m u hu]

private theorem fibWords_free : ∀ m w, w ∈ fibWords m → FreeWord w
  | 0, w, hw => by
      have : w = [] := Finset.mem_singleton.mp (by simpa [fibWords] using hw)
      subst w
      simp [FreeWord]
  | 1, w, hw => by
      simp only [fibWords, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [FreeWord]
  | m + 2, w, hw => by
      simp only [fibWords, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨hd, hc⟩ := fibWords_free (m + 1) u hu
        apply And.intro
        · intro d hdmem
          simp only [List.mem_cons] at hdmem
          rcases hdmem with rfl | hdmem
          · omega
          · exact hd d hdmem
        · exact hc.cons (by simp)
      · obtain ⟨hd, hc⟩ := fibWords_free m u hu
        apply And.intro
        · intro d hdmem
          simp only [List.mem_cons] at hdmem
          rcases hdmem with rfl | rfl | hdmem
          · omega
          · omega
          · exact hd d hdmem
        · exact (hc.cons (by simp)).cons (by simp)

private theorem card_fibWords : ∀ m, (fibWords m).card = Nat.fib (m + 2)
  | 0 => by simp [fibWords]
  | 1 => by decide
  | m + 2 => by
      let A := (fibWords (m + 1)).image (0 :: ·)
      let B := (fibWords m).image (1 :: 0 :: ·)
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro w hwA hwB
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hwA
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hwB
        simp at hv
      have hA : A.card = (fibWords (m + 1)).card := by
        exact Finset.card_image_iff.mpr fun _ _ _ _ h => by simpa using h
      have hB : B.card = (fibWords m).card := by
        exact Finset.card_image_iff.mpr fun _ _ _ _ h => by simpa using h
      rw [show fibWords (m + 2) = A ∪ B by rfl, Finset.card_union_of_disjoint hd, hA, hB,
        card_fibWords (m + 1), card_fibWords m]
      have hf : Nat.fib ((m + 2) + 2) = Nat.fib (m + 2) + Nat.fib ((m + 2) + 1) :=
        Nat.fib_add_two
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf.symm

/-- **FROZEN.**  Finitely many exceptions of each height. -/
theorem exceptions_finite (H : ℕ) : (exceptions H).Finite := by
  let B : Set (ℤ × ℤ × ℤ) := ↑(QuadTail.box H)
  have hB : B.Finite := Finset.finite_toSet _
  refine (hB.biUnion fun t _ => (Set.finite_singleton
    (QuadTail.rootM t.1 t.2.1 t.2.2)).insert (QuadTail.rootP t.1 t.2.1 t.2.2)).subset ?_
  intro x hx
  obtain ⟨_, _, _, _, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx
  have ht : (a, b, c) ∈ B := by
    simp only [B, QuadTail.box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    rw [abs_le] at ha hb hc
    exact ⟨ha, hb, hc⟩
  simp only [Set.mem_iUnion]
  refine ⟨(a, b, c), ⟨ht, ?_⟩⟩
  rcases QuadTail.root_cases a b c ha0 x hroot with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))

/-- **FROZEN.** -/
theorem exceptions_mono {H H' : ℕ} (h : H ≤ H') : exceptions H ⊆ exceptions H' := by
  rintro x ⟨hx, hx0, hx1, hfree, a, b, c, ha0, ha, hb, hc, hroot⟩
  have h' : (H : ℤ) ≤ H' := by exact_mod_cast h
  exact ⟨hx, hx0, hx1, hfree, a, b, c, ha0, ha.trans h', hb.trans h', hc.trans h', hroot⟩

set_option maxHeartbeats 2000000 in
/-- **DRAFT (restated).**  Prefixing an `11`-free length-`m` word and a seam digit `0`
produces an exception of height `≤ 12 H 4^m`.  The word-valued interface makes the digit order
explicit; it is equivalent to the original test-bit formulation. -/
theorem prefix_exception {H : ℕ} {x : ℝ} (hx : IsException H x) (m : ℕ) (w : List ℕ)
    (hlen : w.length = m) (hfree : FreeWord w) :
    IsException (12 * H * 4 ^ m)
      ((((2 * blockNatVal 2 w : ℕ) : ℝ) + x) / 2 ^ (m + 1)) := by
  obtain ⟨hirr, hx0, hx1, havoid, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx
  let W := 2 * blockNatVal 2 w
  let T := 2 ^ (m + 1)
  let v := w ++ [0]
  let y : ℝ := ((W : ℝ) + x) / T
  have hvlen : v.length = m + 1 := by simp [v, hlen]
  have hvdig : ∀ d ∈ v, d < 2 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hfree.1 d hd
    · simp_all
  have hval : blockNatVal 2 v = W := by
    simp [v, W, blockNatVal, mul_comm]
  have hW : W < T := by
    rw [← hval]
    change blockNatVal 2 v < 2 ^ (m + 1)
    rw [← hvlen]
    exact blockNatVal_lt 2 v hvdig
  have hT0 : (0 : ℝ) < T := by positivity
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hy1 : y < 1 := by
    dsimp [y]
    have hW' : (W : ℝ) + 1 ≤ T := by exact_mod_cast hW
    rw [div_lt_one hT0]
    nlinarith
  have hyirr : Irrational y := by
    dsimp [y]
    exact (hirr.ratCast_add W).div_natCast (by positivity)
  have hpref : ∀ j (hj : j < v.length), digitOf 2 y j = v[j] := by
    apply (digits_prefix_iff 2 le_rfl y ⟨hy0.le, hy1⟩ v hvdig).2
    rw [hval, hvlen]
    change y ∈ Set.Ico ((W : ℝ) / (2 : ℝ) ^ (m + 1))
      (((W : ℝ) + 1) / (2 : ℝ) ^ (m + 1))
    dsimp [y, T]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    constructor
    · simpa [Nat.cast_pow] using
        (div_le_div_of_nonneg_right (show (W : ℝ) ≤ W + x by linarith) hp.le)
    · simpa [Nat.cast_pow] using
        (div_lt_div_iff_of_pos_right hp).2 (show (W : ℝ) + x < W + 1 by linarith)
  have horbit : orbit 2 y (m + 1) = x := by
    unfold orbit
    rw [show ((2 : ℕ) : ℝ) ^ (m + 1) = (T : ℝ) by simp [T]]
    change Int.fract (y * (T : ℝ)) = x
    have he : y * (T : ℝ) = W + x := by dsimp [y]; field_simp
    rw [he]
    rw [add_comm, show (W : ℝ) = ((W : ℤ) : ℝ) by norm_num, Int.fract_add_intCast,
      Int.fract_eq_self.2 ⟨hx0.le, hx1⟩]
  have hyfree : ∀ n, ¬ OccursAt 2 y [1, 1] n := by
    intro n hn
    have h0 := hn 0 (by simp)
    have h1 := hn 1 (by simp)
    simp only [Int.fract_eq_self.2 ⟨hy0.le, hy1⟩, List.getElem_cons_zero,
      List.getElem_cons_succ, List.getElem_singleton] at h0 h1
    by_cases hnL : n < m + 1
    · by_cases hn1L : n + 1 < m + 1
      · have hc' : v.IsChain (fun p q => ¬ (p = 1 ∧ q = 1)) := by
          exact hfree.2.append (List.isChain_singleton _) (by simp)
        exact (List.isChain_iff_getElem.mp hc' n (by rwa [hvlen])) ⟨(hpref n (by rwa [hvlen])).symm.trans h0,
          (hpref (n + 1) (by rwa [hvlen])).symm.trans h1⟩
      · have hn : n = m := by omega
        subst n
        have hp := hpref m (by simp [hvlen])
        have hvlast : v[m] = 0 := by simp [v, hlen]
        have hzero : digitOf 2 y m = 0 := hp.trans hvlast
        rw [Nat.add_zero, hzero] at h0
        norm_num at h0
    · have hn : m + 1 ≤ n := by omega
      let k := n - (m + 1)
      have hnk : n = m + 1 + k := by dsimp [k]; omega
      have hd0 := digitOf_orbit 2 le_rfl y hy0.le (m + 1) k
      have hd1 := digitOf_orbit 2 le_rfl y hy0.le (m + 1) (k + 1)
      rw [horbit] at hd0 hd1
      have hxk : digitOf 2 (Int.fract x) k = 1 := by
        rw [Int.fract_eq_self.2 ⟨hx0.le, hx1⟩, hd0, ← hnk]
        simpa using h0
      have hxk1 : digitOf 2 (Int.fract x) (k + 1) = 1 := by
        rw [Int.fract_eq_self.2 ⟨hx0.le, hx1⟩, hd1]
        have heq : m + 1 + (k + 1) = n + 1 := by omega
        calc
          digitOf 2 y (m + 1 + (k + 1)) = digitOf 2 y (n + 1) := by rw [heq]
          _ = 1 := by simpa using h1
      apply havoid k
      intro j hj
      simp only [List.length_cons, List.length_singleton] at hj
      have hj' : j = 0 ∨ j = 1 := by
        norm_num at hj
        omega
      rcases hj' with rfl | rfl
      · simpa using hxk
      · simpa using hxk1
  have hTR : (T : ℝ) ≠ 0 := ne_of_gt hT0
  have hm : ((2 : ℤ) ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, show (4 : ℤ) ^ m = (2 ^ 2) ^ m by norm_num, ← pow_mul]
    congr 1
    omega
  have hT2 : (T : ℤ) ^ 2 = 4 * 4 ^ m := by
    change ((2 : ℤ) ^ (m + 1)) ^ 2 = 4 * 4 ^ m
    rw [show (2 : ℤ) ^ (m + 1) = 2 ^ m * 2 by rw [pow_succ]]
    rw [mul_pow, hm]
    ring
  have hTone : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by simp [T]))
  have hTnonneg : (0 : ℤ) ≤ (T : ℤ) := by exact_mod_cast (Nat.zero_le T)
  have hTT : (T : ℤ) ≤ T ^ 2 := by nlinarith
  have hH : (0 : ℤ) ≤ (H : ℤ) := by positivity
  have hyexc : IsException (12 * H * 4 ^ m) y := by
   refine ⟨hyirr, hy0, hy1, hyfree, a * T ^ 2, T * (b - 2 * a * W),
      a * W ^ 2 - b * W + c, ?_, ?_, ?_, ?_, ?_⟩
   · exact mul_ne_zero ha0 (pow_ne_zero _ (by positivity))
   · push_cast
     rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ T), hT2]
     nlinarith
   · have hW0 : (0 : ℤ) ≤ W := by positivity
     have hWT : (W : ℤ) ≤ T := by exact_mod_cast hW.le
     push_cast
     calc
       |T * (b - 2 * a * W)| = T * |b - 2 * a * W| := by
         rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ T)]
       _ ≤ T * (|b| + 2 * |a| * W) := by
         gcongr
         calc |b - 2 * a * W| ≤ |b| + |2 * a * W| := abs_sub _ _
              _ = |b| + 2 * |a| * W := by simp [abs_mul, abs_of_nonneg hW0]
       _ ≤ T * (H + 2 * H * T) := by gcongr
       _ = H * T + 2 * H * T ^ 2 := by ring
       _ ≤ H * T ^ 2 + 2 * H * T ^ 2 := by
         gcongr
       _ = 12 * H * 4 ^ m := by rw [hT2]; ring
   · have hW0 : (0 : ℤ) ≤ W := by positivity
     have hWT : (W : ℤ) ≤ T := by exact_mod_cast hW.le
     push_cast
     calc
       |a * W ^ 2 - b * W + c| ≤ |a| * W ^ 2 + |b| * W + |c| := by
         calc _ ≤ |a * W ^ 2 - b * W| + |c| := abs_add_le _ _
              _ ≤ (|a * W ^ 2| + |b * W|) + |c| := by
                simpa only [add_comm] using add_le_add_right
                  (abs_sub (a * (W : ℤ) ^ 2) (b * (W : ℤ))) |c|
              _ = _ := by
                rw [abs_mul, abs_pow, abs_of_nonneg hW0, abs_mul, abs_of_nonneg hW0]
       _ ≤ H * T ^ 2 + H * T + H := by gcongr
       _ ≤ H * T ^ 2 + H * T ^ 2 + H * T ^ 2 := by
         have hHT := mul_le_mul_of_nonneg_left hTT hH
         have hHone := mul_le_mul_of_nonneg_left hTone hH
         nlinarith
       _ = 12 * H * 4 ^ m := by rw [hT2]; ring
   · dsimp [y]
     push_cast
     field_simp
     nlinarith [hroot]
  simpa [y, W, T] using hyexc

/-- **FROZEN.**  Amplification: one exception of height `H` gives at least `fib (m + 2)` of
height `≤ 12 H 4^m`. -/
theorem amplify {H : ℕ} {x : ℝ} (hx : IsException H x) (m : ℕ) :
    Nat.fib (m + 2) ≤ (exceptions (12 * H * 4 ^ m)).ncard := by
  classical
  let f : List ℕ → ℝ := fun w =>
    (((2 * blockNatVal 2 w : ℕ) : ℝ) + x) / 2 ^ (m + 1)
  rw [← card_fibWords m, ← Set.ncard_coe_finset (fibWords m)]
  apply Set.ncard_le_ncard_of_injOn f (ht := exceptions_finite _)
  · intro w hw
    exact prefix_exception hx m w (fibWords_length m w hw) (fibWords_free m w hw)
  · intro u hu v hv huv
    have huv' :
        (((2 * blockNatVal 2 u : ℕ) : ℝ) + x) =
          ((2 * blockNatVal 2 v : ℕ) : ℝ) + x := by
      apply (div_left_inj' (show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity)).mp
      simpa [f] using huv
    have hvalR : (blockNatVal 2 u : ℝ) = blockNatVal 2 v := by
      push_cast at huv'
      nlinarith
    have hval : blockNatVal 2 u = blockNatVal 2 v := by exact_mod_cast hvalR
    exact blockNatVal_inj 2 (by omega) u v
      ((fibWords_length m u hu).trans (fibWords_length m v hv).symm)
      (fibWords_free m u hu).1 (fibWords_free m v hv).1 hval

/-- **FROZEN.** -/
theorem allQuadHit_iff_no_exception : QuadTail.AllQuadHit ↔ ∀ H, exceptions H = ∅ := by
  constructor
  · intro h H
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hx0, hx1, hfree, a, b, c, ha0, _, _, _, hroot⟩
    obtain ⟨n, hn⟩ := h a b c ha0 x hx hx0 hx1 hroot
    exact hfree n hn
  · intro h a b c ha0 x hx hx0 hx1 hroot
    set H := max (max a.natAbs b.natAbs) c.natAbs
    have ha : |a| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have hb : |b| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have hc : |c| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast le_max_right _ _
    by_contra hno
    push_neg at hno
    have hmem : x ∈ exceptions H := ⟨hx, hx0, hx1, hno, a, b, c, ha0, ha, hb, hc, hroot⟩
    rw [h H] at hmem
    exact hmem

/-- **FROZEN (headline).**  The individual statement is equivalent to a count. -/
theorem allQuadHit_iff_sparse : QuadTail.AllQuadHit ↔
    ∀ H : ℕ, 0 < H → ∃ m, (exceptions (12 * H * 4 ^ m)).ncard < Nat.fib (m + 2) := by
  constructor
  · intro h H _
    refine ⟨0, ?_⟩
    rw [(allQuadHit_iff_no_exception.mp h) (12 * H * 4 ^ 0)]
    norm_num
  · intro h
    rw [allQuadHit_iff_no_exception]
    intro H
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := hx
    obtain ⟨_, _, _, _, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx'
    have hH : 0 < H := by
      by_contra hz
      have : H = 0 := by omega
      subst H
      simp only [Nat.cast_zero, abs_nonpos_iff] at ha
      exact ha0 ha
    obtain ⟨m, hm⟩ := h H hH
    have hamp := amplify (H := H) (x := x) hx m
    omega

/-- Borel's conjecture in base `b`: every real algebraic irrational is normal. -/
def BorelConjecture (b : ℕ) : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → IsNormal b x

/-- **FROZEN.**  The class statement is a joint statement: under Borel's conjecture, algebraic
reals that are `ℚ`-linearly independent together with `1` are rationally jointly normal
(the body of `IsRationallyJointNormal` from `StonehamSumsBoundary`, inlined to keep imports light). -/
theorem jointNormal_of_borel (b : ℕ) (hB : BorelConjecture b) {r : ℕ} (x : Fin r → ℝ)
    (halg : ∀ i, IsAlgebraic ℚ (x i))
    (hind : LinearIndependent ℚ (Fin.cons (1 : ℝ) x : Fin (r + 1) → ℝ)) :
    ∀ q : Fin r → ℚ, q ≠ 0 → IsNormal b (∑ i, (q i : ℝ) * x i) := by
  intro q hq
  apply hB
  · apply Finset.sum_induction (fun i : Fin r => (q i : ℝ) * x i) (IsAlgebraic ℚ)
    · intro u v hu hv
      exact hu.add hv
    · exact isAlgebraic_zero
    · intro i _
      -- v4.36 port: pin `A := ℝ`; leaving it to unification unfolds `Real` arithmetic.
      exact (isAlgebraic_ratCast ℚ (A := ℝ) (q i)).mul (halg i)
  · rintro ⟨q0, hq0⟩
    have heq : ∑ i : Fin (r + 1), ((Fin.cons (-q0) q : Fin (r + 1) → ℚ) i) •
        ((Fin.cons (1 : ℝ) x : Fin (r + 1) → ℝ) i) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Rat.smul_def]
      push_cast
      rw [← hq0]
      ring
    have hz := (Fintype.linearIndependent_iff.mp hind (Fin.cons (-q0) q) heq)
    apply hq
    funext i
    exact hz i.succ

/-- **DRAFT.**
Borel's conjecture in base 2 implies `AllQuadHit`. -/
theorem allQuadHit_of_borel (hB : BorelConjecture 2) : QuadTail.AllQuadHit := by
  intro a b c ha0 x hx hx0 hx1 hroot
  have halg : IsAlgebraic ℚ x := by
    refine ⟨Polynomial.C (a : ℚ) * Polynomial.X ^ 2 + Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ), ?_, ?_⟩
    · intro hp
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
      have hdeg : (Polynomial.C (a : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (b : ℚ) * Polynomial.X + Polynomial.C (c : ℚ)).natDegree = 2 := by
        compute_degree!
      rw [hp] at hdeg
      simp at hdeg
    · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      exact_mod_cast hroot
  have hd := (hB x halg hx).isDisjunctive le_rfl
  exact (isDisjunctive_iff_forall_occursAt 2 le_rfl x).mp hd [1, 1] (by simp)

end NormalNumbers.BorelClass.Amplify
