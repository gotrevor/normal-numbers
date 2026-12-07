/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DepthOneKeys
import NormalNumbers.SqrtTwoRoutes.SccChecker

/-!
# The 42 maximal branching components decide the full recurrent trio, for every real `x`

A reduction, formalized with a kernel certificate.
A **key** `w = (w₁, w₃, w₅)`, `wᵢ < 8`, has a **hit** at `n` if `w₁` occurs in `x`, `w₃` in `3x`
or `w₅` in `5x` at `n`.  `FullRecurrent x`: all 512 keys have hits at arbitrarily late positions.

* **`full_iff`**: for EVERY real `x`, `FullRecurrent x` iff the 120-cell orbit
  `cell x n = ⌊120 fract(2^n x)⌋` leaves each of the 42 cell sets in `maxima` at arbitrarily
  late positions.  Irrationality is not needed: the deterministic cycle classes (1314 of them,
  Python count) also lie inside listed sets, and the certificate checks exactly that.
* Sufficiency (`full_of_escapes`): an avoider of a key walks the key's allowed graph
  (`DepthOneKeys.allowed`, edges `c → 2c, 2c + 1 mod 120`).  Its `SccData` rank never increases
  (`SccChecker.edgeOK`), so it is eventually constant (`eventually_const`), and the walk then
  stays in one rank class with an internal edge.  `keyOK` checks that every such class, branching
  or a simple cycle, is contained in a listed set (`insideCls`).  Necessity (`escapes_of_full`):
  each listed set is allowed by its witness key (`witOK`), so staying in it avoids that key.
* Kernel certificates (`decide +kernel`): `cert0` … `cert7` (all 512 keys), `wits`;
  `teeth`: dropping the first maximal set breaks its witness key.
* Descriptive facts, on the `SccData` rank classes with an internal edge (their equality with the
  true SCCs of all 512 graphs is a Python cross-check, `experiments/trio_components/`, not a Lean
  statement): `occurrences` (326 branching classes), `distinct` (122 cell sets), `maximal` (the
  inclusion-maximal ones are exactly the 42 listed), `antichain`, `components` (each listed set
  is a branching class of its witness key), `paired` (`c ↦ 119 - c` permutes the list, no fixed
  set), `c230_unique` and `c230_eleven` (the key `(2, 3, 0)` has one branching class, strictly
  inside exactly 11 maximal sets).

**Weight.**  A logical compression with a checked certificate: the 512-key claim for a fixed
real `x` becomes 42 escape statements.  No escape is proved here, for `√2` or any `x`.  The
reflection pairing exchanges `x` and `1 - x` and does not halve the `√2` problem.  No novelty
claimed for the graph mechanics.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioMaximalComponents

open NormalNumbers TriplePin DepthOneKeys
open SccChecker (inCls rkOf s0 s1 tabOf edgeOK edge1)

/-! ## The claim -/

/-- A hit of the key `w` at `n`. -/
def Hit (w : ℕ × ℕ × ℕ) (x : ℝ) (n : ℕ) : Prop :=
  OccursAt 2 x (word3 w.1) n ∨ OccursAt 2 (3 * x) (word3 w.2.1) n ∨
    OccursAt 2 (5 * x) (word3 w.2.2) n

/-- One of the 512 keys. -/
def Key (w : ℕ × ℕ × ℕ) : Prop := w.1 < 8 ∧ w.2.1 < 8 ∧ w.2.2 < 8

/-- **The full recurrent trio claim**: every key has hits at arbitrarily late positions. -/
def FullRecurrent (x : ℝ) : Prop := ∀ w, Key w → ∀ N, ∃ n, N ≤ n ∧ Hit w x n

/-- The orbit leaves the cell set `C` (a bit mask) at arbitrarily late positions. -/
def Escapes (C : ℕ) (x : ℝ) : Prop := ∀ N, ∃ n, N ≤ n ∧ C.testBit (cell x n) = false

/-- The 42 maximal branching sets (cell masks), each with a witness key. -/
def maxima : List ((ℕ × ℕ × ℕ) × ℕ) := [
  ((7, 5, 7), 7526738118861183995490944784383),
  ((7, 5, 5), 10105380597948615515285406621311),
  ((5, 7, 7), 36792537371125557002475301209633247),
  ((7, 2, 7), 1188423614061682568345685033887),
  ((2, 7, 5), 22693772111137443837748187163031791),
  ((7, 7, 5), 9006088747547960288612339162223),
  ((7, 5, 2), 4247447387595344046334223846967),
  ((7, 2, 5), 1228056966235743688533539029527),
  ((7, 7, 2), 3960245147752789432974773001255),
  ((5, 7, 2), 21377975396994857778358546679953447),
  ((2, 7, 2), 21380490905661500359673386614421543),
  ((2, 7, 7), 28958452309581609150569854779027659),
  ((7, 5, 0), 48296552291035330455892103096),
  ((7, 7, 0), 78005942566612050327243034040),
  ((5, 7, 0), 15860922300280956709020476836661688),
  ((3, 2, 0), 1172214493065933312983960),
  ((2, 7, 0), 19793155249939559240894810087778536),
  ((2, 0, 0), 1306182166017265516975419902553778400),
  ((7, 0, 0), 76753457045957775873989905312),
  ((5, 0, 0), 1095858667637585062716831591479626144),
  ((5, 0, 2), 1283106110783018538374370167886412320),
  ((7, 0, 2), 472893329783339868250648287776),
  ((5, 0, 5), 1184452465519096305820646576067213344),
  ((2, 0, 5), 1184467657635314704396825773874378784),
  ((7, 0, 5), 1260224138891650159754638792736),
  ((5, 0, 7), 119869285869742751991363017103635392),
  ((7, 0, 7), 1188423614127399094107201573824),
  ((2, 0, 7), 153573576276104636308243425303490752),
  ((0, 2, 2), 1321281689348205919609091429177884672),
  ((0, 0, 2), 1278441456155818995649447593748856832),
  ((0, 2, 0), 1328776119062107194896170302123409408),
  ((0, 2, 5), 1227658719510675034290137380965580800),
  ((0, 0, 5), 1184995958451658229123493760403767296),
  ((0, 7, 2), 21260045976842696805417956313923584),
  ((0, 5, 2), 1205915185104976041028150794610802688),
  ((0, 7, 0), 19672709877444971822123539646906368),
  ((0, 5, 0), 1296815478419153375719723313350574080),
  ((0, 7, 5), 22573331684358429421839060161265664),
  ((0, 0, 7), 154182679914540907106804682289315840),
  ((0, 7, 7), 30219760951451047605244088085905408),
  ((0, 2, 7), 155484556992723713845538153536946176),
  ((0, 5, 7), 133740942483595780889468563301072896)]

/-! ## The certificate -/

/-- The key is one of the 512 and allows every cell of the set. -/
def witOK (p : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  decide (p.1.1 < 8) && decide (p.1.2.1 < 8) && decide (p.1.2.2 < 8) &&
    (List.range 120).all fun c => !p.2.testBit c || allowed p.1 c

/-- Class `r` lies inside the cell set `C`. -/
def insideCls (a b e rk r C : ℕ) : Bool :=
  (List.range 120).all fun c => !inCls a b e rk r c || C.testBit c

/-- Class `r` is inside a listed set. -/
def classOK (ms : List ((ℕ × ℕ × ℕ) × ℕ)) (a b e rk r : ℕ) : Bool :=
  ms.any fun p => insideCls a b e rk r p.2

/-- The rank table passes `edgeOK`, and every class with an internal edge passes `classOK`. -/
def keyOK (ms : List ((ℕ × ℕ × ℕ) × ℕ)) (a b e : ℕ) (cyc : List ℕ) (rk : ℕ) : Bool :=
  edgeOK a b e cyc rk && cyc.all fun r => classOK ms a b e rk r

/-- All keys with missing `x`-code `a`. -/
def checkA (ms : List ((ℕ × ℕ × ℕ) × ℕ)) (a : ℕ) : Bool :=
  (List.range 64).all fun j =>
    keyOK ms a (j / 8) (j % 8) ((tabOf a).getD j ([], 0)).1 ((tabOf a).getD j ([], 0)).2

theorem cert0 : checkA maxima 0 = true := by decide +kernel
theorem cert1 : checkA maxima 1 = true := by decide +kernel
theorem cert2 : checkA maxima 2 = true := by decide +kernel
theorem cert3 : checkA maxima 3 = true := by decide +kernel
theorem cert4 : checkA maxima 4 = true := by decide +kernel
theorem cert5 : checkA maxima 5 = true := by decide +kernel
theorem cert6 : checkA maxima 6 = true := by decide +kernel
theorem cert7 : checkA maxima 7 = true := by decide +kernel

theorem wits : maxima.all witOK = true := by decide +kernel

/-- **Teeth**: without the first maximal set its witness key `(7, 5, 7)` fails. -/
theorem teeth : checkA maxima.tail 7 = false := by decide +kernel

/-! ## From the certificate to the orbit -/

theorem key_cert {a b e : ℕ} (ha : a < 8) (hb : b < 8) (he : e < 8) :
    keyOK maxima a b e ((tabOf a).getD (8 * b + e) ([], 0)).1
      ((tabOf a).getD (8 * b + e) ([], 0)).2 = true := by
  have hA : checkA maxima a = true := by
    interval_cases a
    exacts [cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7]
  have := List.all_eq_true.1 hA (8 * b + e) (List.mem_range.2 (by omega))
  rwa [show (8 * b + e) / 8 = b by omega, show (8 * b + e) % 8 = e by omega] at this

theorem edge_of {a b e : ℕ} {cyc : List ℕ} {rk : ℕ} (h : edgeOK a b e cyc rk = true) {c d : ℕ}
    (hc : c < 120) (hac : SccChecker.alive a b e c = true) (hd : d = s0 c ∨ d = s1 c)
    (had : SccChecker.alive a b e d = true) :
    rkOf rk d ≤ rkOf rk c ∧ (rkOf rk d = rkOf rk c → cyc.contains (rkOf rk c) = true) := by
  have h1 := List.all_eq_true.1 h c (List.mem_range.2 hc)
  simp only [hac, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  have h2 : edge1 a b e cyc rk c d = true := by
    rcases hd with rfl | rfl
    exacts [h1.1, h1.2]
  unfold edge1 at h2
  simp only [had, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h2
  refine ⟨h2.1, fun heq => ?_⟩
  rcases h2.2 with h | h
  · exact absurd heq h
  · exact h

-- v4.36 port: `unfold` qualified (`_root_.code` now also resolves).
theorem code_lt (m c : ℕ) : code m c < 8 := by unfold DepthOneKeys.code; omega

/-- At one position only one triple occurs (as `IrrationalKeys.word3_unique`). -/
theorem word3_unique {x : ℝ} {n t t' : ℕ} (ht : t < 8) (ht' : t' < 8)
    (h : OccursAt 2 x (word3 t) n) (h' : OccursAt 2 x (word3 t') n) : t = t' := by
  have hw : word3 t = word3 t' :=
    List.ext_getElem rfl fun j hj hj' => (h j hj).symm.trans (h' j hj')
  rw [← blockNatVal_word3 ht, ← blockNatVal_word3 ht', hw]

/-- Avoiding the key at `n` puts the cell in the allowed set (as `IrrationalKeys`). -/
theorem allowed_of_avoid {x : ℝ} {w : ℕ × ℕ × ℕ} {n : ℕ} (h : ¬ Hit w x n) :
    allowed w (cell x n) = true := by
  simp only [Hit, not_or] at h
  obtain ⟨h1, h3, h5⟩ := h
  have o1 := occurs_code (m := 1) (Or.inl rfl) x n
  have o3 := occurs_code (m := 3) (Or.inr (Or.inl rfl)) x n
  have o5 := occurs_code (m := 5) (Or.inr (Or.inr rfl)) x n
  unfold allowed
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨fun h => h1 ?_, fun h => h3 ?_⟩, fun h => h5 ?_⟩
  · rw [← h]; simpa using o1
  · rw [← h]; simpa using o3
  · rw [← h]; simpa using o5

/-- An allowed cell is a non-hit. -/
theorem not_hit_of_allowed {x : ℝ} {w : ℕ × ℕ × ℕ} (hw : Key w) {n : ℕ}
    (h : allowed w (cell x n) = true) : ¬ Hit w x n := by
  unfold allowed at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h3⟩, h5⟩ := h
  have o1 := occurs_code (m := 1) (Or.inl rfl) x n
  have o3 := occurs_code (m := 3) (Or.inr (Or.inl rfl)) x n
  have o5 := occurs_code (m := 5) (Or.inr (Or.inr rfl)) x n
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at o1 o3 o5
  rintro (h | h | h)
  · exact h1 (word3_unique (code_lt _ _) hw.1 o1 h)
  · exact h3 (word3_unique (code_lt _ _) hw.2.1 o3 h)
  · exact h5 (word3_unique (code_lt _ _) hw.2.2 o5 h)

/-- A function that never increases from `N` on is eventually constant (as `IrrationalKeys`). -/
theorem eventually_const {N : ℕ} {φ : ℕ → ℕ} (hmono : ∀ n, N ≤ n → φ (n + 1) ≤ φ n) :
    ∃ M, N ≤ M ∧ ∀ n, M ≤ n → φ n = φ M := by
  classical
  have hle : ∀ a, N ≤ a → ∀ n, a ≤ n → φ n ≤ φ a := by
    intro a ha n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hmono n (by omega)).trans ih
  have hex : ∃ v, ∃ n, N ≤ n ∧ φ n = v := ⟨φ N, N, le_rfl, rfl⟩
  obtain ⟨M, hM, hMv⟩ := Nat.find_spec hex
  refine ⟨M, hM, fun n hn => ?_⟩
  have h1 := hle M hM n hn
  have h2 : Nat.find hex ≤ φ n := Nat.find_min' hex ⟨n, by omega, rfl⟩
  omega

/-! ## The equivalence -/

/-- **Sufficiency** (every real `x`): if the orbit escapes every maximal set, every key recurs. -/
theorem full_of_escapes {x : ℝ} (hesc : ∀ p ∈ maxima, Escapes p.2 x) :
    FullRecurrent x := by
  rintro ⟨a, b, e⟩ ⟨ha, hb, he⟩ N
  by_contra hno
  push Not at hno
  have H : ∀ n, N ≤ n → allowed (a, b, e) (cell x n) = true := fun n hn =>
    allowed_of_avoid (hno n hn)
  have hK := key_cert ha hb he
  set cyc := ((tabOf a).getD (8 * b + e) ([], 0)).1
  set rk := ((tabOf a).getD (8 * b + e) ([], 0)).2
  simp only [keyOK, Bool.and_eq_true] at hK
  obtain ⟨hE, hC⟩ := hK
  have step : ∀ n, N ≤ n → rkOf rk (cell x (n + 1)) ≤ rkOf rk (cell x n) ∧
      (rkOf rk (cell x (n + 1)) = rkOf rk (cell x n) →
        cyc.contains (rkOf rk (cell x n)) = true) := fun n hn =>
    edge_of hE (cell_bounds x n).2.2 (H n hn) (cell_succ x n) (H (n + 1) (by omega))
  obtain ⟨M, hM, hconst⟩ := eventually_const (N := N) (φ := fun n => rkOf rk (cell x n))
    (fun n hn => (step n hn).1)
  set r := rkOf rk (cell x M)
  have hr : cyc.contains r = true := (step M hM).2 (hconst (M + 1) (by omega))
  have hcls := List.all_eq_true.1 hC r (List.contains_iff_mem.1 hr)
  have hin : ∀ n, M ≤ n → inCls a b e rk r (cell x n) = true := fun n hn => by
    simp only [SccChecker.inCls, Bool.and_eq_true, beq_iff_eq]
    exact ⟨H n (by omega), hconst n hn⟩
  unfold classOK at hcls
  obtain ⟨q, hq, hins⟩ := List.any_eq_true.1 hcls
  obtain ⟨n, hn, hbit⟩ := hesc q hq M
  have := List.all_eq_true.1 hins (cell x n) (List.mem_range.2 (cell_bounds x n).2.2)
  rw [hin n hn, hbit] at this
  exact absurd this (by decide)

/-- **Necessity** (every real `x`): staying in a maximal set avoids its witness key. -/
theorem escapes_of_full {x : ℝ} (hfull : FullRecurrent x) : ∀ p ∈ maxima, Escapes p.2 x := by
  intro p hp N
  by_contra hno
  push Not at hno
  have hw := List.all_eq_true.1 wits p hp
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨h1, h3⟩, h5⟩, hall⟩ := hw
  obtain ⟨n, hn, hhit⟩ := hfull p.1 ⟨h1, h3, h5⟩ N
  have hc := List.all_eq_true.1 hall (cell x n) (List.mem_range.2 (cell_bounds x n).2.2)
  have hb : p.2.testBit (cell x n) = true := by simpa using hno n hn
  rw [hb] at hc
  exact not_hit_of_allowed ⟨h1, h3, h5⟩ (by simpa using hc) hhit

/-- **The 512-key recurrence claim for any real `x` is equivalent to escaping each of the 42
maximal branching sets.** -/
theorem full_iff (x : ℝ) : FullRecurrent x ↔ ∀ p ∈ maxima, Escapes p.2 x :=
  ⟨escapes_of_full, full_of_escapes⟩

/-! ## Descriptive certificates -/

/-- `C ⊆ D` as masks. -/
def sub (C D : ℕ) : Bool := C &&& D == C

/-- The mask of class `r`. -/
def clsMask (a b e rk r : ℕ) : ℕ :=
  (List.range 120).foldl (fun m c => bif inCls a b e rk r c then m ||| 1 <<< c else m) 0

/-- Some cell of class `r` has both successors in class `r`. -/
def branchAt (a b e rk r : ℕ) : Bool :=
  (List.range 120).any fun c =>
    inCls a b e rk r c && inCls a b e rk r (s0 c) && inCls a b e rk r (s1 c)

/-- The branching class masks of one key. -/
def keyMasks (a b e : ℕ) : List ℕ :=
  let t := (tabOf a).getD (8 * b + e) ([], 0)
  (t.1.filter fun r => branchAt a b e t.2 r).map fun r => clsMask a b e t.2 r

/-- All branching class masks, over the 512 keys. -/
def branchMasks : List ℕ :=
  (List.range 512).flatMap fun k => keyMasks (k / 64) (k / 8 % 8) (k % 8)

theorem occurrences : branchMasks.length = 326 := by decide +kernel

theorem distinct : branchMasks.dedup.length = 122 := by decide +kernel

/-- The inclusion-maximal branching sets. -/
def maxMasks : List ℕ :=
  branchMasks.dedup.filter fun C => !branchMasks.any fun D => sub C D && C != D

theorem maximal : maxMasks.length = 42 ∧ maxMasks.all (fun C => maxima.any (·.2 == C)) = true ∧
    maxima.all (fun p => maxMasks.contains p.2) = true := by decide +kernel

theorem antichain : (maxima.all fun p => maxima.all fun q => p.2 == q.2 || !sub p.2 q.2) = true ∧
    (maxima.map Prod.snd).Nodup := by decide +kernel

theorem components : maxima.all (fun p => (keyMasks p.1.1 p.1.2.1 p.1.2.2).contains p.2) = true :=
  by decide +kernel

/-- The reflected mask `c ↦ 119 - c`. -/
def refl (C : ℕ) : ℕ :=
  (List.range 120).foldl (fun m c => bif C.testBit c then m ||| 1 <<< (119 - c) else m) 0

theorem paired : maxima.all (fun p => maxima.any (·.2 == refl p.2) && refl p.2 != p.2) = true :=
  by decide +kernel

/-- The branching class of the key `(2, 3, 0)`. -/
def c230 : ℕ := 7427640277217561368370087968

theorem c230_unique : keyMasks 2 3 0 = [c230] := by decide +kernel

theorem c230_eleven : (maxima.filter fun p => sub c230 p.2 && c230 != p.2).length = 11 := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.TrioMaximalComponents
