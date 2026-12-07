/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopQueue

/-!
# Queue tile certificates at rate `8/5` (evaluated by `native_decide`)

Lane E, laps 7 and 8; see `TopQueue.lean` (`QTile`,
`RTile`, `QTileAt`, `RTileAt`).

* `qTileAt_cert`: `QTileAt b` for `b = 4, 5, 6, 7` (queue tiles, pieces of `b` bits).
* `rTileAt_cert`: `RTileAt b` for `b = 3, 4, 5, 6, 7` (single-piece rows).

The weight tables are those of `experiments/ruler_zero/tables8/*.json` (found by
`probe8_queue.py table`, re-checked there in exact integers by `verify`); the literals below are
written by `experiments/ruler_zero/gen_topcert.py`.  Outside its table a weight is `1`; there no
piece is admissible, because `(i + ζ + κ') / 2^b = κ ≤ 2` forces `ζ < 3 · 2^b`.

**The checker.**  The sum of a tile inequality runs over `Adm b ζ κ κ' p q`, which depends on
`(ζ, κ')` through `z = ζ + κ'` only, and on `(p, q)` through the top bits `(ti, tj)` of the piece
and of its output piece: `adm_sum` splits it into the four classes `cls b z κ ti tj`.  For each
`(z, κ)` an entry (`Ent`) holds the four classes as lists of indices into an array that is
computed once per cell `(X, Pn)` (`arrQ`, `arrR`: the pushed weights `wPush`), and the four right
sides.  `checkCells` runs over all cells: `X < 2^(b+3)`, and `Pn` free with `2^(b+3) ≤ Pn`,
`3 Pn < 2^(b+5)` (`pnList`).  Soundness: `qTile_of_check`, `rTile_of_check`.

Each certificate is one compiled evaluation (`certQ_b`, `certR_b`), so `#print axioms` of the two
headline theorems shows `propext, Classical.choice, Quot.sound` and nine `native_decide` axioms.
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.SquareTile (top)

/-! ## Admissible pieces by class -/

/-- Boolean form of the admissibility conditions of `Adm`, in terms of `z = ζ + κ'`. -/
def admB (b z κ p q i : ℕ) : Bool :=
  !(p == 1 && top b i == 1) && ((i + z) / 2 ^ b == κ) && freeB ((i + z) % 2 ^ b) &&
    !(q == 1 && top b ((i + z) % 2 ^ b) == 1)

theorem Adm_filter (b ζ κ κ' p q : ℕ) :
    Adm b ζ κ κ' p q = (F b).filter fun i => admB b (ζ + κ') κ p q i = true := by
  ext i
  rw [Adm, Finset.mem_filter, Finset.mem_filter]
  simp only [admB, Bool.and_eq_true, Bool.not_eq_true', freeB_iff, and_assoc, ← add_assoc,
    beq_iff_eq]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · cases hp : (p == 1) <;> cases hh : (top b i == 1) <;> simp_all
  · cases hq : (q == 1) <;> cases hh : (top b ((i + ζ + κ') % 2 ^ b) == 1) <;> simp_all

/-- The class of a piece `i` at `z = ζ + κ'`: top bit `ti`, carry `κ` sent up, free output piece
with top bit `tj`. -/
def cls (b z κ ti tj i : ℕ) : Bool :=
  (top b i == ti) && ((i + z) / 2 ^ b == κ) && freeB ((i + z) % 2 ^ b) &&
    (top b ((i + z) % 2 ^ b) == tj)

/-- The pieces of a class, as a list. -/
def clsList (b z κ ti tj : ℕ) : List ℕ := (freeList b).filter (cls b z κ ti tj)

theorem mem_clsList {b z κ ti tj i : ℕ} (h : i ∈ clsList b z κ ti tj) :
    i < 2 ^ b ∧ freeB i = true := by
  rw [clsList, List.mem_filter, mem_freeList, mem_F] at h
  exact ⟨h.1.1, (freeB_iff i).2 h.1.2⟩

theorem clsList_nil (b z κ ti tj : ℕ) (hκ : κ ≤ 2) (hz : 3 * 2 ^ b ≤ z) :
    clsList b z κ ti tj = [] := by
  rw [clsList, List.filter_eq_nil_iff]
  intro i _
  have hpos : 0 < 2 ^ b := by positivity
  have : 3 ≤ (i + z) / 2 ^ b := (Nat.le_div_iff_mul_le hpos).2 (by omega)
  have hne : ((i + z) / 2 ^ b == κ) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp [cls, hne]

/-- The sum of `f` over a class. -/
def Tc (b z κ ti tj : ℕ) (f : ℕ → ℕ) : ℕ := ((clsList b z κ ti tj).map f).sum

theorem Tc_eq (b z κ ti tj : ℕ) (f : ℕ → ℕ) :
    Tc b z κ ti tj f = ∑ i ∈ F b, if cls b z κ ti tj i = true then f i else 0 := by
  rw [← Finset.sum_filter]
  have : (F b).filter (fun i => cls b z κ ti tj i = true) = (clsList b z κ ti tj).toFinset := by
    ext i
    simp [clsList, mem_freeList]
  rw [this]
  unfold Tc clsList
  rw [List.sum_toFinset _ ((nodup_freeList b).filter _)]

theorem admB_ite (b z κ p q i x : ℕ) (hb : 1 ≤ b) (hi : i < 2 ^ b) (hp : p ≤ 1) (hq : q ≤ 1) :
    (if admB b z κ p q i = true then x else 0) =
      (if cls b z κ 0 0 i = true then x else 0) +
      (if q = 0 then (if cls b z κ 0 1 i = true then x else 0) else 0) +
      (if p = 0 then (if cls b z κ 1 0 i = true then x else 0) else 0) +
      (if p = 0 ∧ q = 0 then (if cls b z κ 1 1 i = true then x else 0) else 0) := by
  have h2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
    rw [show e + 1 - 1 = e by omega]; ring
  have ha : top b i ≤ 1 := by
    unfold top
    have : i / 2 ^ (b - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    omega
  have hc : top b ((i + z) % 2 ^ b) ≤ 1 := by
    unfold top
    have hm := Nat.mod_lt (i + z) (show 0 < 2 ^ b by positivity)
    have : (i + z) % 2 ^ b / 2 ^ (b - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    omega
  unfold admB cls
  generalize top b ((i + z) % 2 ^ b) = c at hc
  generalize top b i = a at ha
  generalize ((i + z) / 2 ^ b == κ) = k
  generalize freeB ((i + z) % 2 ^ b) = fr
  interval_cases p <;> interval_cases q <;> interval_cases a <;> interval_cases c <;>
    cases k <;> cases fr <;> simp

/-- **The admissible sum by classes.** -/
theorem adm_sum (b ζ κ κ' p q : ℕ) (hb : 1 ≤ b) (hp : p ≤ 1) (hq : q ≤ 1) (f : ℕ → ℕ) :
    ∑ i ∈ Adm b ζ κ κ' p q, f i =
      Tc b (ζ + κ') κ 0 0 f + (if q = 0 then Tc b (ζ + κ') κ 0 1 f else 0) +
        (if p = 0 then Tc b (ζ + κ') κ 1 0 f else 0) +
        (if p = 0 ∧ q = 0 then Tc b (ζ + κ') κ 1 1 f else 0) := by
  rw [Adm_filter, Finset.sum_filter]
  simp only [Tc_eq]
  have e1 : ∀ (c : Prop) [Decidable c] (g : ℕ → ℕ),
      (if c then ∑ i ∈ F b, g i else 0) = ∑ i ∈ F b, if c then g i else 0 := by
    intro c _ g; split_ifs <;> simp
  rw [e1, e1, e1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact admB_ite b (ζ + κ') κ p q i (f i) hb (mem_F.1 hi).1 hp hq

/-! ## Entries and cells -/

/-- An entry: the four classes `(ti, tj)` as lists of array indices, and the four right sides
`(p, q)`. -/
structure Ent where
  a00 : List ℕ
  a01 : List ℕ
  a10 : List ℕ
  a11 : List ℕ
  r00 : ℕ
  r01 : ℕ
  r10 : ℕ
  r11 : ℕ

def Ent.empty (e : Ent) : Bool :=
  e.a00.isEmpty && e.a01.isEmpty && e.a10.isEmpty && e.a11.isEmpty

def Ent.r (e : Ent) (p q : ℕ) : ℕ :=
  if p = 0 then (if q = 0 then e.r00 else e.r01) else (if q = 0 then e.r10 else e.r11)

/-- The sum of the array entries at the indices of a list. -/
def lookSum (v : Array ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc c => acc + v.getD c 0) 0

theorem lookSum_eq (v : Array ℕ) (L : List ℕ) : lookSum v L = (L.map fun c => v.getD c 0).sum := by
  have : ∀ (L : List ℕ) (a : ℕ),
      L.foldl (fun acc c => acc + v.getD c 0) a = a + (L.map fun c => v.getD c 0).sum := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  rw [lookSum, this, zero_add]

theorem lookSum_append (v : Array ℕ) (L L' : List ℕ) :
    lookSum v (L ++ L') = lookSum v L + lookSum v L' := by
  simp [lookSum_eq]

/-- The four inequalities of an entry against the array `v`. -/
def Ent.ok (den : ℕ) (v : Array ℕ) (e : Ent) : Bool :=
  Nat.ble (den * (lookSum v e.a00 + lookSum v e.a01 + lookSum v e.a10 + lookSum v e.a11)) e.r00 &&
    Nat.ble (den * (lookSum v e.a00 + lookSum v e.a10)) e.r01 &&
    Nat.ble (den * (lookSum v e.a00 + lookSum v e.a01)) e.r10 &&
    Nat.ble (den * lookSum v e.a00) e.r11

theorem Ent.ok_le {den : ℕ} {v : Array ℕ} {e : Ent} (h : e.ok den v = true) (p q : ℕ)
    (hp : p ≤ 1) (hq : q ≤ 1) :
    den * (lookSum v e.a00 + (if q = 0 then lookSum v e.a01 else 0) +
      (if p = 0 then lookSum v e.a10 else 0) +
      (if p = 0 ∧ q = 0 then lookSum v e.a11 else 0)) ≤ e.r p q := by
  simp only [Ent.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  interval_cases p <;> interval_cases q <;> simp [Ent.r] <;> assumption

theorem Ent.zero_of_empty {e : Ent} (h : e.empty = true) (v : Array ℕ) :
    lookSum v e.a00 = 0 ∧ lookSum v e.a01 = 0 ∧ lookSum v e.a10 = 0 ∧ lookSum v e.a11 = 0 := by
  simp only [Ent.empty, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The multiplier classes: free `Pn` with `2^(b+3) ≤ Pn`, `3 Pn < 2^(b+5)`. -/
def pnList (b : ℕ) : List ℕ :=
  ((List.range (2 ^ (b + 3) / 3 + 1)).map (· + 2 ^ (b + 3))).filter freeB

theorem mem_pnList {b Pn : ℕ} (h1 : 2 ^ (b + 3) ≤ Pn) (h2 : 3 * Pn < 2 ^ (b + 3 + 2))
    (hf : Free Pn) : Pn ∈ pnList b := by
  rw [pnList, List.mem_filter, List.mem_map]
  refine ⟨⟨Pn - 2 ^ (b + 3), List.mem_range.2 ?_, by omega⟩, (freeB_iff _).2 hf⟩
  have : (2 : ℕ) ^ (b + 3 + 2) = 4 * 2 ^ (b + 3) := by ring
  omega

theorem getD_ofRange (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    (((List.range n).map f).toArray).getD i 0 = f i := by
  simp [Array.getD, hi]

theorem mem_012 {x : ℕ} (hx : x ≤ 2) : x ∈ [0, 1, 2] := by
  have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

/-- All cells `(X, Pn)`: every entry's four inequalities against the array of the cell. -/
def checkCells (b : ℕ) (es : List Ent) (arr : ℕ → ℕ → Array ℕ) : Bool :=
  let den := 5 ^ b
  (pnList b).all fun Pn => (List.range (2 ^ (b + 3))).all fun X =>
    let v := arr X Pn
    es.all fun e => e.ok den v

theorem checkCells_ok {b : ℕ} {es : List Ent} {arr : ℕ → ℕ → Array ℕ}
    (h : checkCells b es arr = true) {X Pn : ℕ} (hX : X < 2 ^ (b + 3)) (hP1 : 2 ^ (b + 3) ≤ Pn)
    (hP2 : 3 * Pn < 2 ^ (b + 3 + 2)) (hPf : Free Pn) {e : Ent} (he : e ∈ es) :
    e.ok (5 ^ b) (arr X Pn) = true := by
  unfold checkCells at h
  exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h Pn (mem_pnList hP1 hP2 hPf))
    X (List.mem_range.2 hX)) e he

/-! ## Queue certificates -/

/-- The weight `φ κ ζ` read from a table (`1` outside it, and at least `1`). -/
def phiT (t : Array (Array ℕ)) (κ ζ : ℕ) : ℕ := max 1 ((t.getD κ #[]).getD ζ 1)

/-- The least right side of the queue tile inequality at `z = ζ + κ'` over `κ' ≤ 2`. -/
def rminQ (b : ℕ) (t : Array (Array ℕ)) (z κ p q : ℕ) : ℕ :=
  min (8 ^ b * (xiQ p q * phiT t κ (z - 0)))
    (min (8 ^ b * (xiQ p q * phiT t κ (z - 1))) (8 ^ b * (xiQ p q * phiT t κ (z - 2))))

theorem rminQ_le (b : ℕ) (t : Array (Array ℕ)) (ζ κ p q κ' : ℕ) (hκ' : κ' ≤ 2) :
    rminQ b t (ζ + κ') κ p q ≤ 8 ^ b * (xiQ p q * phiT t κ ζ) := by
  have : κ' = 0 ∨ κ' = 1 ∨ κ' = 2 := by omega
  unfold rminQ
  rcases this with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [Nat.add_sub_cancel]))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [Nat.add_sub_cancel]))

/-- Array index of the pair (last output bit `q'`, piece `i`). -/
def codeQ (b z i : ℕ) : ℕ := (i + z) % 2 * 2 ^ b + i

/-- The array of a cell: `ξ(i mod 2, q') · wPush w i` at index `q' 2^b + i`, for free `i`. -/
def arrQ (b : ℕ) (w : ℕ → ℕ) (X Pn : ℕ) : Array ℕ :=
  ((List.range (2 * 2 ^ b)).map fun c =>
    if freeB (c % 2 ^ b) then xiQ (c % 2 ^ b % 2) (c / 2 ^ b) * wPush w b 3 X Pn (c % 2 ^ b)
    else 0).toArray

theorem arrQ_code (b : ℕ) (w : ℕ → ℕ) (X Pn z i : ℕ) (hi : i < 2 ^ b) (hf : freeB i = true) :
    (arrQ b w X Pn).getD (codeQ b z i) 0 = xiQ (i % 2) ((i + z) % 2) * wPush w b 3 X Pn i := by
  have hpos : 0 < 2 ^ b := by positivity
  have hq : (i + z) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hlt : codeQ b z i < 2 * 2 ^ b := by
    unfold codeQ
    have : (i + z) % 2 * 2 ^ b ≤ 1 * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm : codeQ b z i % 2 ^ b = i := by
    unfold codeQ; rw [Nat.mul_add_mod_of_lt hi]
  have hd : codeQ b z i / 2 ^ b = (i + z) % 2 := by
    unfold codeQ
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
  rw [arrQ, getD_ofRange _ _ _ hlt, hm, hd]
  simp only [hf, ite_true]

/-- The entry at `(z, κ)`. -/
def entQ (b : ℕ) (t : Array (Array ℕ)) (z κ : ℕ) : Ent where
  a00 := (clsList b z κ 0 0).map (codeQ b z)
  a01 := (clsList b z κ 0 1).map (codeQ b z)
  a10 := (clsList b z κ 1 0).map (codeQ b z)
  a11 := (clsList b z κ 1 1).map (codeQ b z)
  r00 := rminQ b t z κ 0 0
  r01 := rminQ b t z κ 0 1
  r10 := rminQ b t z κ 1 0
  r11 := rminQ b t z κ 1 1

/-- All nonempty entries. -/
def entsQ (b : ℕ) (t : Array (Array ℕ)) : List Ent :=
  ((List.range (3 * 2 ^ b + 2)).flatMap fun z => [0, 1, 2].map fun κ => entQ b t z κ).filter
    fun e => !e.empty

/-- The queue tile inequality at rate `(8/5)^b` for the table `t`, as a Boolean. -/
def checkQ (b : ℕ) (t : Array (Array ℕ)) : Bool :=
  checkCells b (entsQ b t) (arrQ b (wsum (phiT t)))

theorem lookSum_arrQ (b : ℕ) (w : ℕ → ℕ) (X Pn z κ ti tj : ℕ) :
    lookSum (arrQ b w X Pn) ((clsList b z κ ti tj).map (codeQ b z))
      = Tc b z κ ti tj fun i => xiQ (i % 2) ((i + z) % 2) * wPush w b 3 X Pn i := by
  rw [lookSum_eq, List.map_map, Tc]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨h1, h2⟩ := mem_clsList hi
  exact arrQ_code b w X Pn z i h1 h2

theorem qTile_of_check (b : ℕ) (t : Array (Array ℕ)) (hb : 1 ≤ b) (h : checkQ b t = true) :
    QTile b 3 (phiT t) (8 ^ b) (5 ^ b) := by
  intro X hX Pn hP1 hP2 hPf ζ κ hκ κ' hκ' p hp q hq
  have hf : ∀ i, xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum (phiT t)) b 3 X Pn i
      = (fun i => xiQ (i % 2) ((i + (ζ + κ')) % 2) * wPush (wsum (phiT t)) b 3 X Pn i) i :=
    fun i => by simp only [add_assoc]
  simp only [hf]
  rw [adm_sum b ζ κ κ' p q hb hp hq]
  set z := ζ + κ' with hzdef
  set f := fun i => xiQ (i % 2) ((i + z) % 2) * wPush (wsum (phiT t)) b 3 X Pn i with hfdef
  set e := entQ b t z κ with hedef
  set v := arrQ b (wsum (phiT t)) X Pn with hv
  have h00 : lookSum v e.a00 = Tc b z κ 0 0 f := lookSum_arrQ b _ X Pn z κ 0 0
  have h01 : lookSum v e.a01 = Tc b z κ 0 1 f := lookSum_arrQ b _ X Pn z κ 0 1
  have h10 : lookSum v e.a10 = Tc b z κ 1 0 f := lookSum_arrQ b _ X Pn z κ 1 0
  have h11 : lookSum v e.a11 = Tc b z κ 1 1 f := lookSum_arrQ b _ X Pn z κ 1 1
  rw [← h00, ← h01, ← h10, ← h11]
  by_cases hemp : e.empty = true
  · obtain ⟨z1, z2, z3, z4⟩ := Ent.zero_of_empty hemp v
    rw [z1, z2, z3, z4]
    simp
  by_cases hz : z < 3 * 2 ^ b + 2
  · have hmem : e ∈ entsQ b t := by
      unfold entsQ
      rw [List.mem_filter]
      refine ⟨?_, by simpa using hemp⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨z, hz, κ, mem_012 hκ, rfl⟩
    have hok := Ent.ok_le (checkCells_ok h hX hP1 hP2 hPf hmem) p q hp hq
    refine hok.trans ?_
    have hr : e.r p q = rminQ b t z κ p q := by
      interval_cases p <;> interval_cases q <;> rfl
    rw [hr]
    exact rminQ_le b t ζ κ p q κ' hκ'
  · exfalso
    apply hemp
    have hn : ∀ ti tj, clsList b z κ ti tj = [] := fun ti tj =>
      clsList_nil b z κ ti tj hκ (by omega)
    simp [Ent.empty, hedef, entQ, hn]

/-- Bounds of `wsum` on the pushed range, as a Boolean. -/
def boundsQ (b lo hi : ℕ) (t : Array (Array ℕ)) : Bool :=
  (List.range (2 ^ (b + 1))).all fun ζ =>
    Nat.ble lo (wsum (phiT t) ζ) && Nat.ble (wsum (phiT t) ζ) hi

/-- The queue certificate: bounds and tile inequality. -/
def certQ (b lo hi : ℕ) (t : Array (Array ℕ)) : Bool := boundsQ b lo hi t && checkQ b t

theorem qTileAt_of_cert (b lo hi : ℕ) (t : Array (Array ℕ)) (hb : 1 ≤ b) (hlo : 0 < lo)
    (hr : hi * 4 ^ b ≤ lo * 5 ^ b) (h : certQ b lo hi t = true) : QTileAt b := by
  simp only [certQ, Bool.and_eq_true] at h
  refine ⟨phiT t, fun κ ζ => le_max_left _ _, ⟨lo, hi, hlo, hr, fun ζ hζ => ?_⟩,
    qTile_of_check b t hb h.2⟩
  have := List.all_eq_true.1 h.1 ζ (List.mem_range.2 hζ)
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩

/-! ## Single-piece row certificates -/

/-- The weight `g κ p q ζ` read from a table, clamped to `[1, hi]`. -/
def gT (hi : ℕ) (t : Array (Array (Array ℕ))) (κ p q ζ : ℕ) : ℕ :=
  min hi (max 1 (((t.getD κ #[]).getD (2 * p + q) #[]).getD ζ 1))

/-- Array index of the triple (carry `κ'` from below, last output bit `q'`, piece `i`). -/
def codeR (b ζ κ' i : ℕ) : ℕ := (2 * κ' + (i + (ζ + κ')) % 2) * 2 ^ b + i

/-- The array of a cell: `wPush (g κ' (i mod 2) q') i` at index `(2κ' + q') 2^b + i`, free `i`. -/
def arrR (b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (X Pn : ℕ) : Array ℕ :=
  ((List.range (6 * 2 ^ b)).map fun c =>
    if freeB (c % 2 ^ b) then
      wPush (g (c / 2 ^ b / 2) (c % 2 ^ b % 2) (c / 2 ^ b % 2)) b 3 X Pn (c % 2 ^ b)
    else 0).toArray

theorem arrR_code (b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (X Pn ζ κ' i : ℕ) (hκ' : κ' ≤ 2)
    (hi : i < 2 ^ b) (hf : freeB i = true) :
    (arrR b g X Pn).getD (codeR b ζ κ' i) 0
      = wPush (g κ' (i % 2) ((i + (ζ + κ')) % 2)) b 3 X Pn i := by
  have hpos : 0 < 2 ^ b := by positivity
  have hq : (i + (ζ + κ')) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hlt : codeR b ζ κ' i < 6 * 2 ^ b := by
    unfold codeR
    have : (2 * κ' + (i + (ζ + κ')) % 2) * 2 ^ b ≤ 5 * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm : codeR b ζ κ' i % 2 ^ b = i := by
    unfold codeR; rw [Nat.mul_add_mod_of_lt hi]
  have hd : codeR b ζ κ' i / 2 ^ b = 2 * κ' + (i + (ζ + κ')) % 2 := by
    unfold codeR
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
  have hd1 : (2 * κ' + (i + (ζ + κ')) % 2) / 2 = κ' := by omega
  have hd2 : (2 * κ' + (i + (ζ + κ')) % 2) % 2 = (i + (ζ + κ')) % 2 := by omega
  rw [arrR, getD_ofRange _ _ _ hlt, hm, hd, hd1, hd2]
  simp only [hf, ite_true]

/-- The indices of a class at `ζ`, over the three carries from below. -/
def listR (b ζ κ ti tj : ℕ) : List ℕ :=
  (clsList b (ζ + 0) κ ti tj).map (codeR b ζ 0) ++
    ((clsList b (ζ + 1) κ ti tj).map (codeR b ζ 1) ++
      (clsList b (ζ + 2) κ ti tj).map (codeR b ζ 2))

/-- The entry at `(ζ, κ)`. -/
def entR (b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (ζ κ : ℕ) : Ent where
  a00 := listR b ζ κ 0 0
  a01 := listR b ζ κ 0 1
  a10 := listR b ζ κ 1 0
  a11 := listR b ζ κ 1 1
  r00 := 8 ^ b * g κ 0 0 ζ
  r01 := 8 ^ b * g κ 0 1 ζ
  r10 := 8 ^ b * g κ 1 0 ζ
  r11 := 8 ^ b * g κ 1 1 ζ

/-- All nonempty entries. -/
def entsR (b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) : List Ent :=
  ((List.range (3 * 2 ^ b)).flatMap fun ζ => [0, 1, 2].map fun κ => entR b g ζ κ).filter
    fun e => !e.empty

/-- The row inequality at rate `(8/5)^b` for the table `t` clamped to `[1, hi]`, as a Boolean. -/
def checkR (b hi : ℕ) (t : Array (Array (Array ℕ))) : Bool :=
  checkCells b (entsR b (gT hi t)) (arrR b (gT hi t))

theorem lookSum_arrR (b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (X Pn ζ κ ti tj : ℕ) :
    lookSum (arrR b g X Pn) (listR b ζ κ ti tj)
      = Tc b (ζ + 0) κ ti tj (fun i => wPush (g 0 (i % 2) ((i + (ζ + 0)) % 2)) b 3 X Pn i) +
        (Tc b (ζ + 1) κ ti tj (fun i => wPush (g 1 (i % 2) ((i + (ζ + 1)) % 2)) b 3 X Pn i) +
          Tc b (ζ + 2) κ ti tj (fun i => wPush (g 2 (i % 2) ((i + (ζ + 2)) % 2)) b 3 X Pn i)) := by
  have key : ∀ κ', κ' ≤ 2 →
      lookSum (arrR b g X Pn) ((clsList b (ζ + κ') κ ti tj).map (codeR b ζ κ'))
        = Tc b (ζ + κ') κ ti tj
            (fun i => wPush (g κ' (i % 2) ((i + (ζ + κ')) % 2)) b 3 X Pn i) := by
    intro κ' hκ'
    rw [lookSum_eq, List.map_map, Tc]
    congr 1
    apply List.map_congr_left
    intro i hi
    obtain ⟨h1, h2⟩ := mem_clsList hi
    exact arrR_code b g X Pn ζ κ' i hκ' h1 h2
  rw [listR, lookSum_append, lookSum_append, key 0 (by norm_num), key 1 (by norm_num),
    key 2 (by norm_num)]

theorem comb3 (den r p q : ℕ) (t00 t01 t10 t11 : ℕ → ℕ)
    (h : den * ((t00 0 + (t00 1 + t00 2)) + (if q = 0 then (t01 0 + (t01 1 + t01 2)) else 0) +
      (if p = 0 then (t10 0 + (t10 1 + t10 2)) else 0) +
      (if p = 0 ∧ q = 0 then (t11 0 + (t11 1 + t11 2)) else 0)) ≤ r) :
    den * ∑ κ' ∈ Finset.range 3, (t00 κ' + (if q = 0 then t01 κ' else 0) +
      (if p = 0 then t10 κ' else 0) + (if p = 0 ∧ q = 0 then t11 κ' else 0)) ≤ r := by
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  split_ifs <;> ring

theorem rTile_of_check (b hi : ℕ) (t : Array (Array (Array ℕ))) (hb : 1 ≤ b)
    (h : checkR b hi t = true) : RTile b 3 (gT hi t) (8 ^ b) (5 ^ b) := by
  intro X hX Pn hP1 hP2 hPf ζ κ hκ p hp q hq
  set g := gT hi t with hg
  have hf : ∀ κ' i, wPush (g κ' (i % 2) ((i + ζ + κ') % 2)) b 3 X Pn i
      = (fun i => wPush (g κ' (i % 2) ((i + (ζ + κ')) % 2)) b 3 X Pn i) i :=
    fun κ' i => by simp only [add_assoc]
  simp only [hf]
  simp only [adm_sum b ζ κ _ p q hb hp hq]
  apply comb3
  set e := entR b g ζ κ with hedef
  set v := arrR b g X Pn with hv
  have h00 := lookSum_arrR b g X Pn ζ κ 0 0
  have h01 := lookSum_arrR b g X Pn ζ κ 0 1
  have h10 := lookSum_arrR b g X Pn ζ κ 1 0
  have h11 := lookSum_arrR b g X Pn ζ κ 1 1
  rw [← h00, ← h01, ← h10, ← h11]
  change 5 ^ b * (lookSum v e.a00 + (if q = 0 then lookSum v e.a01 else 0) +
    (if p = 0 then lookSum v e.a10 else 0) + (if p = 0 ∧ q = 0 then lookSum v e.a11 else 0))
    ≤ 8 ^ b * g κ p q ζ
  by_cases hemp : e.empty = true
  · obtain ⟨z1, z2, z3, z4⟩ := Ent.zero_of_empty hemp v
    rw [z1, z2, z3, z4]
    simp
  by_cases hz : ζ < 3 * 2 ^ b
  · have hmem : e ∈ entsR b g := by
      unfold entsR
      rw [List.mem_filter]
      refine ⟨?_, by simpa using hemp⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨ζ, hz, κ, mem_012 hκ, rfl⟩
    have hok := Ent.ok_le (checkCells_ok h hX hP1 hP2 hPf hmem) p q hp hq
    refine hok.trans (le_of_eq ?_)
    interval_cases p <;> interval_cases q <;> rfl
  · exfalso
    apply hemp
    have hn : ∀ κ' ti tj, clsList b (ζ + κ') κ ti tj = [] := fun κ' ti tj =>
      clsList_nil b (ζ + κ') κ ti tj hκ (by omega)
    have hn0 := hn 0
    simp only [add_zero] at hn0
    simp [Ent.empty, hedef, entR, listR, hn, hn0]

theorem rTileAt_of_cert (b hi : ℕ) (t : Array (Array (Array ℕ))) (hb : 1 ≤ b) (hhi : 1 ≤ hi)
    (h : checkR b hi t = true) : RTileAt b :=
  ⟨gT hi t, fun _ _ _ _ => le_min hhi (le_max_left _ _), ⟨hi, fun _ _ _ _ => min_le_left _ _⟩,
    rTile_of_check b hi t hb h⟩

/-! ## The weight tables -/

/-- Queue weights `φ κ ζ` for pieces of `4` bits (`tables8/Q4.json`). -/
def tabQ4 : Array (Array ℕ) := #[
  #[
    40497, 28985, 21618, 20994, 20994, 19896, 18735, 18735, 18735, 13691, 7206, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 6486, 12322, 16862, 16862, 16862, 17348, 18895, 20537, 21618, 28140,
    40497, 40497, 40497, 28985, 21618, 20994, 20994, 19896, 18735, 18735, 18735, 13691, 7206,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 6486, 12322, 16862, 16862, 16862, 17348, 18895, 20537, 21618,
    28140, 40497, 40497, 40497, 28985, 21618, 20994, 20994, 19896, 18735, 18735, 18735, 13691,
    7206, 1002, 1002, 1002, 1002, 1002]]

/-- Queue weights `φ κ ζ` for pieces of `5` bits (`tables8/Q5.json`). -/
def tabQ5 : Array (Array ℕ) := #[
  #[
    11149, 7891, 5837, 5837, 5837, 5219, 5764, 5764, 5764, 4213, 3891, 3891, 3891, 3697, 5285,
    5285, 5285, 3697, 2788, 2649, 2230, 1394, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1129, 2007, 2384, 2509, 3233, 4757,
    4757, 4757, 3327, 3502, 3502, 3502, 3973, 5436, 5436, 5436, 5094, 5837, 5837, 5837, 7734,
    11149, 11149, 11149, 7891, 5837, 5837, 5837, 5219, 5764, 5764, 5764, 4213, 3891, 3891, 3891,
    3697, 5285, 5285, 5285, 3697, 2788, 2649, 2230, 1394, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1129, 2007, 2384, 2509,
    3233, 4757, 4757, 4757, 3327, 3502, 3502, 3502, 3973, 5436, 5436, 5436, 5094, 5837, 5837,
    5837, 7734, 11149, 11149, 11149, 7891, 5837, 5837, 5837, 5219, 5764, 5764, 5764, 4213, 3891,
    3891, 3891, 3697, 5285, 5285, 5285, 3697, 2788, 2649, 2230, 1394, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002]]

/-- Queue weights `φ κ ζ` for pieces of `6` bits (`tables8/Q6.json`). -/
def tabQ6 : Array (Array ℕ) := #[
  #[
    7240, 5141, 3586, 3487, 3441, 2914, 3917, 3917, 3917, 2863, 2594, 2594, 2594, 2604, 3839,
    3839, 3839, 2682, 2284, 2284, 2260, 1909, 2612, 2612, 2612, 1909, 1729, 1729, 1729, 2335,
    3330, 3330, 3330, 2382, 1729, 1729, 1729, 1556, 1592, 1592, 1592, 1164, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1047, 1433, 1433, 1433, 1365, 1556, 1556, 1556, 2101,
    2997, 2997, 2997, 2144, 1556, 1556, 1556, 1718, 2351, 2351, 2351, 1718, 2034, 2098, 2098,
    2384, 3512, 3512, 3512, 2455, 2594, 2594, 2594, 2863, 3917, 3917, 3917, 2863, 3441, 3558,
    3586, 5023, 7240, 7240, 7240, 5141, 3586, 3487, 3441, 2914, 3917, 3917, 3917, 2863, 2594,
    2594, 2594, 2604, 3839, 3839, 3839, 2682, 2284, 2284, 2260, 1909, 2612, 2612, 2612, 1909,
    1729, 1729, 1729, 2335, 3330, 3330, 3330, 2382, 1729, 1729, 1729, 1556, 1592, 1592, 1592,
    1164, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1047, 1433, 1433, 1433, 1365,
    1556, 1556, 1556, 2101, 2997, 2997, 2997, 2144, 1556, 1556, 1556, 1718, 2351, 2351, 2351,
    1718, 2034, 2098, 2098, 2384, 3512, 3512, 3512, 2455, 2594, 2594, 2594, 2863, 3917, 3917,
    3917, 2863, 3441, 3558, 3586, 5023, 7240, 7240, 7240, 5141, 3586, 3487, 3441, 2914, 3917,
    3917, 3917, 2863, 2594, 2594, 2594, 2604, 3839, 3839, 3839, 2682, 2284, 2284, 2260, 1909,
    2612, 2612, 2612, 1909, 1729, 1729, 1729, 2335, 3330, 3330, 3330, 2382, 1729, 1729, 1729,
    1556, 1592, 1592, 1592, 1164, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]]

/-- Queue weights `φ κ ζ` for pieces of `7` bits (`tables8/Q7.json`). -/
def tabQ7 : Array (Array ℕ) := #[
  #[
    5643, 4024, 2754, 2689, 2689, 2246, 2809, 2809, 2809, 2053, 1814, 1873, 1873, 2067, 3051,
    3051, 3051, 2130, 1836, 1836, 1814, 1470, 2012, 2012, 2012, 1470, 1499, 1499, 1499, 2048,
    2932, 2932, 2932, 2090, 1499, 1499, 1499, 1346, 1841, 1841, 1841, 1346, 1209, 1249, 1249,
    1378, 2034, 2034, 2034, 1420, 1224, 1224, 1209, 1010, 1341, 1341, 1341, 1002, 1209, 1249,
    1251, 1757, 2547, 2547, 2547, 1799, 1251, 1224, 1209, 1010, 1341, 1341, 1341, 1002, 1002,
    1002, 1002, 1002, 1219, 1219, 1219, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1097, 1097, 1097, 1002, 1002, 1002, 1002, 1002, 1207, 1207, 1207, 1002, 1089, 1124,
    1126, 1581, 2293, 2293, 2293, 1619, 1126, 1102, 1089, 1002, 1207, 1207, 1207, 1002, 1089,
    1124, 1124, 1240, 1831, 1831, 1831, 1278, 1102, 1102, 1089, 1211, 1657, 1657, 1657, 1211,
    1354, 1354, 1354, 1843, 2639, 2639, 2639, 1881, 1354, 1354, 1354, 1470, 2012, 2012, 2012,
    1470, 1814, 1873, 1873, 2067, 3051, 3051, 3051, 2130, 1836, 1836, 1814, 2053, 2809, 2809,
    2809, 2170, 2689, 2710, 2754, 3936, 5643, 5643, 5643, 4024, 2754, 2689, 2689, 2246, 2809,
    2809, 2809, 2053, 1814, 1873, 1873, 2067, 3051, 3051, 3051, 2130, 1836, 1836, 1814, 1470,
    2012, 2012, 2012, 1470, 1499, 1499, 1499, 2048, 2932, 2932, 2932, 2090, 1499, 1499, 1499,
    1346, 1841, 1841, 1841, 1346, 1209, 1249, 1249, 1378, 2034, 2034, 2034, 1420, 1224, 1224,
    1209, 1010, 1341, 1341, 1341, 1002, 1209, 1249, 1251, 1757, 2547, 2547, 2547, 1799, 1251,
    1224, 1209, 1010, 1341, 1341, 1341, 1002, 1002, 1002, 1002, 1002, 1219, 1219, 1219, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
  #[
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1097, 1097, 1097, 1002, 1002, 1002,
    1002, 1002, 1207, 1207, 1207, 1002, 1089, 1124, 1126, 1581, 2293, 2293, 2293, 1619, 1126,
    1102, 1089, 1002, 1207, 1207, 1207, 1002, 1089, 1124, 1124, 1240, 1831, 1831, 1831, 1278,
    1102, 1102, 1089, 1211, 1657, 1657, 1657, 1211, 1354, 1354, 1354, 1843, 2639, 2639, 2639,
    1881, 1354, 1354, 1354, 1470, 2012, 2012, 2012, 1470, 1814, 1873, 1873, 2067, 3051, 3051,
    3051, 2130, 1836, 1836, 1814, 2053, 2809, 2809, 2809, 2170, 2689, 2710, 2754, 3936, 5643,
    5643, 5643, 4024, 2754, 2689, 2689, 2246, 2809, 2809, 2809, 2053, 1814, 1873, 1873, 2067,
    3051, 3051, 3051, 2130, 1836, 1836, 1814, 1470, 2012, 2012, 2012, 1470, 1499, 1499, 1499,
    2048, 2932, 2932, 2932, 2090, 1499, 1499, 1499, 1346, 1841, 1841, 1841, 1346, 1209, 1249,
    1249, 1378, 2034, 2034, 2034, 1420, 1224, 1224, 1209, 1010, 1341, 1341, 1341, 1002, 1209,
    1249, 1251, 1757, 2547, 2547, 2547, 1799, 1251, 1224, 1209, 1010, 1341, 1341, 1341, 1002,
    1002, 1002, 1002, 1002, 1219, 1219, 1219, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]]

/-- Row weights `g κ p q ζ` (index `2p + q`) for rows of `3` bits (`tables8/R3.json`). -/
def tabR3 : Array (Array (Array ℕ)) := #[
  #[
    #[
      6117, 4873, 4348, 4338, 2376, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      3946, 2610, 1494, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      4190, 4628, 4348, 4338, 2376, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      3946, 2610, 1494, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 2390, 4338, 3946, 4838, 6080, 8686, 6117, 4873, 4348, 4338, 2376, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 2390, 4338, 3946, 4593, 4190, 6076, 3946, 2610, 1494, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 2610, 3946, 6076, 4190, 4628, 4348, 4338, 2376, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 2610, 3946, 6076, 3946, 2610, 1494, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 2390, 4338, 3946, 4838, 6080,
      8686, 6117, 4873, 4348, 4338, 2376, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 2390, 4338, 3946, 4593, 4190,
      6076, 3946, 2610, 1494, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 2610, 3946,
      6076, 4190, 4628, 4348, 4338, 2376, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 2610, 3946,
      6076, 3946, 2610, 1494, 1002, 1002, 1002, 1002, 1002]]]

/-- Row weights `g κ p q ζ` (index `2p + q`) for rows of `4` bits (`tables8/R4.json`). -/
def tabR4 : Array (Array (Array ℕ)) := #[
  #[
    #[
      4245, 3117, 2679, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      2837, 2405, 2526, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1145, 1750, 2668, 1903, 2252, 2341, 3081, 2516, 3372, 4219,
      5498, 4245, 3117, 2679, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1145, 1750, 2668, 1903, 2252, 2341, 3081, 2341, 2405, 2679,
      3730, 2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1867, 1750, 2252, 2679,
      3730, 2837, 2405, 2526, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1867, 1750, 2252, 2679,
      3730, 2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1145, 1750, 2668, 1903, 2252, 2341, 3081, 2516, 3372,
      4219, 5498, 4245, 3117, 2679, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1145, 1750, 2668, 1903, 2252, 2341, 3081, 2341, 2405,
      2679, 3730, 2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1867, 1750, 2252,
      2679, 3730, 2837, 2405, 2526, 3081, 2526, 2252, 1903, 2668, 1921, 1145, 1002, 1002, 1002,
      1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1867, 1750, 2252,
      2679, 3730, 2837, 2252, 1750, 1867, 1145, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002]]]

/-- Row weights `g κ p q ζ` (index `2p + q`) for rows of `5` bits (`tables8/R5.json`). -/
def tabR5 : Array (Array (Array ℕ)) := #[
  #[
    #[
      3339, 2584, 2100, 2275, 1710, 1698, 1753, 2271, 1787, 1602, 1368, 1615, 1273, 1290, 1368,
      1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      2159, 1698, 1375, 1615, 1368, 1602, 1753, 2271, 1787, 1602, 1368, 1615, 1273, 1290, 1368,
      1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1195, 1368,
      1959, 1368, 1290, 1273, 1615, 1368, 1602, 1753, 2271, 1753, 1698, 1713, 2275, 2142, 2594,
      3298, 4171, 3339, 2584, 2100, 2275, 1710, 1698, 1753, 2271, 1787, 1602, 1368, 1615, 1273,
      1290, 1368, 1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1195, 1368,
      1959, 1368, 1290, 1273, 1615, 1368, 1602, 1753, 2271, 1753, 1602, 1368, 1615, 1368, 1698,
      2098, 2856, 2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1371, 1023, 1195, 1273, 1615, 1368, 1698,
      2098, 2856, 2159, 1698, 1375, 1615, 1368, 1602, 1753, 2271, 1787, 1602, 1368, 1615, 1273,
      1290, 1368, 1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1371, 1023, 1195, 1273, 1615, 1368, 1698,
      2098, 2856, 2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1195, 1368, 1959, 1368, 1290, 1273, 1615, 1368, 1602, 1753, 2271, 1753, 1698, 1713, 2275,
      2142, 2594, 3298, 4171, 3339, 2584, 2100, 2275, 1710, 1698, 1753, 2271, 1787, 1602, 1368,
      1615, 1273, 1290, 1368, 1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1195, 1368, 1959, 1368, 1290, 1273, 1615, 1368, 1602, 1753, 2271, 1753, 1602, 1368, 1615,
      1368, 1698, 2098, 2856, 2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1371, 1023, 1195, 1273, 1615,
      1368, 1698, 2098, 2856, 2159, 1698, 1375, 1615, 1368, 1602, 1753, 2271, 1787, 1602, 1368,
      1615, 1273, 1290, 1368, 1959, 1474, 1195, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1371, 1023, 1195, 1273, 1615,
      1368, 1698, 2098, 2856, 2159, 1698, 1375, 1615, 1273, 1195, 1023, 1371, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002]]]

/-- Row weights `g κ p q ζ` (index `2p + q`) for rows of `6` bits (`tables8/R6.json`). -/
def tabR6 : Array (Array (Array ℕ)) := #[
  #[
    #[
      2886, 2213, 1864, 1920, 1575, 1469, 1467, 1767, 1398, 1161, 1027, 1252, 1127, 1237, 1440,
      1839, 1466, 1237, 1127, 1252, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1002, 1002, 1002,
      1163, 1595, 1235, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002, 1002, 1002, 1002, 1002,
      1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002, 1252, 1127, 1237, 1440,
      1839, 1466, 1237, 1127, 1252, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1002, 1002, 1002,
      1163, 1595, 1235, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002, 1002, 1002, 1002, 1002,
      1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1163, 1595, 1163, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1252, 1127,
      1237, 1440, 1839, 1440, 1237, 1127, 1252, 1012, 1161, 1408, 1767, 1467, 1446, 1570, 1920,
      1854, 2219, 2882, 3529, 2886, 2213, 1864, 1920, 1575, 1469, 1467, 1767, 1398, 1161, 1027,
      1252, 1127, 1237, 1440, 1839, 1466, 1237, 1127, 1252, 1002, 1002, 1002, 1269, 1002, 1002,
      1002, 1002, 1002, 1002, 1163, 1595, 1235, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1163, 1595, 1163, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1252, 1127,
      1237, 1440, 1839, 1440, 1237, 1127, 1252, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1252,
      1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002,
      1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1252,
      1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002,
      1252, 1127, 1237, 1440, 1839, 1466, 1237, 1127, 1252, 1002, 1002, 1002, 1269, 1002, 1002,
      1002, 1002, 1002, 1002, 1163, 1595, 1235, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002, 1002, 1002, 1252,
      1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002, 1269, 1012, 1002, 1002,
      1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1163, 1595, 1163, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002,
      1002, 1002, 1252, 1127, 1237, 1440, 1839, 1440, 1237, 1127, 1252, 1012, 1161, 1408, 1767,
      1467, 1446, 1570, 1920, 1854, 2219, 2882, 3529, 2886, 2213, 1864, 1920, 1575, 1469, 1467,
      1767, 1398, 1161, 1027, 1252, 1127, 1237, 1440, 1839, 1466, 1237, 1127, 1252, 1002, 1002,
      1002, 1269, 1002, 1002, 1002, 1002, 1002, 1002, 1163, 1595, 1235, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1163, 1595, 1163, 1002, 1002, 1002, 1002, 1002, 1002, 1269, 1002,
      1002, 1002, 1252, 1127, 1237, 1440, 1839, 1440, 1237, 1127, 1252, 1002, 1002, 1002, 1269,
      1002, 1002, 1002, 1252, 1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002,
      1269, 1012, 1002, 1002, 1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1269,
      1002, 1002, 1002, 1252, 1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002,
      1269, 1012, 1002, 1002, 1252, 1127, 1237, 1440, 1839, 1466, 1237, 1127, 1252, 1002, 1002,
      1002, 1269, 1002, 1002, 1002, 1002, 1002, 1002, 1163, 1595, 1235, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1269,
      1002, 1002, 1002, 1252, 1186, 1462, 1830, 2347, 1863, 1462, 1189, 1252, 1002, 1002, 1002,
      1269, 1012, 1002, 1002, 1002, 1002, 1002, 1002, 1087, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]]]

/-- Row weights `g κ p q ζ` (index `2p + q`) for rows of `7` bits (`tables8/R7.json`). -/
def tabR7 : Array (Array (Array ℕ)) := #[
  #[
    #[
      2704, 2030, 1719, 1726, 1446, 1321, 1372, 1599, 1336, 1097, 1013, 1139, 1017, 1066, 1244,
      1516, 1255, 1026, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028,
      1310, 1649, 1344, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1067, 1382, 1117, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028,
      1310, 1649, 1344, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1067, 1382, 1117, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1067, 1382, 1067, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002,
      1002, 1002, 1002, 1028, 1310, 1649, 1310, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002,
      1002, 1002, 1002, 1002, 1029, 1244, 1516, 1244, 1063, 1016, 1139, 1011, 1099, 1334, 1599,
      1373, 1317, 1448, 1726, 1716, 2030, 2694, 3217, 2704, 2030, 1719, 1726, 1446, 1321, 1372,
      1599, 1336, 1097, 1013, 1139, 1017, 1066, 1244, 1516, 1255, 1026, 1002, 1002, 1002, 1002,
      1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028, 1310, 1649, 1344, 1028, 1002, 1002, 1002,
      1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1067, 1382, 1117, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1067, 1382, 1067, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002,
      1002, 1002, 1002, 1028, 1310, 1649, 1310, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044,
      1002, 1002, 1002, 1135, 1088, 1318, 1690, 2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002,
      1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044,
      1002, 1002, 1002, 1135, 1088, 1318, 1690, 2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002,
      1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028, 1310, 1649, 1344, 1028, 1002, 1002, 1002,
      1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1067, 1382, 1117, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044,
      1002, 1002, 1002, 1135, 1088, 1318, 1690, 2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002,
      1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]],
  #[
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1067, 1382, 1067, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028, 1310, 1649, 1310,
      1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1029, 1244, 1516,
      1244, 1063, 1016, 1139, 1011, 1099, 1334, 1599, 1373, 1317, 1448, 1726, 1716, 2030, 2694,
      3217, 2704, 2030, 1719, 1726, 1446, 1321, 1372, 1599, 1336, 1097, 1013, 1139, 1017, 1066,
      1244, 1516, 1255, 1026, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002,
      1028, 1310, 1649, 1344, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1067, 1382, 1117, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1067, 1382, 1067, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1028, 1310, 1649, 1310,
      1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1135, 1088, 1318, 1690,
      2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1135, 1088, 1318, 1690,
      2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002,
      1028, 1310, 1649, 1344, 1028, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1067, 1382, 1117, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
    #[
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1085,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1135, 1088, 1318, 1690,
      2094, 1727, 1318, 1096, 1135, 1002, 1002, 1002, 1044, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1085, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
      1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002]]]


/-! ## The certificates -/

theorem certQ_4 : certQ 4 22541 42501 tabQ4 = true := by native_decide
theorem certQ_5 : certQ 5 6344 13153 tabQ5 = true := by native_decide
theorem certQ_6 : certQ 6 3884 9244 tabQ6 = true := by native_decide
theorem certQ_7 : certQ 7 3006 7647 tabQ7 = true := by native_decide

theorem certR_3 : checkR 3 8686 tabR3 = true := by native_decide
theorem certR_4 : checkR 4 5498 tabR4 = true := by native_decide
theorem certR_5 : checkR 5 4171 tabR5 = true := by native_decide
theorem certR_6 : checkR 6 3529 tabR6 = true := by native_decide
theorem certR_7 : checkR 7 3217 tabR7 = true := by native_decide

/-- **Queue certificates** for pieces of `4, 5, 6, 7` bits at rate `(8/5)^b`: weights `φ ≥ 1`,
`wsum φ` in `[lo, hi]` on `[0, 2^(b+1))` with `hi / lo ≤ (5/4)^b`
(`[22541, 42501]`, `[6344, 13153]`, `[3884, 9244]`, `[3006, 7647]`), and the tile inequality over
every cell of precision `3`. -/
@[blueprint (title := "Queue tile certificates at rate (8/5)^b for b = 4, 5, 6, 7 (native_decide)")]
theorem qTileAt_cert (b : ℕ) (h4 : 4 ≤ b) (h7 : b ≤ 7) : QTileAt b := by
  have hb : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases hb with rfl | rfl | rfl | rfl
  · exact qTileAt_of_cert 4 22541 42501 tabQ4 (by norm_num) (by norm_num) (by norm_num) certQ_4
  · exact qTileAt_of_cert 5 6344 13153 tabQ5 (by norm_num) (by norm_num) (by norm_num) certQ_5
  · exact qTileAt_of_cert 6 3884 9244 tabQ6 (by norm_num) (by norm_num) (by norm_num) certQ_6
  · exact qTileAt_of_cert 7 3006 7647 tabQ7 (by norm_num) (by norm_num) (by norm_num) certQ_7

/-- **Single-piece row certificates** for rows of `3, 4, 5, 6, 7` bits at rate `(8/5)^b`: weights
in `[1, hi]` (`hi = 8686, 5498, 4171, 3529, 3217`) and the row inequality over every cell of
precision `3`. -/
@[blueprint (title := "Single-piece row certificates at rate (8/5)^b for b = 3 to 7 (native_decide)")]
theorem rTileAt_cert (b : ℕ) (h3 : 3 ≤ b) (h7 : b ≤ 7) : RTileAt b := by
  have hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact rTileAt_of_cert 3 8686 tabR3 (by norm_num) (by norm_num) certR_3
  · exact rTileAt_of_cert 4 5498 tabR4 (by norm_num) (by norm_num) certR_4
  · exact rTileAt_of_cert 5 4171 tabR5 (by norm_num) (by norm_num) certR_5
  · exact rTileAt_of_cert 6 3529 tabR6 (by norm_num) (by norm_num) certR_6
  · exact rTileAt_of_cert 7 3217 tabR7 (by norm_num) (by norm_num) certR_7

end NormalNumbers.BorelClass.TopQueue
