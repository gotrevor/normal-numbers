/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveStageSpliceWalk

/-!
# The shortest legal walk to the last cycle, and the spine

Read `FiveStageSpliceWalk.lean`.

* `arc1 .. arc4`, `lap1 .. lap3`, `t1 .. t3`, `pieces` (kernel): shortest entry-to-exit arcs and
  rotated laps of the interior cycles.
* `spine`, **`spine_legal`**: `arc1 lap1^a arc2 lap2^b arc3 lap3^c arc4 C4^d` is a legal walk from
  zero to `s4`.
* `distance`, `distance_le`, **`shortest`**: `43` bits is the minimum length of any legal walk from
  zero to `s4`, attained by `spine 0 0 0 0`.
* `canonical_length`, **`literal_counterexample`**: `spine 0 0 0 0` is no `walk a b c d`.
* **`spine_value`**: the spine's value, with crossing coefficients `(−6150371/2^18, −535/2^30,
  −1165/2^31, −101805/2^43)/(15 · 8191)`.
* **`canonical_eq`**: `walk a b c d = spine (a + 1) (b + 1) (c + 1) d`.

**Weight.**  The canonical walk is the spine with one extra lap on each interior cycle.  Normal
forms for all legal walks are not proved here, and families with a fixed interior dwell can merge
crossing exponents (for `c = 0` the first two coefficients combine), which the strict-exponent
contact theorems do not cover.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveStageMinimalSpine
open FiveCycleTriple FiveCycleLift FiveStageExactSplice FiveStageSpliceWalk

def arc1 := bits 9 131
def arc2 := bits 4 5
def arc3 := bits 1 0
def arc4 := bits 29 500976999
def lap1 := bits 13 2109
def lap2 := bits 2 1
def lap3 := bits 13 1383
def t1 : TS := ⟨11,0,14,0,17,0⟩
def t2 : TS := ⟨14,0,18,0,22,0⟩
def t3 : TS := ⟨7,0,9,0,11,0⟩

theorem pieces : FromTo zeroT t1 arc1 ∧ FromTo t1 t1 lap1 ∧ FromTo t1 t2 arc2 ∧
    FromTo t2 t2 lap2 ∧ FromTo t2 t3 arc3 ∧ FromTo t3 t3 lap3 ∧
    FromTo t3 s4 arc4 ∧ FromTo s4 s4 C4 := by decide +kernel

def spine (a b c d : ℕ) := arc1++rep lap1 a++arc2++rep lap2 b++arc3++rep lap3 c++arc4++rep C4 d

theorem spine_legal (a b c d : ℕ) : FromTo zeroT s4 (spine a b c d) := by
  obtain ⟨p,i,q,j,r,k,s,l⟩ := pieces
  exact append (append (append (append (append (append (append p (repeat_loop i a)) q)
    (repeat_loop j b)) r) (repeat_loop k c)) s) (repeat_loop l d)

def distance (s : TS) : ℕ := ([
    0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 10, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 15,
    16, 16, 16, 17, 17, 18, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27,
    28, 28, 29, 30, 31, 32, 33, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 42, 43
    ] : List ℕ).getD (closure.idxOf s) 0

private theorem certificate : distance zeroT=0 ∧ distance s4=43 ∧
    ∀ t ∈ closure, ∀ u ∈ succsT t, distance u ≤ distance t+1 := by decide +kernel

theorem distance_le {s : TS} {bs : List ℕ} (hs : s ∈ closure) (h : WalkT s bs) :
    distance (endT s bs) ≤ distance s + bs.length := by
  induction bs generalizing s with
  | nil => simp [endT]
  | cons y ys ih =>
    have edge := h.1.2
    have next := ih (succ_closure hs edge) h.2
    have step := certificate.2.2 s hs _ edge
    change distance (endT (stepT s y) ys) ≤ distance s + (ys.length+1)
    omega

theorem shortest : (spine 0 0 0 0).length=43 ∧ FromTo zeroT s4 (spine 0 0 0 0) ∧
    ∀ w, FromTo zeroT s4 w → 43 ≤ w.length := by
  refine ⟨by decide,spine_legal _ _ _ _,?_⟩
  intro w h
  have dist := distance_le (s:=zeroT) (by decide) h.1
  simpa only [h.2,certificate.1,certificate.2.1,zero_add] using dist

private theorem lengths (w : List ℕ) (n : ℕ) : (rep w n).length=w.length*n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,ih,Nat.mul_succ]

theorem canonical_length (a b c d : ℕ) :
    (walk a b c d).length=71+13*a+2*b+13*c+4*d := by
  simp only [FiveStageSpliceWalk.walk,List.length_append,lengths]
  change 21+13*a+6+2*b+14+13*c+30+4*d=_
  omega

theorem literal_counterexample (a b c d : ℕ) : spine 0 0 0 0 ≠ walk a b c d := by
  intro h
  have e := congrArg List.length h
  rw [shortest.1,canonical_length] at e
  omega

theorem spine_value (a b c d : ℕ) :
    read 0 (spine a b c d)=14/15+(
        (-6150371/2^18)*scale 4 d
        +(-535/2^30)*scale 4 d*scale 13 c
        +(-1165/2^31)*scale 4 d*scale 13 c*scale 2 b
        +(-101805/2^43)*scale 4 d*scale 13 c*scale 2 b*scale 13 a)/(15*8191) := by
  unfold spine
  simp only [read_append,read_rep]
  change laps 4 14 d (block 29 500976999
    (laps 13 1383 c (block 1 0 (laps 2 1 b (block 4 5
    (laps 13 2109 a (block 9 131 0)))))))=_
  rw [laps_eq 4 14 _ _ (14/15) (by norm_num [block]),
      laps_eq 13 1383 _ _ (1383/8191) (by norm_num [block]),
      laps_eq 2 1 _ _ (1/3) (by norm_num [block]),
      laps_eq 13 2109 _ _ (2109/8191) (by norm_num [block])]
  unfold block scale
  ring

private theorem rotate_rep {p u v : List ℕ} (h : p++v=u++p) (n : ℕ) :
    p++rep v n=rep u n++p := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    calc
      _ = (p++rep v n)++v := (List.append_assoc _ _ _).symm
      _ = (rep u n++p)++v := by rw [ih]
      _ = rep u n++(u++p) := by rw [List.append_assoc,h]
      _ = _ := (List.append_assoc _ _ _).symm

private theorem move {old new u v p q B arc : List ℕ} (n : ℕ) (start : old=new++p)
    (rotate : p++v=u++p) (finish : p++B=u++arc++q) :
    old++rep v n++B=new++rep u (n+1)++arc++q := by
  rw [start]
  calc
    _ = new++((p++rep v n)++B) := by simp only [List.append_assoc]
    _ = new++(rep u n++(p++B)) := by rw [rotate_rep rotate,List.append_assoc]
    _ = _ := by rw [finish]; simp only [rep,List.append_assoc]

/-- The original choice of entry phases requires one extra lap on each interior cycle. -/
theorem canonical_eq (a b c d : ℕ) :
    FiveStageSpliceWalk.walk a b c d=spine (a+1) (b+1) (c+1) d := by
  let g1 := lap1.take 12
  let g2 := lap2.take 1
  let g3 := lap3.take 12
  have first := move (old:=B1) (new:=arc1) (u:=lap1) (v:=C1) (p:=g1) (q:=g2)
    (B:=B2) (arc:=arc2) a (by decide) (by decide) (by decide)
  have second := move (u:=lap2) (v:=C2) (q:=g3) (B:=B3) (arc:=arc3) b first
    (by decide) (by decide)
  have third := move (u:=lap3) (v:=C3) (q:=[]) (B:=B4) (arc:=arc4) c second
    (by decide) (by decide)
  simp only [List.append_nil] at third
  exact congrArg (fun w => w++rep C4 d) third

end NormalNumbers.SqrtTwoRoutes.FiveStageMinimalSpine
