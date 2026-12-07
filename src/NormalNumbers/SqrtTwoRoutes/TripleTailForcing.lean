/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleTailCatalog
import NormalNumbers.SqrtTwoRoutes.OneTwentyOneSharp

/-!
# Which multipliers inherit eventual avoidance from `{25, 31, 49}`

Read `TripleTailCatalog.lean` and `OneTwentyOneSharp.lean`.

* `Inherits`: for every real `x`, if `25x, 31x, 49x` eventually avoid `11`, so does `m x`.
* `test`: no catalogued phase lands in `[3/4, 1)` after multiplication by `m`.
* `phase_clear`, **`survivor_iff`**: the triple is eventually clear iff the doubling orbit reaches a
  catalogued phase.
* **`exact_test`**: `Inherits m ↔ test m`, for every natural `m`; `periodic`: modulo `951855`.
* **`first_five`**: the odd inheriting multipliers up to `589` are exactly `25, 31, 49, 121, 589`.

**Weight.**  An exact classification of eventual word implication from the triple; it does not
assert preservation of the chain rank, and it is not a normality statement.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleTailForcing
open NormalNumbers OneTwentyOneCells OneTwentyOneForcing TripleTailCatalog

/-- A multiplier inherits eventual avoidance from the triple 25,31,49 for every real x. -/
def Inherits (m : ℕ) : Prop :=
  ∀ (x : ℝ) (N : ℕ), (∀ n ≥ N, clear x n) →
    ∃ M ≥ N, ∀ j ≥ M, ¬OccursAt 2 ((m:ℝ)*x) [1,1] j

def test (m : ℕ) : Prop := ∀ r ∈ phases, 4*((m*r)%den) < 3*den
instance (m : ℕ) : Decidable (test m) := inferInstanceAs (Decidable (∀ r ∈ phases, _))

private theorem phase_data : (∀ r ∈ phases, (2*r)%den ∈ phases) ∧
    test 25 ∧ test 31 ∧ test 49 ∧ 2^220%den=1 := by decide +kernel

private theorem data_at (m j r : ℕ) (x : ℝ) (h : z x j=(r:ℝ)/den) :
    OccursAt 2 ((m:ℝ)*x) [1,1] j ↔ 3*den ≤ 4*((m*r)%den) := by
  have e : (2:ℝ)^j*(m*x)=m*(r/den)+((m:ℤ)*⌊(2:ℝ)^j*x⌋:ℤ) := by
    rw [←h]; simp only [z,Int.fract,Int.cast_mul,Int.cast_natCast]; ring
  have h0 : OccursAt 2 ((m:ℝ)*x) [1,1] j ↔ OccursAt 2 ((m:ℝ)*((r:ℝ)/den)) [1,1] 0 := by
    rw [HoleEntropyWall.occurs11_iff,HoleEntropyWall.occurs11_iff,e,Int.fract_add_intCast,pow_zero,
      one_mul]
  rw [h0,OneTwentyOneSharp.word _ _ _ _ (by decide)]
  simp [OneTwentyOneSharp.yes]

private theorem phase_shift (r j : ℕ) :
    z ((r:ℝ)/den) j=(((2^j*r)%den:ℕ):ℝ)/den := by
  unfold z; rw [←Int.fract_div_natCast_eq_div_natCast_mod]; push_cast; congr 1; ring

private theorem orbit_closed {r : ℕ} (hr : r ∈ phases) (j : ℕ) : 2^j*r%den ∈ phases := by
  have lt (r : ℕ) (h : r ∈ phases) : r < den := by
    exact (by decide +kernel : ∀ s ∈ phases, s < den) r h
  induction j with
  | zero => simpa [Nat.mod_eq_of_lt (lt r hr)] using hr
  | succ j ih =>
    have id : 2^(j+1)*r%den=2*(2^j*r%den)%den := by
      rw [pow_succ,show 2^j*2*r=2*(2^j*r) by ring,Nat.mul_mod 2 (2^j*r)]
      conv_rhs => rw [Nat.mul_mod]
      simp only [Nat.mod_mod]
    exact id ▸ phase_data.1 _ ih

theorem phase_clear {r : ℕ} (hr : r ∈ phases) (j : ℕ) : clear ((r:ℝ)/den) j := by
  have h (m : ℕ) (hm : test m) : ¬OccursAt 2 ((m:ℝ)*(r/den)) [1,1] j := by
    rw [data_at _ _ _ _ (phase_shift r j)]
    exact not_le.mpr (hm _ (orbit_closed hr j))
  obtain ⟨_,a,b,c,_⟩ := phase_data
  exact ⟨by simpa only [Nat.cast_ofNat] using h 25 a,by simpa only [Nat.cast_ofNat] using h 31 b,
    by simpa only [Nat.cast_ofNat] using h 49 c⟩

theorem survivor_iff (x : ℝ) :
    (∃ N, ∀ j ≥ N, clear x j) ↔ ∃ M, ∃ r ∈ phases, z x M=(r:ℝ)/den := by
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨M,_,hm⟩ := tail x N h
    exact ⟨M,hm M le_rfl⟩
  · rintro ⟨M,r,hr,h⟩
    refine ⟨M,?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    have v : z x (M+k)=(((2^k*r)%den:ℕ):ℝ)/den := by
      change Int.fract (2^(M+k)*x)=_
      rw [HoleEntropyWall.orb_add]
      change Int.fract (2^k*z x M)=_
      rw [h]; exact phase_shift r k
    have a (m : ℕ) (ht : test m) : ¬OccursAt 2 ((m:ℝ)*x) [1,1] (M+k) := by
      rw [data_at _ _ _ _ v]
      exact not_le.mpr (ht _ (orbit_closed hr k))
    obtain ⟨_,t1,t2,t3,_⟩ := phase_data
    exact ⟨by simpa only [Nat.cast_ofNat] using a 25 t1,
      by simpa only [Nat.cast_ofNat] using a 31 t2,
      by simpa only [Nat.cast_ofNat] using a 49 t3⟩

theorem exact_test (m : ℕ) : Inherits m ↔ test m := by
  constructor
  · intro inherit r hr
    obtain ⟨M,_,h⟩ := inherit ((r:ℝ)/den) 0 (fun j _ => phase_clear hr j)
    have rep : 2^(220*M)%den=1 := by rw [pow_mul,Nat.pow_mod,phase_data.2.2.2.2]; simp [den]
    have shift : 2^(220*M)*r%den=r := by
      rw [Nat.mul_mod,rep,one_mul,Nat.mod_mod,
        Nat.mod_eq_of_lt ((by decide +kernel : ∀ s ∈ phases, s < den) _ hr)]
    have hx := phase_shift r (220*M)
    rw [shift] at hx
    have avoid := h (220*M) (by omega)
    rw [data_at _ _ _ _ hx] at avoid
    exact lt_of_not_ge avoid
  · intro ht x N hc
    obtain ⟨M,b,h⟩ := tail x N hc
    refine ⟨M,b,?_⟩
    intro j hj
    obtain ⟨r,hr,e⟩ := h j hj
    rw [data_at _ _ _ _ e]
    exact not_le.mpr (ht _ hr)

theorem periodic (m : ℕ) : Inherits m ↔ Inherits (m%den) := by
  rw [exact_test,exact_test]
  have id (r : ℕ) : m*r%den=(m%den)*r%den := by
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod]
    simp only [Nat.mod_mod]
  unfold test; simp only [←id]

theorem first_five {m : ℕ} (hm : m ≤ 589) (odd : m%2=1) :
    Inherits m ↔ m ∈ [25,31,49,121,589] := by
  have cert : ∀ k : Fin 590, k.val%2=1 → (test k.val ↔ k.val ∈ [25,31,49,121,589]) := by
    decide +kernel
  exact (exact_test m).trans (cert ⟨m,by omega⟩ odd)

end NormalNumbers.SqrtTwoRoutes.TripleTailForcing
