/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplierCert
import NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplierStreams

/-!
# Period and bridge tests classify the multiplier

Read `FiveCycleMultiplierCert.lean` and `FiveCycleMultiplierStreams.lean`.

* `PeriodTests`: the three nontrivial cyclic no-`11` tests (periods `13, 13, 4`).
* **`necessary`**: an odd `m` passing `PeriodTests` and `BridgeTests` is `43`, `55` or `67`.
* `safe_of_orbit` (kernel orbit check), **`tests_iff`**: and conversely, so the tests are an exact
  classification.

**Weight.**  Exact, for every odd multiplier.  The link from a five-chain of the extended automaton
to these tests is separate (`FiveCycleBridgeTransfer` and the graph side).
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleLiftArithmetic
open FiveCycleMultiplier FiveCycleMultiplierStreams

/-- Three nontrivial period tests suffice; period 1 and period 2 impose
no further restriction on canonical cyclically legal words here. -/
def PeriodTests (m : ℕ) : Prop :=
  circleOK 13 245 m=true ∧ circleOK 13 1383 m=true ∧ circleOK 4 7 m=true

private theorem circle_congr (p x m n : ℕ) (eq : m%(2^p-1)=n%(2^p-1)) :
    circleOK p x m=circleOK p x n := by
  unfold circleOK
  have em : x*m%(2^p-1)=x*n%(2^p-1) := by
    rw [Nat.mul_mod,Nat.mul_mod x n,eq]
  rw [em]

theorem necessary {m : ℕ} (odd : m%2=1) (cycles : PeriodTests m) (legal : BridgeTests m) :
    m=43 ∨ m=55 ∨ m=67 := by
  obtain ⟨a,b,c⟩ := cycles
  have e13 : (m%122865%8191)%8191=m%8191 := by
    rw [Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 8191∣122865)]
  have e4 : (m%122865)%15=m%15 := Nat.mod_mod_of_dvd _ (by decide)
  have cyc : residueOK (m%122865)=true := by
    unfold residueOK thirteenOK
    rw [circle_congr 13 245 _ _ e13,circle_congr 13 1383 _ _ e13,circle_congr 4 7 _ _ e4,a,b,c]
    rfl
  exact FiveCycleMultiplierCert.only_original m odd cyc (from_streams m (packed_of_tests legal))

private def nextB (D : ℤ) (v : ℤ × ℕ) : ℤ × ℕ :=
  ((v.1-D*(v.1%2))/2,(v.1%2).toNat)

private def states (D : ℤ) (v : ℤ × ℕ) : List (ℤ × ℕ) :=
  (List.range 70).map fun i => (nextB D)^[i] v

private def orbitOK (D z : ℤ) (b : ℕ) : Bool :=
  let S := states D (z,b)
  S.contains (z,b) && S.all (fun v => (v.2*(v.1%2).toNat==0) && S.contains (nextB D v))

private theorem safe_of_orbit {D z : ℤ} {b : ℕ} (ok : orbitOK D z b=true) : Safe D z b := by
  let S := states D (z,b)
  obtain ⟨mem,closed⟩ := Bool.and_eq_true_iff.mp ok
  have h (n : ℕ) (v : ℤ × ℕ) (vm : v∈S) : unaryPrefix D n v.1 v.2=true := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp closed v vm)
      exact Bool.and_eq_true_iff.mpr ⟨row.1,ih (nextB D v) (by simpa using row.2)⟩
  exact fun n => h n (z,b) (by simpa using mem)

private def testsOK (m : ℕ) : Bool :=
  orbitOK 8191 (-6787*(m:ℤ)) 0 &&
  orbitOK 3 (3*((m*5383/8191:ℕ):ℤ)-2*(m:ℤ)) (m*5383%8191/4096) &&
  orbitOK 8191 (8191*((m/3:ℕ):ℤ)-2766*(m:ℤ)) (m%3/2) &&
  orbitOK 15 (15*((m*5532/8191:ℕ):ℤ)-761*(m:ℤ)) (m*5532%8191/4096)

private theorem original_tests (m : ℕ) (h : m=43 ∨ m=55 ∨ m=67) :
    PeriodTests m ∧ BridgeTests m := by
  have comp : PeriodTests m ∧ testsOK m=true := by
    rcases h with rfl|rfl|rfl <;> unfold PeriodTests <;> decide +kernel
  obtain ⟨period,cert⟩ := comp
  simp only [testsOK,Bool.and_eq_true_iff] at cert
  exact ⟨period,⟨safe_of_orbit cert.1.1.1,safe_of_orbit cert.1.1.2,
    safe_of_orbit cert.1.2,safe_of_orbit cert.2⟩⟩

/-- An exact classification of the cycle and bridge digit constraints. -/
theorem tests_iff (m : ℕ) (odd : m%2=1) :
    PeriodTests m ∧ BridgeTests m ↔ m=43 ∨ m=55 ∨ m=67 :=
  ⟨fun h => necessary odd h.1 h.2,original_tests m⟩

end NormalNumbers.SqrtTwoRoutes.FiveCycleLiftArithmetic
