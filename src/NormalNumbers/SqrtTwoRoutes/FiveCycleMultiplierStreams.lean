/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplier

/-!
# Four separate bridge digit streams

Read `FiveCycleMultiplier.lean`.

* `inflate`, `step_inflate`, `prefixes`, `seed_shift`, **`from_streams`**: the quotient input folds
  into the numerators, so the zero-input test at `m` is the general test at `m mod 122865`.
* `unaryPrefix`, `Safe`: the digits of `z/D` for odd `D`, legal with a preceding digit.
* `BridgeTests`, **`packed_of_tests`**: the four bridge streams, each `Safe` with its destination
  period denominator, pack into a `Good` seed.

**Weight.**  Unpacks the automaton into four independent rational-digit conditions; the graph side
supplies each one separately.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplierStreams
open FiveCycleMultiplier

/-- Fold the remaining multiplier bits into the actual rational-stream numerators. -/
def inflate (s : State) (k : ℕ) : State :=
  ⟨s.a-833884755*(k:ℤ),s.b-3495*(k:ℤ),s.c-4382185*(k:ℤ),s.d-92255565*(k:ℤ),s.prev⟩

private theorem carry_split (z A D : ℤ) (k : ℕ) :
    let v := z-A*(k:ℤ)
    let w := z-A*((k%2:ℕ):ℤ)
    v%2=w%2 ∧ (v-D*(v%2))/2=(w-D*(w%2))/2-A*((k/2:ℕ):ℤ) := by
  intro v w
  have decomp : (k:ℤ)=((k%2:ℕ):ℤ)+2*((k/2:ℕ):ℤ) := by omega
  have diff : v=w-2*(A*((k/2:ℕ):ℤ)) := by dsimp only [v,w]; linear_combination -A*decomp
  have parity : v%2=w%2 := by rw [diff]; omega
  exact ⟨parity,by rw [parity,diff]; omega⟩

theorem step_inflate (s : State) (k : ℕ) :
    step (inflate s k) 0 = (step s (k%2)).map (fun t => inflate t (k/2)) := by
  obtain ⟨p₁,c₁⟩ := carry_split s.a 833884755 8191 k
  obtain ⟨p₂,c₂⟩ := carry_split s.b 3495 3 k
  obtain ⟨p₃,c₃⟩ := carry_split s.c 4382185 8191 k
  obtain ⟨p₄,c₄⟩ := carry_split s.d 92255565 15 k
  dsimp only [step,inflate]
  simp only [Nat.cast_zero,mul_zero,sub_zero]
  rw [c₁,c₂,c₃,c₄,p₁,p₂,p₃,p₄]
  split <;> simp_all only [Option.map_some,Option.map_none]

theorem prefixes (n : ℕ) (s : State) (k : ℕ) :
    prefixOK n (inflate s k) 0=prefixOK n s k := by
  induction n generalizing s k with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOK,Nat.zero_mod,Nat.zero_div,step_inflate]
    cases eq : step s (k%2) with
    | none => rfl
    | some t => exact ih t (k/2)

theorem seed_shift (r k : ℕ) : inflate (seed r) k=seed (r+122865*k) := by
  have e1 : (r+122865*k)*5383=r*5383+8191*(80745*k) := by ring
  have e2 : (r+122865*k)*5532=r*5532+8191*(82980*k) := by ring
  have e3 : r+122865*k=r+3*(40955*k) := by ring
  have div3 : (r+122865*k)/3=r/3+40955*k := by rw [e3,Nat.add_mul_div_left _ _ (by decide)]
  have mod3 : (r+122865*k)%3=r%3 := by rw [e3,Nat.add_mul_mod_self_left]
  dsimp only [inflate,seed]
  rw [e1,e2,div3,mod3,Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_div_left _ _ (by decide),
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  congr 1 <;> push_cast <;> ring

/-- For raw bridge numerators at multiplier m, testing with the zero input
reads their four rational output streams one bit at a time. -/
theorem from_streams (m : ℕ) (legal : Good (seed m) 0) :
    Good (seed (m%122865)) (m/122865) := by
  intro n
  rw [←prefixes,seed_shift,Nat.mod_add_div]
  exact legal n

/-- Digits of z/D for odd D, with the bit immediately preceding the stream. -/
def unaryPrefix (D : ℤ) : ℕ → ℤ → ℕ → Bool
  | 0, _, _ => true
  | n+1,z,b =>
    let bit := z%2
    (b*bit.toNat==0) && unaryPrefix D n ((z-D*bit)/2) bit.toNat

def Safe (D z : ℤ) (prev : ℕ) : Prop := ∀ n, unaryPrefix D n z prev=true

private def pack (i j k l : Fin 2) := i.val+2*j.val+4*k.val+8*l.val

private theorem disjoint : ∀ a b c d i j k l : Fin 2,
    a.val*i.val=0 → b.val*j.val=0 → c.val*k.val=0 → d.val*l.val=0 →
    pack a b c d &&& pack i j k l=0 := by decide +kernel

private def low (v : ℤ) : Fin 2 := ⟨(v%2).toNat,by omega⟩

private theorem four (n : ℕ) (x y z w : ℤ) (a b c d : Fin 2)
    (h₁ : unaryPrefix 8191 n x a.val=true) (h₂ : unaryPrefix 3 n y b.val=true)
    (h₃ : unaryPrefix 8191 n z c.val=true) (h₄ : unaryPrefix 15 n w d.val=true) :
    prefixOK n ⟨x,y,z,w,pack a b c d⟩ 0=true := by
  induction n generalizing x y z w a b c d with
  | zero => rfl
  | succ n ih =>
    simp only [unaryPrefix,Bool.and_eq_true_iff,beq_iff_eq] at h₁ h₂ h₃ h₄
    have legal := disjoint a b c d (low x) (low y) (low z) (low w) h₁.1 h₂.1 h₃.1 h₄.1
    change pack a b c d &&& ((x%2).toNat+2*(y%2).toNat+4*(z%2).toNat+8*(w%2).toNat)=0 at legal
    have go := ih _ _ _ _ (low x) (low y) (low z) (low w) h₁.2 h₂.2 h₃.2 h₄.2
    simp only [pack,low] at go
    simpa only [prefixOK,step,Nat.zero_mod,Nat.zero_div,Nat.cast_zero,mul_zero,sub_zero,legal,
      if_true,Option.map_some,Option.getD_some] using go

/-- Four independent tests at multiplier m, in source-to-destination order.
The denominators are the destination period denominators. -/
structure BridgeTests (m : ℕ) : Prop where
  first : Safe 8191 (-6787*(m:ℤ)) 0
  second : Safe 3 (3*((m*5383/8191:ℕ):ℤ)-2*(m:ℤ)) (m*5383%8191/4096)
  third : Safe 8191 (8191*((m/3:ℕ):ℤ)-2766*(m:ℤ)) (m%3/2)
  fourth : Safe 15 (15*((m*5532/8191:ℕ):ℤ)-761*(m:ℤ)) (m*5532%8191/4096)

theorem packed_of_tests {m : ℕ} (h : BridgeTests m) : Good (seed m) 0 := by
  intro n
  have z := four n _ _ _ _ 0 ⟨m*5383%8191/4096,by omega⟩
    ⟨m%3/2,by omega⟩ ⟨m*5532%8191/4096,by omega⟩
    (h.first n) (h.second n) (h.third n) (h.fourth n)
  simpa only [seed,pack,Fin.val_zero,zero_add] using z

end NormalNumbers.SqrtTwoRoutes.FiveCycleMultiplierStreams
