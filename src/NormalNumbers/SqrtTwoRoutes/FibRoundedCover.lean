/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FibWitness
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# An end-to-end finite fibbinary cover by integer rounding

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `rounding_error`: replacing each digit phase `2^i θ` by a rounded integer weight on a
  `q`-grid moves a no-11 point by at most the popcount margin `⌈n/2⌉ / (2q)`.
* `from_grid`: a gap certificate on the integer grid, with that margin, gives `FibCoverAt n m`.
* `cover16`: `FibWitness.FibCoverAt 16 3`, checked by `decide +kernel` over 1,024 integer witnesses.

**POSITIVE (kernel), finite.**  One actual unconditional input for `good_of_fibCover` at `m = 3`,
and a known-answer regression for a future compressed checker.  No all-scales rate follows.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibRoundedCover
open Finset

private def bits (a : ℕ) := a.bitIndices.toFinset

private theorem bits_card {n a : ℕ} (ha : a<2^n) (hf : FibWitness.Fib a) :
    (bits a).card ≤ (n+1)/2 := by
  have atBit {i : ℕ} (hi : i ∈ bits a) : a.testBit i = true := by
    simpa [bits] using hi
  have bound {i : ℕ} (hi : i ∈ bits a) : i < n := by
    have hb := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hb.trans_lt ha)
  have forbid := (FibCover.fib_iff a).mp hf
  have inj : Set.InjOn (fun i : ℕ => i/2) (bits a) := by
    intro i hi j hj he
    change i/2=j/2 at he
    have h1 := forbid i (atBit hi)
    have h2 := forbid j (atBit hj)
    have s1 : j ≠ i+1 := by rintro rfl; rw [atBit hj] at h1; contradiction
    have s2 : i ≠ j+1 := by rintro rfl; rw [atBit hi] at h2; contradiction
    omega
  have sub : (bits a).image (fun i=>i/2) ⊆ range ((n+1)/2) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := bound hi; omega)
  simpa [card_image_of_injOn inj] using card_le_card sub

def ticks (w : ℕ → ℤ) (a : ℕ) : ℤ := ∑ i ∈ bits a, w i

/-- The phase error in tick units is at most half the largest admissible popcount. -/
theorem rounding_error (w : ℕ → ℤ) {q n a : ℕ} {θ : ℝ} (ha : a < 2^n) (hf : FibWitness.Fib a)
    (hw : ∀ i < n, |(q:ℝ)*θ*2^i - w i| ≤ 1/2) :
    |(q:ℝ)*θ*a - ticks w a| ≤ (((n+1)/2:ℕ):ℝ)/2 := by
  have hs : ∑ i ∈ bits a, (2:ℕ)^i = a := by
    simp [bits,List.sum_toFinset _ Nat.bitIndices_nodup]
  have hr : ∑ i ∈ bits a, (2:ℝ)^i = (a:ℝ) := by exact_mod_cast hs
  have hc : ((bits a).card:ℝ) ≤ (((n+1)/2:ℕ):ℝ) := by exact_mod_cast bits_card ha hf
  have ht : (q:ℝ)*θ*a - ticks w a = ∑ i ∈ bits a, ((q:ℝ)*θ*2^i-w i) := by
    rw [sum_sub_distrib,← mul_sum,hr,ticks,Int.cast_sum]
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ bits a, (1/2:ℝ) := Finset.sum_le_sum fun i hi =>
         hw i ((pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
           ((Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)).trans_lt ha))
       _ ≤ _ := by simp; linarith

/-- Grid residues for rounded phases have an admissible forward hit within g-1 ticks. -/
def Grid (n q g : ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ j : ℤ, ∃ a : ℕ, a < 2^n ∧ FibWitness.Fib a ∧ ∃ k : ℤ,
    j ≤ ticks w a + q*k ∧ ticks w a + q*k < j + g

/-- A discrete gap of at most g ticks implies the real covering with a popcount margin. -/
theorem from_grid {n q g m : ℕ} (hq : 0 < q) (w : ℕ → ℤ)
    (hw : ∀ i < n, |(q:ℝ)*(1/Real.sqrt 2)*2^i-w i| ≤ 1/2)
    (hg : Grid n q g w)
    (budget : ((g:ℝ) + (((n+1)/2:ℕ):ℝ)) ≤ q / 2^(m+5)) : FibWitness.FibCoverAt n m := by
  intro x
  let e : ℝ := (((n+1)/2:ℕ):ℝ)/2
  let j : ℤ := ⌈(q:ℝ)*x + e⌉
  obtain ⟨a,ha,hf,k,hlo,hhi⟩ := hg j
  have h1 : (q:ℝ)*x + e ≤ j := Int.le_ceil _
  have h2 : (j:ℝ) < q*x+e+1 := Int.ceil_lt_add_one _
  have he := rounding_error w ha hf hw
  obtain ⟨hm,hp⟩ := abs_le.mp he
  have hl : (j:ℝ) ≤ ticks w a + (q:ℝ)*k := by exact_mod_cast hlo
  have hu : (ticks w a:ℝ) + (q:ℝ)*k ≤ (j:ℝ)+g-1 := by
    exact_mod_cast (show ticks w a + q*k ≤ j+g-1 by omega)
  have eq : (q:ℝ)*((a:ℝ)/Real.sqrt 2+k) = q*(1/Real.sqrt 2)*a + q*k := by ring
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨a,ha,hf,k,(mul_le_mul_iff_right₀ qr).mp ?_,(mul_le_mul_iff_right₀ qr).mp ?_⟩
  · rw [eq]; dsimp [e] at h1; linarith
  · rw [eq,mul_add,show (q:ℝ) * (1/2^(m+5)) = q/2^(m+5) by ring]; dsimp [e] at h2; linarith

private def w16 (i : ℕ) : ℤ := (#[
    23170, 46341, 92682, 185364, 370728, 741455, 1482910, 2965821, 5931642, 11863283, 23726566,
    47453133, 94906266, 189812531, 379625062, 759250125] : Array ℤ)[i]?.getD 0
private def witness (i : Fin 1024) : ℕ := (#[
    0, 36993, 8457, 17730, 2069, 4616, 41609, 21769, 4138, 9232, 9232, 18505, 35081, 35081, 5152,
    33449, 8276, 2704, 41090, 42244, 18464, 4773, 2564, 38164, 37925, 37925, 32930, 34900, 34084,
    2185, 33029, 18761, 16552, 35337, 5408, 9348, 4353, 4114, 4114, 21506, 36928, 273, 17665,
    43176, 32848, 18580, 133, 35156, 16709, 20649, 18440, 9505, 8450, 8450, 33961, 8788, 9365,
    41025, 4370, 10280, 1345, 9225, 37522, 33920, 33104, 18597, 18597, 16388, 16965, 18696, 18696,
    38058, 10, 8706, 8228, 8228, 8228, 4626, 41042, 1024, 38017, 9481, 546, 43688, 33360, 68,
    41001, 41001, 21161, 10256, 37160, 266, 266, 43169, 43169, 9300, 40960, 42114, 41298, 1280,
    43029, 37457, 4165, 20741, 20741, 324, 33954, 5418, 16661, 10512, 10273, 17576, 522, 43664,
    10372, 9556, 40977, 40977, 20560, 37952, 2690, 18689, 8361, 18450, 33056, 43145, 341, 35364,
    21673, 32916, 10529, 8320, 18986, 34985, 43681, 32776, 42049, 21632, 20816, 38208, 37392,
    4100, 41093, 34128, 33312, 4776, 597, 32834, 37928, 37928, 10785, 32933, 37450, 17033, 33032,
    9252, 42305, 4257, 2048, 2625, 38225, 37409, 8873, 21509, 34961, 37508, 42025, 33090, 17429,
    34821, 21130, 8832, 16712, 35497, 8354, 10901, 43138, 42322, 2304, 37904, 10761, 41028, 4373,
    21765, 33824, 5288, 42281, 33346, 41226, 35077, 18600, 37385, 37962, 10580, 10580, 42240,
    42001, 21584, 2560, 38160, 37921, 2082, 4629, 34896, 16449, 37204, 33025, 32786, 41482, 33940,
    648, 8528, 170, 170, 10836, 5264, 43650, 21840, 21024, 43172, 5124, 20546, 41301, 37122,
    16705, 37460, 33281, 4745, 20744, 19112, 19112, 37897, 9361, 34056, 34056, 43329, 41120, 9221,
    4226, 5380, 5380, 40980, 18593, 21140, 2693, 16722, 36900, 18453, 21000, 1160, 38153, 2314,
    8224, 9378, 16681, 43585, 43346, 21536, 43684, 20481, 20481, 41236, 40997, 16640, 21157,
    16978, 41096, 18709, 21833, 2570, 2570, 20778, 18569, 16937, 43264, 32936, 43602, 8340, 4738,
    20737, 42308, 10409, 8200, 35104, 16657, 43561, 18965, 33810, 34964, 16517, 9552, 40, 37033,
    34824, 43520, 43281, 43042, 43042, 8357, 4178, 21570, 36992, 8456, 17729, 16913, 5192, 41608,
    21768, 41130, 41130, 32772, 18504, 35080, 35080, 8514, 33448, 10245, 4673, 5250, 21826, 21826,
    21010, 17408, 18562, 17746, 37924, 32929, 43018, 16452, 17029, 21546, 9248, 32789, 35336,
    8770, 16650, 34858, 8869, 4113, 21505, 1088, 272, 42021, 2580, 8490, 38180, 132, 43274, 16708,
    20648, 10320, 9504, 8449, 8449, 33960, 8210, 9364, 5185, 21761, 21761, 21522, 9224, 37521,
    4229, 8746, 17442, 34834, 37381, 16964, 16725, 10576, 38057, 10914, 8705, 8466, 35370, 41280,
    9381, 41041, 20624, 38016, 9480, 545, 37538, 20484, 644, 35090, 41000, 42154, 16981, 1320,
    265, 265, 9538, 8722, 17418, 5120, 42113, 41297, 4642, 1040, 37456, 4164, 18770, 9258, 20501,
    33953, 661, 32898, 4362, 16421, 2730, 521, 37514, 17674, 33096, 40976, 40976, 42130, 2112,
    1296, 43045, 8360, 17056, 2, 1156, 340, 17732, 21672, 4618, 34885, 34069, 18985, 34984, 9234,
    10388, 42048, 41232, 40993, 2368, 21153, 43301, 41092, 4437, 18466, 21013, 596, 32833, 33410,
    2088, 10784, 32932, 37449, 10306, 9490, 42304, 16554, 4256, 21648, 38224, 38224, 37408, 8872,
    21508, 18722, 16513, 42024, 33089, 40969, 34820, 21129, 37128, 10562, 35496, 8353, 10900,
    43137, 42321, 41505, 8213, 10760, 5188, 20610, 10282, 37186, 34977, 42280, 33345, 41225, 2600,
    34837, 37384, 37961, 18698, 18698, 17066, 10917, 33065, 9285, 8469, 37920, 5444, 41044, 10538,
    16448, 1364, 33024, 43690, 18517, 17701, 35093, 38217, 169, 169, 37162, 43072, 42256, 33321,
    8725, 2576, 40962, 20545, 41300, 37121, 36882, 16465, 33280, 33041, 42314, 32802, 35349,
    37896, 32901, 10514, 37418, 43328, 5280, 9220, 4225, 41218, 2593, 5140, 41556, 8264, 2692,
    16721, 34113, 18452, 5, 38152, 38152, 20521, 681, 10770, 16680, 35465, 43345, 9237, 9237,
    32778, 20480, 21634, 20818, 38210, 37394, 16977, 5256, 42249, 261, 4778, 2569, 32836, 18568,
    37930, 35144, 43024, 43601, 10309, 9493, 33034, 10408, 10408, 80, 17472, 16656, 43560, 18964,
    517, 43082, 16516, 21033, 33092, 37032, 38186, 8257, 8834, 16714, 10565, 8356, 4177, 21569,
    1152, 336, 17728, 16912, 16673, 20613, 4136, 18981, 41129, 16533, 10384, 33109, 17448, 8513,
    43536, 10244, 4672, 4433, 42242, 21825, 21586, 2562, 18561, 17745, 2084, 32928, 43017, 34082,
    17028, 21545, 37544, 10401, 17704, 8769, 16649, 10500, 10261, 4112, 21504, 43652, 21842, 9544,
    17424, 40965, 2340, 43273, 37124, 41641, 35492, 21801, 33044, 20746, 32805, 19114, 16905,
    17482, 10517, 34058, 21760, 21521, 1104, 288, 4228, 41221, 20804, 34833, 37380, 17540, 16724,
    4426, 38056, 10913, 33061, 8465, 35369, 8226, 10773, 41040, 4385, 2176, 1360, 544, 37537,
    4245, 66, 20821, 5160, 42153, 16980, 4682, 34949, 264, 9537, 8721, 17417, 8482, 42112, 41296,
    32938, 41634, 10312, 19008, 18769, 322, 20500, 21077, 660, 32897, 4361, 2729, 2729, 520,
    37513, 10370, 42, 5136, 5136, 43522, 8837, 43044, 43044, 18448, 4180, 1, 36994, 8458, 35362,
    37909, 4617, 34884, 21770, 18984, 9233, 9233, 298, 33928, 5392, 40992, 33450, 8277, 43300,
    5252, 4436, 18465, 21012, 2565, 32832, 17748, 41289, 34901, 34901, 34085, 10305, 554, 18762,
    16553, 35338, 41248, 9349, 2384, 18960, 18960, 41108, 36929, 16512, 17666, 33088, 40968,
    18581, 21128, 35157, 10561, 20650, 18441, 9506, 43136, 42320, 41504, 8212, 2640, 41026, 10281,
    10281, 37185, 530, 16529, 19076, 41224, 17444, 34836, 16389, 10240, 18697, 18697, 17065,
    10916, 33064, 9284, 8229, 8229, 5204, 5204, 41620, 8328, 9482, 21541, 43689, 18516, 69, 35092,
    41002, 21162, 168, 37161, 34952, 33320, 33320, 8724, 9301, 40961, 21121, 5460, 37120, 41637,
    37458, 17041, 33040, 42313, 325, 2056, 2056, 32900, 10513, 10274, 17577, 43088, 43665, 10373,
    9557, 8741, 40978, 20561, 144, 17536, 16720, 34112, 38052, 4, 43146, 2312, 20520, 21674, 9376,
    10530, 8321, 43344, 34986, 9236, 32777, 4241, 21633, 20817, 38209, 37393, 4101, 34945, 42248,
    260, 4777, 2568, 33412, 33412, 37929, 10786, 36874, 36874, 10308, 9492, 9253, 42306, 41490,
    37888, 2626, 38226, 4357, 8874, 516, 43081, 37509, 42026, 1192, 1192, 38185, 8256, 8833,
    16713, 10564, 10325, 4176, 21568, 20752, 38144, 37905, 673, 41029, 20612, 43337, 33825, 41128,
    42282, 4234, 33108, 2602, 8512, 37386, 16969, 17546, 10581, 42241, 42002, 21585, 2561, 18560,
    17744, 37922, 43016, 43016, 37444, 37205, 21544, 16549, 10400, 33941, 8768, 16648, 43552,
    10260, 10837, 41104, 42258, 21841, 21025, 43173, 40964, 35392, 130, 1284, 16706, 37461, 21800,
    4746, 20745, 32804, 19113, 37898, 17481, 10516, 34057, 4128, 21520, 43668, 10376, 19072,
    41220, 40981, 34832, 21141, 37140, 43050, 36901, 2216, 33876, 33060, 8464, 38154, 8225, 10772,
    5200, 4384, 21776, 21537, 43685, 37536, 20482, 65, 20820, 16641, 42152, 4104, 4681, 34948,
    21834, 9536, 8720, 17416, 18570, 5456, 5456, 32937, 41633, 8341, 10888, 18768, 42309, 10410,
    21076, 35105, 32896, 4360, 2728, 2728, 34965, 37512, 17672, 41, 37034, 34825, 43521, 8836,
    4418, 4418, 38048, 19024] : Array ℕ)[i.val]!

private theorem near16 (i : ℕ) (hi : i<16) :
    |(32768:ℝ)*(1/Real.sqrt 2)*2^i - w16 i| ≤ 1/2 := by
  have lo : (707106781186:ℝ)/10^12 ≤ 1/Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hs : Real.sqrt 2 ≤ (1414213562374:ℝ)/10^12 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith
  have up : 1/Real.sqrt 2 ≤ (707106781187:ℝ)/10^12 := by
    rw [div_le_iff₀ (by positivity)]
    have hs : (1414213562373:ℝ)/10^12 ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  simp only [one_div] at lo up
  interval_cases i <;> norm_num [w16,abs_le] <;> constructor <;> linarith

private def valid (i : Fin 1024) : Bool :=
  let a := witness i
  decide (a < 65536 ∧ a &&& (a >>> 1) = 0 ∧ (ticks w16 a-32*i.val) % 32768 < 89)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem verified : ∀ i : Fin 1024, valid i = true := by decide +kernel

theorem cover16 : FibWitness.FibCoverAt 16 3 := by
  apply from_grid (n:=16) (q:=32768) (g:=120) (by decide) w16 near16 _ (by norm_num)
  intro j
  let u := (j+31)/32
  let i : Fin 1024 := ⟨(u%1024).toNat, by omega⟩
  have hi : (i.val:ℤ)=u%1024 := by dsimp [i]; omega
  have hc := verified i
  simp only [valid,decide_eq_true_eq] at hc
  obtain ⟨ha,hf,he⟩ := hc
  let b := ticks w16 (witness i)
  change (b-32*(i.val:ℤ))%32768 < 89 at he
  let k := u/1024 - (b-32*(i.val:ℤ))/32768
  have eq : b+32768*k=32*u+(b-32*(i.val:ℤ))%32768 := by
    have h₁ := Int.emod_add_mul_ediv u 1024
    have h₂ := Int.emod_add_mul_ediv (b-32*(i.val:ℤ)) 32768
    dsimp [k]; omega
  have hpos := Int.emod_nonneg (b-32*(i.val:ℤ)) (by decide : (32768:ℤ) ≠ 0)
  have hlo : j ≤ 32*u := by dsimp [u]; omega
  have hhi : 32*u ≤ j+31 := by dsimp [u]; omega
  exact ⟨witness i,ha,hf,k, (show j ≤ b+32768*k by omega),
    (show b+32768*k < j+120 by omega)⟩

end NormalNumbers.SqrtTwoRoutes.FibRoundedCover
