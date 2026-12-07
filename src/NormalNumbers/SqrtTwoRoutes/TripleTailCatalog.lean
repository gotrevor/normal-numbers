/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneTwentyOneForcing

/-!
# The `23` eventual phases of `{25, 31, 49}`

Read `OneTwentyOneForcing.lean`.  Packed data checked by `experiments/rigid_height/emit_triple_tail_catalog.py
--check` (grid shared with `emit_one_twenty_one_ranks.py`).

* `den`, `phases`: `23` rational phases `r/951855` (cycles of lengths `1, 2, 4, 5, 11`).
* `grade`, `num`, `stationary`, `localOK` (kernel): a grade on the `892` cells that strictly drops
  along every triple-clear doubling step until the cell holds a catalogued phase.
* `refval`, **`tail`**: every real whose triple stays clear from `N` on eventually doubles among the
  catalogued phases forever.

**Weight.**  The finite certificate behind `TripleTailForcing.survivor_iff`; eventual avoidance
only, nothing about ranks or normality.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleTailCatalog
open NormalNumbers OneTwentyOneCells OneTwentyOneRanks OneTwentyOneForcing

def den : ℕ := 951855
def phases : List ℕ := [0, 40455, 63457, 80910, 126914, 161820, 214935, 253828, 317285, 323640, 342705, 418965, 429870, 496155, 507656, 583395, 634570, 647280, 685410, 724005, 767625, 837930, 859740]
private def table : ℕ → ℕ
  | 0 => 124330810955120612868632804162645569408968446206857765350159254024084317264291490168854
  | 1 => 604462990872108752437248
  | 2 => 12608643072569994554668846638719699921548565128518272953687822485008426940581471332638045238256417310177739944700674048
  | 3 => 17192337838253470736404762334558807316366292826194818103306428961472002714748734209174745907201
  | 4 => 1119872388420117705961265233485522857712985319407259865225498987107157616881002770239345477194000367616
  | 5 => 10086914638424075519680633480995393377641802999626631228434967824732499612376273147883427787655007604279454714602455040
  | 6 => 67108868
  | 7 => 1852673455404045797858607413461872333569998005706353543419120481773917292199936
  | 8 => 2722258975932327519473337586655850135553
  | 9 => 2521728434145928553903384100791416868381316280734995719751668323303171187528047165205889958094125870862857554840518656
  | 10 => 2722258975932326915010337707348648263680
  | 11 => 2521729411139653626605540591084704346651075813049062664306360962798935472604743304575269633975234728962551517630431232
  | 12 => 75153363768635069466438383708854448169094708685503991650341075391997872098722686675567179546731738764658343939
  | 13 => 75153374967358770301484614361356356069125990408555313653649374405995391921416603348360979035020257072448012288
  | 14 => 84249525422996135160335141977805070085074620850300841388890801245135013634688687342113551480858168139242799104
  | 15 => 822752278660603021077484591278675252491367932816789931674304512
  | 16 => 248661620057566776481736049388946790212023396310518807186089018932205668658968350687232
  | 17 => 604462918814514311856129
  | 18 => 52232502278385722751140372328812086026481528707697095038286118151519364595107412235765254166393709444779160710744454970998784
  | 19 => 2
  | 20 => 2521728509299303521262137714877686090054675067101789010609011361895861573336805936052159607324356852736025105124032512
  | 21 => 248661621910240176671809377627681940328241126703313368020730037709222436759486903353345
  | 22 => 5043456868291857107806768201582585075140150497970637249012261375460594091934056582831281152721110134769965514279092224
  | 23 => 5043456793138493339171717132818382567050206627337358801379746843042377951471964989078176808730523544762300470170484736
  | 24 => 298338790351669707470674165640585625854989342562189305932137965088070461204414358093826
  | 25 => 112730059091421171512860795560534713382218377055452765717965287740943548180220715853472471810627685182894768128
  | 26 => 40564819207303340847894502572032
  | 27 => 52956297192217851082009851646072661270349787838838304924101364767281692143705303063307519636641288676932257601070039040
  | 28 => 32782469192976888028997493009551176234455735511038172410266098043649096058401023630530404619483433787307413736446230530
  | 29 => 2521728434145928553903388140298161298789417503299371868432498127010900310296976601570301064315990208721506078879418065
  | 30 => 1
  | 31 => 75153363768635034381365484375979925160243980626711736783138610305300799304886553821709217290859407079551008768
  | 32 => 496925742728186610749327459069300072475908195779749485681441370407960576
  | 33 => 3705346966022060213579437579517780850034775821243976450909528454205062300827648
  | 34 => 37576683004190080184670230316787273162191485934952389435618424109388081236074644561882282063134274801541054464
  | 35 => 0
  | 36 => 2521728434145928553903384100791416868381030369156475488647440417987063520711048921638397386170703201111848023391993876
  | 37 => 787365313645102508277761
  | 38 => 2521728434145929673775771877092115948401234244314537134954774635619154462595376754172183785091658397476114132129815569
  | 39 => 9007199388958721
  | 40 => 248661625615587225514825752693884969063183667919700901905706198840290984972105495347200
  | 41 => 16687401453409915830557949932215992324928670693994821442571700251724664147447966080812586106880
  | 42 => 55213971185700672252265572416174988632284901858063226228110846890868736
  | 43 => 37576681884317542221780943716969651113864574438084266919582365418089765750555681810926562024192839293794779136
  | 44 => 123887487797024329798894077165702147832168976726903173548521201027426831658524517881652719427557354554306679343843916690489344
  | 45 => 2521729185679555041530017025425207840968879129319677165655841546448621463421413818351350821854758357996862260746649602
  | 46 => 15130370454568852745129154491037474306899667313879824632963118085786575299236572015513968743438429768340070567390478337
  | 47 => 45391111175823121936862979729747544357496831575251724599233873914614633643447404027998919940572121076492752684683624473
  | 48 => 134217730
  | 49 => 16687399464116970191411408917671975523767259711937936028114745305705714621957408089909279850496
  | 50 => 248661621910240204278796336210607234698834467132252615451641557103016596302728156676096
  | 51 => 3705346993629047246246403300018668576192226470316999228984152768433082324746240
  | 52 => 2521728434145929673775805251889925205052284353421120667325324806352289401127889286767824525254851221686497831251083264
  | 53 => 0
  | 54 => 5043456830715175223489242667200608151904281008955646056816858167747057225976849988121402636922703666909609783914921985
  | 55 => 40564819509534800255152027598868
  | _ => 0

private def row (i : ℕ) := (table (i/16) >>> (26*(i%16)))%2^26
def grade (i : ℕ) := row i % 64
def num (i : ℕ) := row i / 64
def stationary (i j : ℕ) : Prop := num i ∈ phases ∧
    ((2*p (i+1) ≤ D ∧ 2*num i=num j) ∨ (D ≤ 2*p i ∧ 2*num i=num j+den))
instance (i j : ℕ) : Decidable (stationary i j) :=
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))
private def localOK (i : ℕ) : Prop := num i < den ∧ (safe i →
  ∀ t : Fin (hi i-lo i), let j := lo i+t.val
                         grade j ≤ grade i ∧ (grade j=grade i → stationary i j))
private instance (i : ℕ) : Decidable (localOK i) :=
  inferInstanceAs (Decidable (_ ∧ (safe i → ∀ _t : Fin (hi i-lo i), _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem cert :
    ∀ b : Fin 28, ∀ a : Fin 32, 32*b.val+a.val < K → localOK (32*b.val+a.val) := by
  decide +kernel

private theorem facts (i : ℕ) (h : i < K) : localOK i := by
  have hk : i < 892 := h
  let b : Fin 28 := ⟨i/32,by omega⟩
  let a : Fin 32 := ⟨i%32,by omega⟩
  have eq : 32*b.val+a.val=i := by dsimp [a,b]; omega
  exact eq ▸ cert b a (eq.symm ▸ h)

private theorem legal_step (x : ℝ) (n : ℕ) (hc : clear x n) :
    let i := idx x n
    let j := idx x (n+1)
    grade j ≤ grade i ∧ (grade j=grade i → stationary i j) := by
  let i := idx x n
  obtain ⟨_,_,_,_,_,_,_,s1,s2,s3,_⟩ := ok i (index x n).1
  have a := word_iff 25 x n (by decide) s1
  have b := word_iff 31 x n (by decide) s2
  have c := word_iff 49 x n (by decide) s3
  norm_num only [Nat.cast_ofNat] at a b c
  have safe_i : safe i :=
    ⟨fun z => hc.1 (a.mpr z),fun z => hc.2.1 (b.mpr z),fun z => hc.2.2 (c.mpr z)⟩
  have ⟨l,u⟩ := next_cell x n
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le l
  have h := (facts i (index x n).1).2 safe_i ⟨k,by dsimp [i]; omega⟩
  simpa only [←ek,i] using h

noncomputable def refval (i : ℕ) : ℝ := (num i:ℝ)/den

private theorem doubling (x : ℝ) (n : ℕ)
    (h : stationary (idx x n) (idx x (n+1))) :
    z x (n+1)-refval (idx x (n+1))=2*(z x n-refval (idx x n)) := by
  let i := idx x n
  let j := idx x (n+1)
  have nz : (0:ℝ) < den := by norm_num [den]
  have d : (0:ℝ) < D := by exact_mod_cast bounds.2.2
  obtain ⟨_,low,high⟩ := index x n
  have zp : 0 ≤ z x n := Int.fract_nonneg _
  have zu : z x n < 1 := Int.fract_lt_one _
  have shift : z x (n+1)=Int.fract (2*z x n) := by
    unfold z; rw [HoleEntropyWall.orb_add,pow_one]
  change z x (n+1)-(num j:ℝ)/den=2*(z x n-(num i:ℝ)/den)
  rw [shift]
  rcases h.2 with ⟨left,e⟩ | ⟨right,e⟩
  · have ht : 2*(p (i+1):ℝ)≤D := by exact_mod_cast left
    have z1 : 2*z x n < 1 := by
      apply (mul_lt_mul_iff_right₀ d).mp
      change (D:ℝ)*z x n < (p (i+1):ℝ) at high
      linarith only [ht,high]
    rw [Int.fract_eq_self.mpr ⟨by linarith only [zp],z1⟩]
    have er : 2*(num i:ℝ)=(num j:ℝ) := by exact_mod_cast e
    rw [←er]; ring
  · have ht : (D:ℝ)≤2*(p i:ℝ) := by exact_mod_cast right
    have z1 : 1 ≤ 2*z x n := by
      apply (mul_le_mul_iff_right₀ d).mp
      change (p i:ℝ) ≤ (D:ℝ)*z x n at low
      linarith only [ht,low]
    have f : Int.fract (2*z x n)=2*z x n-1 := by
      rw [←Int.fract_sub_one (2*z x n)]
      exact Int.fract_eq_self.mpr ⟨by linarith only [z1],by linarith only [zu]⟩
    have er : 2*(num i:ℝ)=(num j:ℝ)+(den:ℝ) := by exact_mod_cast e
    rw [f]; field_simp; linarith only [er]

/-- Every orbit eventually avoiding 11 in all three multipliers eventually follows one
of the 23 explicit phases forever. -/
theorem tail (x : ℝ) (N : ℕ) (hc : ∀ n ≥ N, clear x n) :
    ∃ M ≥ N, ∀ j ≥ M, ∃ r ∈ phases, z x j=(r:ℝ)/den := by
  classical
  let P := fun g : ℕ => ∃ j ≥ N, grade (idx x j)=g
  have ex : ∃ g, P g := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨M,hm,em⟩ := Nat.find_spec ex
  have min (j : ℕ) (h : M ≤ j) : grade (idx x j)=Nat.find ex := by
    have upper : grade (idx x j) ≤ grade (idx x M) := by
      induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (legal_step x k (hc _ (by omega))).1.trans ih
    have lower := Nat.find_min' ex (show P (grade (idx x j)) from ⟨_,by omega,rfl⟩)
    omega
  have st (j : ℕ) (hj : M ≤ j) : stationary (idx x j) (idx x (j+1)) :=
    (legal_step x j (hc _ (by omega))).2 ((min _ (by omega)).trans (min _ hj).symm)
  let e := fun k => z x k-refval (idx x k)
  have bounded (j : ℕ) : |e j| ≤ 1 := by
    have numlt := (facts (idx x j) (index x j).1).1
    have v : refval (idx x j) < 1 := by
      unfold refval; apply (div_lt_one (by norm_num [den])).mpr; exact_mod_cast numlt
    have u : 0 ≤ refval (idx x j) := by unfold refval; positivity
    have zp : 0 ≤ z x j := Int.fract_nonneg _
    have zu : z x j < 1 := Int.fract_lt_one _
    unfold e; exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨M,hm,?_⟩
  intro j hj
  refine ⟨num (idx x j),(st _ hj).1,?_⟩
  change z x j=refval (idx x j)
  by_contra ne
  have pos : 0 < |e j| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/|e j|) (by norm_num : (1:ℝ)<2)
  have mult (t : ℕ) : e (j+t)=(2:ℝ)^t*e j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := doubling x (j+t) (st _ (by omega))
      change e (j+t+1)=2*e (j+t) at h
      rw [Nat.add_succ,h,ih,pow_succ]; ring
  have b := bounded (j+k)
  rw [mult,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2^k)] at b
  linarith only [b,(div_lt_iff₀ pos).mp hk]

end NormalNumbers.SqrtTwoRoutes.TripleTailCatalog
