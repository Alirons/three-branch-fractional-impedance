module

public import ChemProofs.CPEIntervalEnclosure
import Mathlib.Tactic.NormNum

/-! Directed rational enclosures for the scalar existence certificate. Each
arithmetic row is checked over Q. Bounds for square roots are checked by squaring. -/

@[expose] public section

namespace ChemProofs.CPERecovery.Collision

noncomputable section

def left : ℝ := ((8862321600000000/10000000000000000 : ℚ) : ℝ)
def right : ℝ := ((8862322000000000/10000000000000000 : ℚ) : ℝ)

open Enclosure

private inductive Mode | window | leftEnd | rightEnd

-- Columns give enclosures for the full input interval and for its two endpoints.
private def row : ℕ → Box × Box × Box
  | 0 => (scaled 8862321600000000 8862322000000000, scaled 8862321600000000 8862321600000000, scaled 8862322000000000 8862322000000000) -- x
  | 1 => (scaled 10000000000000000 10000000000000000, scaled 10000000000000000 10000000000000000, scaled 10000000000000000 10000000000000000) -- one
  | 2 => (scaled 20000000000000000 20000000000000000, scaled 20000000000000000 20000000000000000, scaled 20000000000000000 20000000000000000) -- two
  | 3 => (scaled 30000000000000000 30000000000000000, scaled 30000000000000000 30000000000000000, scaled 30000000000000000 30000000000000000) -- three
  | 4 => (scaled 40000000000000000 40000000000000000, scaled 40000000000000000 40000000000000000, scaled 40000000000000000 40000000000000000) -- four
  | 5 => (scaled 60000000000000000 60000000000000000, scaled 60000000000000000 60000000000000000, scaled 60000000000000000 60000000000000000) -- six
  | 6 => (scaled 381944444444444 381944444444445, scaled 381944444444444 381944444444445, scaled 381944444444444 381944444444445) -- v0
  | 7 => (scaled 244020061728395 244020061728396, scaled 244020061728395 244020061728396, scaled 244020061728395 244020061728396) -- w0
  | 8 => (scaled 1137678000000000 1137678400000000, scaled 1137678400000000 1137678400000000, scaled 1137678000000000 1137678000000000) -- oneMinus
  | 9 => (scaled 1008246831324480 1008247231324480, scaled 1008247185817344 1008247185817344, scaled 1008246876831600 1008246876831600) -- prodX
  | 10 => (scaled 504123415662240 504123615662240, scaled 504123592908672 504123592908672, scaled 504123438415800 504123438415800) -- vx
  | 11 => (scaled 11137678000000000 11137678400000000, scaled 11137678400000000 11137678400000000, scaled 11137678000000000 11137678000000000) -- twoMinus
  | 12 => (scaled 561476427590618 561476670509124, scaled 561476645166930 561476645166931, scaled 561476452932801 561476452932802) -- wvx
  | 13 => (scaled 187158809196872 187158890169708, scaled 187158881722310 187158881722311, scaled 187158817644267 187158817644268) -- wx
  | 14 => (scaled 56861171558687 56861252531524, scaled 56861180006084 56861180006086, scaled 56861244084127 56861244084129) -- deltaW
  | 15 => (scaled 12301622700862 12301627581265, scaled 12301627026031 12301627026032, scaled 12301623256095 12301623256096) -- kLeft
  | 16 => (scaled 7148426740158 7148429832871, scaled 7148429510227 7148429510228, scaled 7148427062801 7148427062802) -- kRight
  | 17 => (scaled 5153192867991 5153200841107, scaled 5153197515803 5153197515805, scaled 5153196193293 5153196193295) -- kTop
  | 18 => (scaled 906274947976930 906277640760239, scaled 906276921311066 906276921311451, scaled 906275667424475 906275667424859) -- mass
  | 19 => (scaled 122178971217795 122179171217796, scaled 122179148464227 122179148464228, scaled 122178993971355 122178993971356) -- deltaV
  | 20 => (scaled 11072774078428 11072825104131, scaled 11072814251856 11072814251862, scaled 11072784930664 11072784930669) -- gapTop
  | 21 => (scaled 1947332073328710 1947343820150210, scaled 1947341622293249 1947341622294374, scaled 1947334271174452 1947334271175401) -- gap
  | 22 => (scaled 379210220381469 379214795387722, scaled 379213939391570 379213939392009, scaled 379211076369053 379211076369424) -- gapSq
  | 23 => (scaled 3625099791907720 3625110563040956, scaled 3625107685244264 3625107685245804, scaled 3625102669697900 3625102669699436) -- fourK
  | 24 => (scaled 4004310012289189 4004325358428678, scaled 4004321624635834 4004321624637813, scaled 4004313746066953 4004313746068860) -- rad1
  | 25 => (scaled 6327961766863947 6327973892509891, scaled 6327970942281446 6327970942283011, scaled 6327964717084753 6327964717086261) -- sqrt1
  | 26 => (scaled 8275293840192657 8275317712660101, scaled 8275312564574695 8275312564577385, scaled 8275298988259205 8275298988261662) -- sumN
  | 27 => (scaled 4137646920096328 4137658856330051, scaled 4137656282287347 4137656282288693, scaled 4137649494129602 4137649494130831) -- n
  | 28 => (scaled 2190303099946118 2190326783001341, scaled 2190314659992973 2190314659995444, scaled 2190315222954201 2190315222956379) -- p
  | 29 => (scaled 2692553040629984 2692561040919425, scaled 2692555178115752 2692555178116908, scaled 2692558903426888 2692558903428041) -- t
  | 30 => (scaled 2065137666199865 2065144695740529, scaled 2065140105868270 2065140105869159, scaled 2065142256065091 2065142256065978) -- m
  | 31 => (scaled 854481050412679 854486423993383, scaled 854483993284940 854483993285587, scaled 854483481111338 854483481111960) -- P
  | 32 => (scaled 6202784586296193 6202803552070580, scaled 6202796388155617 6202796388157852, scaled 6202791750194693 6202791750196809) -- S
  | 33 => (scaled 2563443151238037 2563459271980149, scaled 2563451979854820 2563451979856761, scaled 2563450443334014 2563450443335880) -- threeP
  | 34 => (scaled 4132716971799509 4132755597612720, scaled 4132735978161184 4132735978165803, scaled 4132736591152972 4132736591157391) -- lFrac
  | 35 => (scaled 25867244402387280 25867283028200491, scaled 25867264021834197 25867264021838816, scaled 25867263408842609 25867263408847028) -- lHead
  | 36 => (scaled 17004922402387280 17004961428200491, scaled 17004942421834197 17004942421838816, scaled 17004941408842609 17004941408847028) -- L
  | 37 => (scaled 73013786551435 73014704878900, scaled 73014289478017 73014289478129, scaled 73014201949215 73014201949322) -- PSq
  | 38 => (scaled 438082719308610 438088229273400, scaled 438085736868102 438085736868774, scaled 438085211695290 438085211695932) -- sixPSq
  | 39 => (scaled 5497107181927981 5497124238119325, scaled 5497117641115350 5497117641117332, scaled 5497113778916893 5497113778918769) -- sx
  | 40 => (scaled 796930722923749 796943218996416, scaled 796937168656004 796937168657515, scaled 796936773212391 796936773213832) -- E
  | 41 => (scaled 28916738591121278 28916871317458649, scaled 28916806676989628 28916806677005338, scaled 28916803231817005 28916803231832035) -- lSq
  | 42 => (scaled 3187722891694996 3187772875985664, scaled 3187748674624016 3187748674630060, scaled 3187747092849564 3187747092855328) -- fourE
  | 43 => (scaled 25728965715135614 25729148425763653, scaled 25729058002359568 25729058002381322, scaled 25729056138961677 25729056138982471) -- disc
  | 44 => (scaled 16040251156118352 16040308109810003, scaled 16040279923480003 16040279923486785, scaled 16040279342630438 16040279342636921) -- sqrt2
  | 45 => (scaled 964614292577277 964710272082139, scaled 964662498347412 964662498358813, scaled 964662066205688 964662066216590) -- gTop
  | 46 => (scaled 482307146288638 482355136041070, scaled 482331249173706 482331249179407, scaled 482331033102844 482331033108295) -- g
  | 47 => (scaled 9517644863958930 9517692853711362, scaled 9517668750820593 9517668750826294, scaled 9517668966891705 9517668966897156) -- gComp
  | 48 => (scaled 459042813372474 459090803124907, scaled 459066905780484 459066905786186, scaled 459066710553175 459066710558627) -- gProd
  | 49 => (scaled 229521406686237 229545401562454, scaled 229533452890242 229533452893093, scaled 229533355276587 229533355279314) -- vg
  | 50 => (scaled 1084002457098916 1084031825555837, scaled 1084017446175182 1084017446178680, scaled 1084016836387925 1084016836391274) -- qTop
  | 51 => (scaled 1747600819531131 1747653510248910, scaled 1747627002951036 1747627002957306, scaled 1747627326604234 1747627326610230) -- q
  | 52 => (scaled 4757690706829849 4757705736659954, scaled 4757695283984022 4757695283986067, scaled 4757701159491979 4757701159494019) -- mtSum
  | 53 => (scaled 831454417833149 831482113140515, scaled 831467675010327 831467675013668, scaled 831468855814483 831468855817693) -- termV
  | 54 => (scaled 556049270244595 556052815161235, scaled 556050368559012 556050368559491, scaled 556051716841115 556051716841593) -- mt
  | 55 => (scaled 275401602671914 275432842895920, scaled 275417306450836 275417306454656, scaled 275417138972890 275417138976578) -- V
  | 56 => (scaled 360903627789549 360915737668286, scaled 360909461389254 360909461390706, scaled 360909904002447 360909904003841) -- qm
  | 57 => (scaled 97175216037914 97178765430033, scaled 97176863909460 97176863909893, scaled 97177117535673 97177117536091) -- W
  | 58 => (scaled 291525648113742 291536296290099, scaled 291530591728380 291530591729679, scaled 291531352607019 291531352608273) -- threeW
  | 59 => (scaled 10584273285953161 10585860556425530, scaled 10585049846037066 10585049846231045, scaled 10585083909095845 10585083909283117) -- yFrac
  | 60 => (scaled 9414139443574470 9415726714046839, scaled 9414950153768955 9414950153962934, scaled 9414916090716883 9414916090904155) -- y
  | 61 => (scaled 584273285953161 585860556425530, scaled 585049846037066 585049846231045, scaled 585083909095845 585083909283117) -- yComp
  | 62 => (scaled 550043018711851 551630289184221, scaled 550821513790917 550821513984897, scaled 550851591016600 550851591203873) -- yProd
  | 63 => (scaled 275021509355925 275815144592111, scaled 275410756895458 275410756992449, scaled 275425795508300 275425795601937) -- vy
  | 64 => (scaled (-411333539995) 413541920197, scaled (-6549559198) (-6549458387), scaled 8656531722 8656629047) -- res
  | _ => default

private def cell (mode : Mode) (i : ℕ) : Box :=
  match mode with
  | .window => (row i).1
  | .leftEnd => (row i).2.1
  | .rightEnd => (row i).2.2

private structure Trace (mode : Mode) (x : ℝ) : Prop where
  hd : (cell mode 14).Holds (delta x)
  hk : (cell mode 18).Holds (K x)
  hn : (cell mode 27).Holds (n x)
  hp : (cell mode 28).Holds (p x)
  ht : (cell mode 29).Holds (t x)
  hm : (cell mode 30).Holds (m x)
  hs : (cell mode 32).Holds (S x)
  hdisc : (cell mode 43).Holds (disc x)
  hg : (cell mode 46).Holds (g x)
  hq : (cell mode 51).Holds (q x)
  hv : (cell mode 55).Holds (V x)
  hy : (cell mode 60).Holds (y x)
  hres : (cell mode 64).Holds (residual x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem trace (mode : Mode) (x : ℝ) (h0 : (cell mode 0).Holds x) : Trace mode x := by
  have h1 : (cell mode 1).Holds ((1 : ℝ)) := by simpa using literal (cell mode 1) (1:ℚ) (by cases mode <;> decide +kernel)
  have h2 : (cell mode 2).Holds ((2 : ℝ)) := by simpa using literal (cell mode 2) (2:ℚ) (by cases mode <;> decide +kernel)
  have h3 : (cell mode 3).Holds ((3 : ℝ)) := by simpa using literal (cell mode 3) (3:ℚ) (by cases mode <;> decide +kernel)
  have h4 : (cell mode 4).Holds ((4 : ℝ)) := by simpa using literal (cell mode 4) (4:ℚ) (by cases mode <;> decide +kernel)
  have h5 : (cell mode 5).Holds ((6 : ℝ)) := by simpa using literal (cell mode 5) (6:ℚ) (by cases mode <;> decide +kernel)
  have h6 : (cell mode 6).Holds (v a₀) := by
    convert literal (cell mode 6) (11/288:ℚ) (by cases mode <;> decide +kernel) using 1 <;> norm_num [a₀,v,w]
  have h7 : (cell mode 7).Holds (w a₀) := by
    convert literal (cell mode 7) (253/10368:ℚ) (by cases mode <;> decide +kernel) using 1 <;> norm_num [a₀,v,w]
  have h8 : (cell mode 8).Holds (1-x) := boundSub h1 h0 (by cases mode <;> decide +kernel)
  have h9 : (cell mode 9).Holds (x*(1-x)) := boundMul h0 h8 (by cases mode <;> decide +kernel)
  have h10 : (cell mode 10).Holds (v x) := boundDiv h9 h2 (by cases mode <;> decide +kernel)
  have h11 : (cell mode 11).Holds (2-x) := boundSub h2 h0 (by cases mode <;> decide +kernel)
  have h12 : (cell mode 12).Holds ((2-x)*v x) := boundMul h11 h10 (by cases mode <;> decide +kernel)
  have h13 : (cell mode 13).Holds (w x) := boundDiv h12 h3 (by cases mode <;> decide +kernel)
  have h14 : (cell mode 14).Holds (delta x) := boundSub h7 h13 (by cases mode <;> decide +kernel)
  have h15 : (cell mode 15).Holds (w a₀*v x) := boundMul h7 h10 (by cases mode <;> decide +kernel)
  have h16 : (cell mode 16).Holds (w x*v a₀) := boundMul h13 h6 (by cases mode <;> decide +kernel)
  have h17 : (cell mode 17).Holds (w a₀*v x-w x*v a₀) := boundSub h15 h16 (by cases mode <;> decide +kernel)
  have h18 : (cell mode 18).Holds (K x) := boundDiv h17 h14 (by cases mode <;> decide +kernel)
  have h19 : (cell mode 19).Holds (v x-v a₀) := boundSub h10 h6 (by cases mode <;> decide +kernel)
  have h20 : (cell mode 20).Holds (K x*(v x-v a₀)) := boundMul h18 h19 (by cases mode <;> decide +kernel)
  have h21 : (cell mode 21).Holds (gap x) := boundDiv h20 h14 (by cases mode <;> decide +kernel)
  have h22 : (cell mode 22).Holds (gap x*gap x) := boundMul h21 h21 (by cases mode <;> decide +kernel)
  have h23 : (cell mode 23).Holds (4*K x) := boundMul h4 h18 (by cases mode <;> decide +kernel)
  have h24 : (cell mode 24).Holds (gap x*gap x+4*K x) := boundAdd h22 h23 (by cases mode <;> decide +kernel)
  have h25 : (cell mode 25).Holds (Real.sqrt (gap x*gap x+4*K x)) := boundSqrt h24 (by cases mode <;> decide +kernel)
  have h26 : (cell mode 26).Holds (gap x+Real.sqrt (gap x*gap x+4*K x)) := boundAdd h21 h25 (by cases mode <;> decide +kernel)
  have h27 : (cell mode 27).Holds (n x) := by simpa only [n,pow_two] using (boundDiv h26 h2 (out := cell mode 27) (by cases mode <;> decide +kernel))
  have h28 : (cell mode 28).Holds (p x) := boundSub h27 h21 (by cases mode <;> decide +kernel)
  have h29 : (cell mode 29).Holds (t x) := boundDiv h7 h18 (by cases mode <;> decide +kernel)
  have h30 : (cell mode 30).Holds (m x) := boundDiv h13 h18 (by cases mode <;> decide +kernel)
  have h31 : (cell mode 31).Holds (P x) := boundMul h27 h30 (by cases mode <;> decide +kernel)
  have h32 : (cell mode 32).Holds (S x) := boundAdd h27 h30 (by cases mode <;> decide +kernel)
  have h33 : (cell mode 33).Holds (3*P x) := boundMul h3 h31 (by cases mode <;> decide +kernel)
  have h34 : (cell mode 34).Holds (3*P x/S x) := boundDiv h33 h32 (by cases mode <;> decide +kernel)
  have h35 : (cell mode 35).Holds (3-3*P x/S x) := boundSub h3 h34 (by cases mode <;> decide +kernel)
  have h36 : (cell mode 36).Holds (L x) := boundSub h35 h0 (by cases mode <;> decide +kernel)
  have h37 : (cell mode 37).Holds (P x*P x) := boundMul h31 h31 (by cases mode <;> decide +kernel)
  have h38 : (cell mode 38).Holds (6*(P x*P x)) := boundMul h5 h37 (by cases mode <;> decide +kernel)
  have h39 : (cell mode 39).Holds (S x*x) := boundMul h32 h0 (by cases mode <;> decide +kernel)
  have h40 : (cell mode 40).Holds (E x) := by simpa only [E,pow_two] using (boundDiv h38 h39 (out := cell mode 40) (by cases mode <;> decide +kernel))
  have h41 : (cell mode 41).Holds (L x*L x) := boundMul h36 h36 (by cases mode <;> decide +kernel)
  have h42 : (cell mode 42).Holds (4*E x) := boundMul h4 h40 (by cases mode <;> decide +kernel)
  have h43 : (cell mode 43).Holds (disc x) := by simpa only [disc,pow_two] using (boundSub h41 h42 (out := cell mode 43) (by cases mode <;> decide +kernel))
  have h44 : (cell mode 44).Holds (Real.sqrt (disc x)) := boundSqrt h43 (by cases mode <;> decide +kernel)
  have h45 : (cell mode 45).Holds (L x-Real.sqrt (disc x)) := boundSub h36 h44 (by cases mode <;> decide +kernel)
  have h46 : (cell mode 46).Holds (g x) := boundDiv h45 h2 (by cases mode <;> decide +kernel)
  have h47 : (cell mode 47).Holds (1-g x) := boundSub h1 h46 (by cases mode <;> decide +kernel)
  have h48 : (cell mode 48).Holds (g x*(1-g x)) := boundMul h46 h47 (by cases mode <;> decide +kernel)
  have h49 : (cell mode 49).Holds (v (g x)) := boundDiv h48 h2 (by cases mode <;> decide +kernel)
  have h50 : (cell mode 50).Holds (v (g x)+P x) := boundAdd h49 h31 (by cases mode <;> decide +kernel)
  have h51 : (cell mode 51).Holds (q x) := boundDiv h50 h32 (by cases mode <;> decide +kernel)
  have h52 : (cell mode 52).Holds (m x+t x) := boundAdd h30 h29 (by cases mode <;> decide +kernel)
  have h53 : (cell mode 53).Holds (q x*(m x+t x)) := boundMul h51 h52 (by cases mode <;> decide +kernel)
  have h54 : (cell mode 54).Holds (m x*t x) := boundMul h30 h29 (by cases mode <;> decide +kernel)
  have h55 : (cell mode 55).Holds (V x) := boundSub h53 h54 (by cases mode <;> decide +kernel)
  have h56 : (cell mode 56).Holds (q x*m x) := boundMul h51 h30 (by cases mode <;> decide +kernel)
  have h57 : (cell mode 57).Holds (W x) := boundMul h56 h29 (by cases mode <;> decide +kernel)
  have h58 : (cell mode 58).Holds (3*W x) := boundMul h3 h57 (by cases mode <;> decide +kernel)
  have h59 : (cell mode 59).Holds (3*W x/V x) := boundDiv h58 h55 (by cases mode <;> decide +kernel)
  have h60 : (cell mode 60).Holds (y x) := boundSub h2 h59 (by cases mode <;> decide +kernel)
  have h61 : (cell mode 61).Holds (1-y x) := boundSub h1 h60 (by cases mode <;> decide +kernel)
  have h62 : (cell mode 62).Holds (y x*(1-y x)) := boundMul h60 h61 (by cases mode <;> decide +kernel)
  have h63 : (cell mode 63).Holds (v (y x)) := boundDiv h62 h2 (by cases mode <;> decide +kernel)
  have h64 : (cell mode 64).Holds (residual x) := boundSub h63 h55 (by cases mode <;> decide +kernel)
  exact ⟨h14,h18,h27,h28,h29,h30,h32,h43,h46,h51,h55,h60,h64⟩

/-- Simple bounds used in the circuit proof and continuity argument. -/
structure Controls (x : ℝ) : Prop where
  xBand : 88/100 < x ∧ x < 89/100
  deltaPos : 0 < delta x
  kPos : 0 < K x
  sPos : 0 < S x
  discPos : 0 < disc x
  vPos : 0 < V x
  nBand : 4137/10000 < n x ∧ n x < 4138/10000
  pBand : 2190/10000 < p x ∧ p x < 2191/10000
  tBand : 2692/10000 < t x ∧ t x < 2693/10000
  mBand : 2065/10000 < m x ∧ m x < 2066/10000
  gBand : 482/10000 < g x ∧ g x < 483/10000
  qBand : 1747/10000 < q x ∧ q x < 1748/10000
  yBand : 9414/10000 < y x ∧ y x < 9416/10000

theorem controls {x : ℝ} (hx : x ∈ Set.Icc left right) : Controls x := by
  have h0 : (cell .window 0).Holds x := hx
  have z := trace .window x h0
  constructor
  · have h := loosen h0 (88/100) (89/100) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := (loosen z.hd 0 (1/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hk 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hs 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hdisc 0 (300/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hv 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := loosen z.hn (4137/10000) (4138/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hp (2190/10000) (2191/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.ht (2692/10000) (2693/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hm (2065/10000) (2066/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hg (482/10000) (483/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hq (1747/10000) (1748/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hy (9414/10000) (9416/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h

theorem end_signs : residual left < 0 ∧ 0 < residual right := by
  have l := (trace .leftEnd left ⟨le_rfl,le_rfl⟩).hres
  have r := (trace .rightEnd right ⟨le_rfl,le_rfl⟩).hres
  constructor
  · have h := (loosen l (-1) 0 (by decide +kernel)).2
    exact_mod_cast h
  · have h := (loosen r 0 1 (by decide +kernel)).1
    exact_mod_cast h

end
end ChemProofs.CPERecovery.Collision
