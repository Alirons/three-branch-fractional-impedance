module

public import ChemProofs.CPEIntervalEnclosure

/-! Kernel-checked interval and endpoint signs for the degree-eight example. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic
noncomputable section

open Enclosure
open Collision (v w)

def firstOrder : ℝ := 1/2
abbrev delta := Collision.Pencil.delta firstOrder
abbrev K := Collision.Pencil.K firstOrder
abbrev gap := Collision.Pencil.gap firstOrder
abbrev n := Collision.Pencil.n firstOrder
abbrev p := Collision.Pencil.p firstOrder
abbrev t := Collision.Pencil.t firstOrder
abbrev m := Collision.Pencil.m firstOrder
abbrev P := Collision.Pencil.P firstOrder
abbrev S := Collision.Pencil.S firstOrder
abbrev L := Collision.Pencil.L firstOrder
abbrev E := Collision.Pencil.E firstOrder
abbrev disc := Collision.Pencil.disc firstOrder
abbrev g := Collision.Pencil.g firstOrder
abbrev q := Collision.Pencil.q firstOrder
abbrev V := Collision.Pencil.V firstOrder
abbrev W := Collision.Pencil.W firstOrder
abbrev y := Collision.Pencil.y firstOrder
abbrev residual := Collision.Pencil.residual firstOrder

def left : ℝ := ((4596853400000000/10000000000000000 : ℚ) : ℝ)
def right : ℝ := ((4596853600000000/10000000000000000 : ℚ) : ℝ)

private inductive Mode | window | leftEnd | rightEnd

-- Outward enclosures on the interval, its left endpoint, and its right endpoint.
private def row : ℕ → Box × Box × Box
  | 0 => (scaled 4596853400000000 4596853600000000, scaled 4596853400000000 4596853400000000, scaled 4596853600000000 4596853600000000) -- x
  | 1 => (scaled 10000000000000000 10000000000000000, scaled 10000000000000000 10000000000000000, scaled 10000000000000000 10000000000000000) -- one
  | 2 => (scaled 20000000000000000 20000000000000000, scaled 20000000000000000 20000000000000000, scaled 20000000000000000 20000000000000000) -- two
  | 3 => (scaled 30000000000000000 30000000000000000, scaled 30000000000000000 30000000000000000, scaled 30000000000000000 30000000000000000) -- three
  | 4 => (scaled 40000000000000000 40000000000000000, scaled 40000000000000000 40000000000000000, scaled 40000000000000000 40000000000000000) -- four
  | 5 => (scaled 60000000000000000 60000000000000000, scaled 60000000000000000 60000000000000000, scaled 60000000000000000 60000000000000000) -- six
  | 6 => (scaled 1250000000000000 1250000000000000, scaled 1250000000000000 1250000000000000, scaled 1250000000000000 1250000000000000) -- v0
  | 7 => (scaled 625000000000000 625000000000000, scaled 625000000000000 625000000000000, scaled 625000000000000 625000000000000) -- w0
  | 8 => (scaled 5403146400000000 5403146600000000, scaled 5403146600000000 5403146600000000, scaled 5403146400000000 5403146400000000) -- oneMinus
  | 9 => (scaled 2483747189953776 2483747389953776, scaled 2483747281890844 2483747281890844, scaled 2483747298016704 2483747298016704) -- prodX
  | 10 => (scaled 1241873594976888 1241873694976888, scaled 1241873640945422 1241873640945422, scaled 1241873649008352 1241873649008352) -- vx
  | 11 => (scaled 15403146400000000 15403146600000000, scaled 15403146600000000 15403146600000000, scaled 15403146400000000 15403146400000000) -- twoMinus
  | 12 => (scaled 1912876079372331 1912876258241269, scaled 1912876175015809 1912876175015810, scaled 1912876162597786 1912876162597787) -- wvx
  | 13 => (scaled 637625359790777 637625419413757, scaled 637625391671936 637625391671937, scaled 637625387532595 637625387532596) -- wx
  | 14 => (scaled 12625359790777 12625419413757, scaled 12625391671936 12625391671937, scaled 12625387532595 12625387532596) -- w(x) - w(1/2)
  | 15 => (scaled 77617099686055 77617105936056, scaled 77617102559088 77617102559089, scaled 77617103063022 77617103063022) -- kLeft
  | 16 => (scaled 79703169973847 79703177426720, scaled 79703173958992 79703173958993, scaled 79703173441574 79703173441575) -- kRight
  | 17 => (scaled 2086064037791 2086077740665, scaled 2086071399903 2086071399905, scaled 2086070378552 2086070378553) -- positive numerator for K
  | 18 => (scaled 1652273060741228 1652291717016183, scaled 1652282522481896 1652282522483612, scaled 1652282255230756 1652282255231680) -- mass
  | 19 => (scaled 8126305023112 8126405023112, scaled 8126359054578 8126359054578, scaled 8126350991648 8126350991648) -- v(1/2) - v(x)
  | 20 => (scaled 1342687487305 1342719170881, scaled 1342704103729 1342704103731, scaled 1342702554327 1342702554329) -- gapTop
  | 21 => (scaled 1063479511692079 1063509629136966, scaled 1063495009595216 1063495009596885, scaled 1063494131059687 1063494131061357) -- gap
  | 22 => (scaled 113098867178882 113105273126705, scaled 113102163543392 113102163543748, scaled 113101976679839 113101976680196) -- gapSq
  | 23 => (scaled 6609092242964912 6609166868064732, scaled 6609130089927584 6609130089934448, scaled 6609129020923024 6609129020926720) -- fourK
  | 24 => (scaled 6722191110143794 6722272141191437, scaled 6722232253470976 6722232253478196, scaled 6722230997602863 6722230997606916) -- rad1
  | 25 => (scaled 8198896944189379 8198946359863222, scaled 8198922034920795 8198922034925199, scaled 8198921269046839 8198921269049311) -- sqrt1
  | 26 => (scaled 9262376455881458 9262455989000188, scaled 9262417044516011 9262417044522084, scaled 9262415400106526 9262415400110668) -- sumN
  | 27 => (scaled 4631188227940729 4631227994500094, scaled 4631208522258005 4631208522261042, scaled 4631207700053263 4631207700055334) -- n
  | 28 => (scaled 3567678598803763 3567748482808015, scaled 3567713512661120 3567713512665826, scaled 3567713568991906 3567713568995647) -- p
  | 29 => (scaled 3782625026582267 3782667737254145, scaled 3782646075929783 3782646075933713, scaled 3782646687761974 3782646687764091) -- t
  | 30 => (scaled 3859036229644985 3859080163951298, scaled 3859057897153664 3859057897157679, scaled 3859058496292985 3859058496295150) -- m
  | 31 => (scaled 1787192315792863 1787228008831127, scaled 1787210182118510 1787210182121542, scaled 1787210142298803 1787210142300606) -- P
  | 32 => (scaled 8490224457585714 8490308158451392, scaled 8490266419411669 8490266419418721, scaled 8490266196346248 8490266196350484) -- S
  | 33 => (scaled 5361576947378589 5361684026493381, scaled 5361630546355530 5361630546364626, scaled 5361630426896409 5361630426901818) -- threeP
  | 34 => (scaled 6314937982600298 6315126358883136, scaled 6315032157403853 6315032157419813, scaled 6315032182620010 6315032182629532) -- lFrac
  | 35 => (scaled 23684873641116864 23685062017399702, scaled 23684967842580187 23684967842596147, scaled 23684967817370468 23684967817379990) -- lHead
  | 36 => (scaled 19088020041116864 19088208617399702, scaled 19088114442580187 19088114442596147, scaled 19088114217370468 19088114217379990) -- L
  | 37 => (scaled 319405637362905 319418395555048, scaled 319412023506807 319412023507892, scaled 319412009273570 319412009274216) -- PSq
  | 38 => (scaled 1916433824177430 1916510373330288, scaled 1916472141040842 1916472141047352, scaled 1916472055641420 1916472055645296) -- sixPSq
  | 39 => (scaled 3902831716461604 3902870362328666, scaled 3902851005697835 3902851005701078, scaled 3902851072963255 3902851072965203) -- sx
  | 40 => (scaled 4910318935200247 4910563694680231, scaled 4910441465076071 4910441465096832, scaled 4910441161633601 4910441161645984) -- E
  | 41 => (scaled 36435250909007904 36435970822137225, scaled 36435611297303832 36435611297364762, scaled 36435610437538059 36435610437574411) -- lSq
  | 42 => (scaled 19641275740800988 19642254778720924, scaled 19641765860304284 19641765860387328, scaled 19641764646534404 19641764646583936) -- fourE
  | 43 => (scaled 16792996130286980 16794695081336237, scaled 16793845436916504 16793845437060478, scaled 16793845790954123 16793845791040007) -- disc
  | 44 => (scaled 12958779313765235 12959434818438742, scaled 12959107005081987 12959107005137537, scaled 12959107141679986 12959107141713124) -- sqrt2
  | 45 => (scaled 6128585222678122 6129429303634467, scaled 6129007437442650 6129007437514160, scaled 6129007075657344 6129007075700004) -- gTop
  | 46 => (scaled 3064292611339061 3064714651817234, scaled 3064503718721325 3064503718757080, scaled 3064503537828672 3064503537850002) -- g
  | 47 => (scaled 6935285348182766 6935707388660939, scaled 6935496281242920 6935496281278675, scaled 6935496462149998 6935496462171328) -- gComp
  | 48 => (scaled 2125174364996449 2125596405474623, scaled 2125385414504684 2125385414540440, scaled 2125385344485690 2125385344507021) -- gProd
  | 49 => (scaled 1062587182498224 1062798202737312, scaled 1062692707252342 1062692707270220, scaled 1062692672242845 1062692672253511) -- vg
  | 50 => (scaled 2849779498291087 2850026211568439, scaled 2849902889370852 2849902889391762, scaled 2849902814541648 2849902814554117) -- qTop
  | 51 => (scaled 3356508910049831 3356832585294070, scaled 3356670743396964 3356670743424381, scaled 3356670743452861 3356670743469223) -- q
  | 52 => (scaled 7641661256227252 7641747901205443, scaled 7641703973083447 7641703973091392, scaled 7641705184054959 7641705184059241) -- mtSum
  | 53 => (scaled 2564930409410935 2565206836336901, scaled 2565068415614954 2565068415638573, scaled 2565068822140934 2565068822154875) -- termV
  | 54 => (scaled 1459728702074279 1459761803165602, scaled 1459745021145414 1459745021148451, scaled 1459745483888236 1459745483889873) -- mt
  | 55 => (scaled 1105168606245333 1105478134262622, scaled 1105323394466503 1105323394493159, scaled 1105323338251061 1105323338266639) -- V
  | 56 => (scaled 1295288948900849 1295428604361370, scaled 1295358674045071 1295358674057000, scaled 1295358875177985 1295358875185027) -- qm
  | 57 => (scaled 489959239476779 490017598763392, scaled 489988340529819 489988340534841, scaled 489988495865508 489988495868447) -- W
  | 58 => (scaled 1469877718430337 1470052796290176, scaled 1469965021589457 1469965021604523, scaled 1469965487596524 1469965487605341) -- threeW
  | 59 => (scaled 13296307478851921 13301615590443614, scaled 13298958738347366 13298958738804389, scaled 13298963630874875 13298963631142075) -- yFrac
  | 60 => (scaled 6698384409556386 6703692521148079, scaled 6701041261195611 6701041261652634, scaled 6701036368857925 6701036369125125) -- y
  | 61 => (scaled 3296307478851921 3301615590443614, scaled 3298958738347366 3298958738804389, scaled 3298963630874875 3298963631142075) -- yComp
  | 62 => (scaled 2207993462544582 2213301574136276, scaled 2210645862464751 2210645862921775, scaled 2210647527003212 2210647527270413) -- yProd
  | 63 => (scaled 1103996731272291 1106650787068138, scaled 1105322931232375 1105322931460888, scaled 1105323763501606 1105323763635207) -- vy
  | 64 => (scaled (-1481402990331) 1482180822805, scaled (-463260784) (-463005615), scaled 425234967 425384146) -- res
  | _ => default

private def cell (mode : Mode) (i : ℕ) : Box :=
  match mode with
  | .window => (row i).1
  | .leftEnd => (row i).2.1
  | .rightEnd => (row i).2.2

private theorem flipped (a b c d : ℝ) : (a-b)/(c-d) = (b-a)/(d-c) := by
  rw [show b-a = -(a-b) by ring, show d-c = -(c-d) by ring, neg_div_neg_eq]

private structure Trace (mode : Mode) (x : ℝ) : Prop where
  hd : (cell mode 14).Holds (w x-w firstOrder)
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
  have h6 : (cell mode 6).Holds (v firstOrder) := by
    convert literal (cell mode 6) (1/8:ℚ) (by cases mode <;> decide +kernel) using 1 <;> norm_num [firstOrder,v,w]
  have h7 : (cell mode 7).Holds (w firstOrder) := by
    convert literal (cell mode 7) (1/16:ℚ) (by cases mode <;> decide +kernel) using 1 <;> norm_num [firstOrder,v,w]
  have h8 : (cell mode 8).Holds (1-x) := boundSub h1 h0 (by cases mode <;> decide +kernel)
  have h9 : (cell mode 9).Holds (x*(1-x)) := boundMul h0 h8 (by cases mode <;> decide +kernel)
  have h10 : (cell mode 10).Holds (v x) := boundDiv h9 h2 (by cases mode <;> decide +kernel)
  have h11 : (cell mode 11).Holds (2-x) := boundSub h2 h0 (by cases mode <;> decide +kernel)
  have h12 : (cell mode 12).Holds ((2-x)*v x) := boundMul h11 h10 (by cases mode <;> decide +kernel)
  have h13 : (cell mode 13).Holds (w x) := boundDiv h12 h3 (by cases mode <;> decide +kernel)
  have h14 : (cell mode 14).Holds (w x-w firstOrder) := boundSub h13 h7 (by cases mode <;> decide +kernel)
  have h15 : (cell mode 15).Holds (w firstOrder*v x) := boundMul h7 h10 (by cases mode <;> decide +kernel)
  have h16 : (cell mode 16).Holds (w x*v firstOrder) := boundMul h13 h6 (by cases mode <;> decide +kernel)
  have h17 : (cell mode 17).Holds (w x*v firstOrder-w firstOrder*v x) := boundSub h16 h15 (by cases mode <;> decide +kernel)
  have h18 : (cell mode 18).Holds (K x) := by
    change (cell mode 18).Holds ((w firstOrder*v x-w x*v firstOrder)/(w firstOrder-w x))
    rw [flipped]
    exact boundDiv h17 h14 (by cases mode <;> decide +kernel)
  have h19 : (cell mode 19).Holds (v firstOrder-v x) := boundSub h6 h10 (by cases mode <;> decide +kernel)
  have h20 : (cell mode 20).Holds (K x*(v firstOrder-v x)) := boundMul h18 h19 (by cases mode <;> decide +kernel)
  have h21 : (cell mode 21).Holds (gap x) := by
    change (cell mode 21).Holds (K x*(v x-v firstOrder)/(w firstOrder-w x))
    rw [show K x*(v x-v firstOrder) = -(K x*(v firstOrder-v x)) by ring,
      show w firstOrder-w x = -(w x-w firstOrder) by ring, neg_div_neg_eq]
    exact boundDiv h20 h14 (by cases mode <;> decide +kernel)
  have h22 : (cell mode 22).Holds (gap x*gap x) := boundMul h21 h21 (by cases mode <;> decide +kernel)
  have h23 : (cell mode 23).Holds (4*K x) := boundMul h4 h18 (by cases mode <;> decide +kernel)
  have h24 : (cell mode 24).Holds (gap x*gap x+4*K x) := boundAdd h22 h23 (by cases mode <;> decide +kernel)
  have h25 : (cell mode 25).Holds (Real.sqrt (gap x*gap x+4*K x)) := boundSqrt h24 (by cases mode <;> decide +kernel)
  have h26 : (cell mode 26).Holds (gap x+Real.sqrt (gap x*gap x+4*K x)) := boundAdd h21 h25 (by cases mode <;> decide +kernel)
  have h27 : (cell mode 27).Holds (n x) := by simpa only [n,Collision.Pencil.n,pow_two] using (boundDiv h26 h2 (out := cell mode 27) (by cases mode <;> decide +kernel))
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
  have h40 : (cell mode 40).Holds (E x) := by simpa only [E,Collision.Pencil.E,pow_two] using (boundDiv h38 h39 (out := cell mode 40) (by cases mode <;> decide +kernel))
  have h41 : (cell mode 41).Holds (L x*L x) := boundMul h36 h36 (by cases mode <;> decide +kernel)
  have h42 : (cell mode 42).Holds (4*E x) := boundMul h4 h40 (by cases mode <;> decide +kernel)
  have h43 : (cell mode 43).Holds (disc x) := by simpa only [disc,Collision.Pencil.disc,pow_two] using (boundSub h41 h42 (out := cell mode 43) (by cases mode <;> decide +kernel))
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
  xBand : 45/100 < x ∧ x < 47/100
  deltaNeg : delta x < 0
  kPos : 0 < K x
  sPos : 0 < S x
  discPos : 0 < disc x
  vPos : 0 < V x
  nBand : 4631/10000 < n x ∧ n x < 4632/10000
  pBand : 3567/10000 < p x ∧ p x < 3568/10000
  tBand : 3782/10000 < t x ∧ t x < 3783/10000
  mBand : 3859/10000 < m x ∧ m x < 3860/10000
  gBand : 3064/10000 < g x ∧ g x < 3065/10000
  qBand : 3356/10000 < q x ∧ q x < 3357/10000
  yBand : 6698/10000 < y x ∧ y x < 6704/10000

theorem controls {x : ℝ} (hx : x ∈ Set.Icc left right) : Controls x := by
  have h0 : (cell .window 0).Holds x := hx
  have z := trace .window x h0
  constructor
  · have h := loosen h0 (45/100) (47/100) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := (loosen z.hd 0 (1/100) (by decide +kernel)).1
    have pos : 0 < w x-w firstOrder := by exact_mod_cast h
    exact sub_neg.mpr (sub_pos.mp pos)
  · have h := (loosen z.hk 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hs 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hdisc 0 (300/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := (loosen z.hv 0 (100/100) (by decide +kernel)).1
    exact_mod_cast h
  · have h := loosen z.hn (4631/10000) (4632/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hp (3567/10000) (3568/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.ht (3782/10000) (3783/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hm (3859/10000) (3860/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hg (3064/10000) (3065/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hq (3356/10000) (3357/10000) (by decide +kernel)
    norm_num at h ⊢ <;> exact h
  · have h := loosen z.hy (6698/10000) (6704/10000) (by decide +kernel)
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
end ChemProofs.CPERecovery.Octic
