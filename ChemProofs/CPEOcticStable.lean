module

public import ChemProofs.CPEOcticNarrowCells
import ChemProofs.CPERegisterEquations
public import ChemProofs.CPEOcticRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Identify the expression evaluated by the checker with the physical pencil.
    The expression remains meaningful at x=c on the boundary of the physical arc. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
noncomputable section

structure Equations (c x : ℝ) (z : Quantity → ℝ) : Prop where
  cv : z .c=c
  xv : z .x=x
  cb : z .cBar=1-c
  xb : z .xBar=1-x
  jE : z .j=3*(c+x)-2-c*c-c*x-x*x
  massE : z .mass=2*v c*v x/z .j
  gapE : z .gap=3*z .mass*(1-c-x)/z .j
  radE : z .rad=z .gap*z .gap+4*z .mass
  nE : z .n=(z .gap+Real.sqrt (z .rad))/2
  pE : z .p=z .mass/z .n
  mE : z .m=(2-x)*z .j/(6*v c)
  tE : z .t=(2-c)*z .j/(6*v x)
  prodE : z .prod=z .n*z .m
  totalE : z .total=z .n+z .m
  ellE : z .ell=3-3*z .prod/z .total-x
  discE : z .disc=z .ell*z .ell-24*z .prod*z .prod/(z .total*x)
  ellRE : z .ellR=z .ell+Real.sqrt (z .disc)
  gE : z .g=12*z .prod*z .prod/(z .total*x*z .ellR)
  gBarE : z .gBar=1-z .g
  qE : z .q=(v (z .g)+z .prod)/z .total
  coeffE : z .coeff=z .q*(z .m+z .t)-z .m*z .t
  wE : z .wLast=z .q*z .m*z .t
  yE : z .y=2-3*z .wLast/z .coeff
  yBarE : z .yBar=1-z .y
  resE : z .residual=v (z .y)-z .coeff
  pqE : z .pq=z .p-z .q
  mnE : z .mn=z .n-z .m
  tmE : z .tm=z .m-z .t
  cxE : z .cxGap=c-x
  xgE : z .xg=x-z .g
  ycE : z .yc=z .y-c
  aE : z .shiftA=c+z .n+z .t-z .p
  uE : z .shiftU=x+z .n+z .m-z .p
  vE : z .shiftV=z .g+z .n+z .m-z .q
  bE : z .shiftB=z .y+z .m+z .t-z .q
  pureE : z .pureGap=1/2-z .p
  rgE : z .gapMargin=(1/z .m-1/z .n)-(1/z .q-1/z .p)
  mbE : z .mBound=1/2-z .m
  recipE : z .reciprocal=z .t-z .n+3*(z .t*z .n)/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem equations (c x : ℝ) : Equations c x (atReal c x) := by
  let vreg := peek (realOps.lit 0) (run realOps program [x,c])
  have inputC : vreg 114=c := by rfl
  have inputX : vreg 113=x := by rfl
  have row := register_equation realOps program [x,c]
  have r112 : vreg 112=1 := row 112 (.lit 1) (by decide)
  have r111 : vreg 111=2 := row 111 (.lit 2) (by decide)
  have r110 : vreg 110=3 := row 110 (.lit 3) (by decide)
  have r109 : vreg 109=4 := row 109 (.lit 4) (by decide)
  have r108 : vreg 108=6 := row 108 (.lit 6) (by decide)
  have r107 : vreg 107=12 := row 107 (.lit 12) (by decide)
  have r106 : vreg 106=24 := row 106 (.lit 24) (by decide)
  have r105 : vreg 105=vreg 112-vreg 114 := row 105 (.sub 6 8) (by decide)
  have r104 : vreg 104=vreg 112-vreg 113 := row 104 (.sub 7 8) (by decide)
  have r103 : vreg 103=vreg 114*vreg 105 := row 103 (.mul 10 1) (by decide)
  have r102 : vreg 102=vreg 113*vreg 104 := row 102 (.mul 10 1) (by decide)
  have r101 : vreg 101=vreg 103/vreg 111 := row 101 (.div 1 9) (by decide)
  have r100 : vreg 100=vreg 102/vreg 111 := row 100 (.div 1 10) (by decide)
  have r99 : vreg 99=vreg 114+vreg 113 := row 99 (.add 14 13) (by decide)
  have r98 : vreg 98=vreg 110*vreg 99 := row 98 (.mul 11 0) (by decide)
  have r97 : vreg 97=vreg 98-vreg 111 := row 97 (.sub 0 13) (by decide)
  have r96 : vreg 96=vreg 114*vreg 114 := row 96 (.mul 17 17) (by decide)
  have r95 : vreg 95=vreg 114*vreg 113 := row 95 (.mul 18 17) (by decide)
  have r94 : vreg 94=vreg 113*vreg 113 := row 94 (.mul 18 18) (by decide)
  have r93 : vreg 93=vreg 97-vreg 96 := row 93 (.sub 3 2) (by decide)
  have r92 : vreg 92=vreg 93-vreg 95 := row 92 (.sub 0 2) (by decide)
  have r91 : vreg 91=vreg 92-vreg 94 := row 91 (.sub 0 2) (by decide)
  have r90 : vreg 90=vreg 111*vreg 101 := row 90 (.mul 20 10) (by decide)
  have r89 : vreg 89=vreg 90*vreg 100 := row 89 (.mul 0 10) (by decide)
  have r88 : vreg 88=vreg 89/vreg 91 := row 88 (.div 0 2) (by decide)
  have r87 : vreg 87=vreg 105-vreg 113 := row 87 (.sub 17 25) (by decide)
  have r86 : vreg 86=vreg 110*vreg 88 := row 86 (.mul 23 1) (by decide)
  have r85 : vreg 85=vreg 86*vreg 87 := row 85 (.mul 0 1) (by decide)
  have r84 : vreg 84=vreg 85/vreg 91 := row 84 (.div 0 6) (by decide)
  have r83 : vreg 83=vreg 84*vreg 84 := row 83 (.mul 0 0) (by decide)
  have r82 : vreg 82=vreg 109*vreg 88 := row 82 (.mul 26 5) (by decide)
  have r81 : vreg 81=vreg 83+vreg 82 := row 81 (.add 1 0) (by decide)
  have r80 : vreg 80=Real.sqrt (vreg 81) := row 80 (.sqrt 0) (by decide)
  have r79 : vreg 79=vreg 84+vreg 80 := row 79 (.add 4 0) (by decide)
  have r78 : vreg 78=vreg 79/vreg 111 := row 78 (.div 0 32) (by decide)
  have r77 : vreg 77=vreg 88/vreg 78 := row 77 (.div 10 0) (by decide)
  have r76 : vreg 76=vreg 111-vreg 113 := row 76 (.sub 34 36) (by decide)
  have r75 : vreg 75=vreg 111-vreg 114 := row 75 (.sub 35 38) (by decide)
  have r74 : vreg 74=vreg 76*vreg 91 := row 74 (.mul 1 16) (by decide)
  have r73 : vreg 73=vreg 75*vreg 91 := row 73 (.mul 1 17) (by decide)
  have r72 : vreg 72=vreg 108*vreg 101 := row 72 (.mul 35 28) (by decide)
  have r71 : vreg 71=vreg 108*vreg 100 := row 71 (.mul 36 28) (by decide)
  have r70 : vreg 70=vreg 74/vreg 72 := row 70 (.div 3 1) (by decide)
  have r69 : vreg 69=vreg 73/vreg 71 := row 69 (.div 3 1) (by decide)
  have r68 : vreg 68=vreg 78*vreg 70 := row 68 (.mul 9 1) (by decide)
  have r67 : vreg 67=vreg 78+vreg 70 := row 67 (.add 10 2) (by decide)
  have r66 : vreg 66=vreg 110*vreg 68 := row 66 (.mul 43 1) (by decide)
  have r65 : vreg 65=vreg 66/vreg 67 := row 65 (.div 0 1) (by decide)
  have r64 : vreg 64=vreg 110-vreg 65 := row 64 (.sub 45 0) (by decide)
  have r63 : vreg 63=vreg 64-vreg 113 := row 63 (.sub 0 49) (by decide)
  have r62 : vreg 62=vreg 63*vreg 63 := row 62 (.mul 0 0) (by decide)
  have r61 : vreg 61=vreg 106*vreg 68 := row 61 (.mul 44 6) (by decide)
  have r60 : vreg 60=vreg 61*vreg 68 := row 60 (.mul 0 7) (by decide)
  have r59 : vreg 59=vreg 67*vreg 113 := row 59 (.mul 7 53) (by decide)
  have r58 : vreg 58=vreg 60/vreg 59 := row 58 (.div 1 0) (by decide)
  have r57 : vreg 57=vreg 62-vreg 58 := row 57 (.sub 4 0) (by decide)
  have r56 : vreg 56=Real.sqrt (vreg 57) := row 56 (.sqrt 0) (by decide)
  have r55 : vreg 55=vreg 107*vreg 68 := row 55 (.mul 51 12) (by decide)
  have r54 : vreg 54=vreg 55*vreg 68 := row 54 (.mul 0 13) (by decide)
  have r53 : vreg 53=vreg 63+vreg 56 := row 53 (.add 9 2) (by decide)
  have r52 : vreg 52=vreg 59*vreg 53 := row 52 (.mul 6 0) (by decide)
  have r51 : vreg 51=vreg 54/vreg 52 := row 51 (.div 2 0) (by decide)
  have r50 : vreg 50=vreg 112-vreg 51 := row 50 (.sub 61 0) (by decide)
  have r49 : vreg 49=vreg 51*vreg 50 := row 49 (.mul 1 0) (by decide)
  have r48 : vreg 48=vreg 49/vreg 111 := row 48 (.div 0 62) (by decide)
  have r47 : vreg 47=vreg 48+vreg 68 := row 47 (.add 0 20) (by decide)
  have r46 : vreg 46=vreg 47/vreg 67 := row 46 (.div 0 20) (by decide)
  have r45 : vreg 45=vreg 70+vreg 69 := row 45 (.add 24 23) (by decide)
  have r44 : vreg 44=vreg 46*vreg 45 := row 44 (.mul 1 0) (by decide)
  have r43 : vreg 43=vreg 70*vreg 69 := row 43 (.mul 26 25) (by decide)
  have r42 : vreg 42=vreg 44-vreg 43 := row 42 (.sub 1 0) (by decide)
  have r41 : vreg 41=vreg 46*vreg 70 := row 41 (.mul 4 28) (by decide)
  have r40 : vreg 40=vreg 41*vreg 69 := row 40 (.mul 0 28) (by decide)
  have r39 : vreg 39=vreg 110*vreg 40 := row 39 (.mul 70 0) (by decide)
  have r38 : vreg 38=vreg 39/vreg 42 := row 38 (.div 0 3) (by decide)
  have r37 : vreg 37=vreg 111-vreg 38 := row 37 (.sub 73 0) (by decide)
  have r36 : vreg 36=vreg 112-vreg 37 := row 36 (.sub 75 0) (by decide)
  have r35 : vreg 35=vreg 37*vreg 36 := row 35 (.mul 1 0) (by decide)
  have r34 : vreg 34=vreg 35/vreg 111 := row 34 (.div 0 76) (by decide)
  have r33 : vreg 33=vreg 34-vreg 42 := row 33 (.sub 0 8) (by decide)
  have r32 : vreg 32=vreg 77-vreg 46 := row 32 (.sub 44 13) (by decide)
  have r31 : vreg 31=vreg 78-vreg 70 := row 31 (.sub 46 38) (by decide)
  have r30 : vreg 30=vreg 70-vreg 69 := row 30 (.sub 39 38) (by decide)
  have r29 : vreg 29=vreg 114-vreg 113 := row 29 (.sub 84 83) (by decide)
  have r28 : vreg 28=vreg 113-vreg 51 := row 28 (.sub 84 22) (by decide)
  have r27 : vreg 27=vreg 37-vreg 114 := row 27 (.sub 9 86) (by decide)
  have r26 : vreg 26=vreg 114+vreg 78 := row 26 (.add 87 51) (by decide)
  have r25 : vreg 25=vreg 26+vreg 69 := row 25 (.add 0 43) (by decide)
  have r24 : vreg 24=vreg 25-vreg 77 := row 24 (.sub 0 52) (by decide)
  have r23 : vreg 23=vreg 113+vreg 78 := row 23 (.add 89 54) (by decide)
  have r22 : vreg 22=vreg 23+vreg 70 := row 22 (.add 0 47) (by decide)
  have r21 : vreg 21=vreg 22-vreg 77 := row 21 (.sub 0 55) (by decide)
  have r20 : vreg 20=vreg 51+vreg 78 := row 20 (.add 30 57) (by decide)
  have r19 : vreg 19=vreg 20+vreg 70 := row 19 (.add 0 50) (by decide)
  have r18 : vreg 18=vreg 19-vreg 46 := row 18 (.sub 0 27) (by decide)
  have r17 : vreg 17=vreg 37+vreg 70 := row 17 (.add 19 52) (by decide)
  have r16 : vreg 16=vreg 17+vreg 69 := row 16 (.add 0 52) (by decide)
  have r15 : vreg 15=vreg 16-vreg 46 := row 15 (.sub 0 30) (by decide)
  have r14 : vreg 14=vreg 112/vreg 111 := row 14 (.div 97 96) (by decide)
  have r13 : vreg 13=vreg 14-vreg 77 := row 13 (.sub 0 63) (by decide)
  have r12 : vreg 12=vreg 112/vreg 78 := row 12 (.div 99 65) (by decide)
  have r11 : vreg 11=vreg 112/vreg 70 := row 11 (.div 100 58) (by decide)
  have r10 : vreg 10=vreg 112/vreg 46 := row 10 (.div 101 35) (by decide)
  have r9 : vreg 9=vreg 112/vreg 77 := row 9 (.div 102 67) (by decide)
  have r8 : vreg 8=vreg 11-vreg 12 := row 8 (.sub 2 3) (by decide)
  have r7 : vreg 7=vreg 10-vreg 9 := row 7 (.sub 2 1) (by decide)
  have r6 : vreg 6=vreg 8-vreg 7 := row 6 (.sub 1 0) (by decide)
  have r5 : vreg 5=vreg 14-vreg 70 := row 5 (.sub 8 64) (by decide)
  have r4 : vreg 4=vreg 69*vreg 78 := row 4 (.mul 64 73) (by decide)
  have r3 : vreg 3=vreg 110*vreg 4 := row 3 (.mul 106 0) (by decide)
  have r2 : vreg 2=vreg 3/vreg 111 := row 2 (.div 0 108) (by decide)
  have r1 : vreg 1=vreg 69-vreg 78 := row 1 (.sub 67 76) (by decide)
  have r0 : vreg 0=vreg 1+vreg 2 := row 0 (.add 0 1) (by decide)
  constructor
  · change vreg 114=c
    simp only [inputC]
  · change vreg 113=x
    simp only [inputX]
  · change vreg 105=1-c
    simp only [r105,r112,inputC]
  · change vreg 104=1-x
    simp only [r104,r112,inputX]
  · change vreg 91=3*(c+x)-2-c*c-c*x-x*x
    simp only [r91,r92,r93,r97,r98,r110,r99,inputC,inputX,r111,r96,r95,r94]
  · change vreg 88=2*v c*v x/vreg 91
    simp only [v,r88,r89,r90,r111,r101,r103,inputC,r105,r112,r100,r102,inputX,r104]
  · change vreg 84=3*vreg 88*(1-c-x)/vreg 91
    simp only [r84,r85,r86,r110,r87,r105,r112,inputC,inputX]
  · change vreg 81=vreg 84*vreg 84+4*vreg 88
    simp only [r81,r83,r82,r109]
  · change vreg 78=(vreg 84+Real.sqrt (vreg 81))/2
    simp only [r78,r79,r80,r111]
  · change vreg 77=vreg 88/vreg 78
    simp only [r77]
  · change vreg 70=(2-x)*vreg 91/(6*v c)
    simp only [v,r70,r74,r76,r111,inputX,r72,r108,r101,r103,inputC,r105,r112]
  · change vreg 69=(2-c)*vreg 91/(6*v x)
    simp only [v,r69,r73,r75,r111,inputC,r71,r108,r100,r102,inputX,r104,r112]
  · change vreg 68=vreg 78*vreg 70
    simp only [r68]
  · change vreg 67=vreg 78+vreg 70
    simp only [r67]
  · change vreg 63=3-3*vreg 68/vreg 67-x
    simp only [r63,r64,r110,r65,r66,inputX]
  · change vreg 57=vreg 63*vreg 63-24*vreg 68*vreg 68/(vreg 67*x)
    simp only [r57,r62,r58,r60,r61,r106,r59,inputX]
  · change vreg 53=vreg 63+Real.sqrt (vreg 57)
    simp only [r53,r56]
  · change vreg 51=12*vreg 68*vreg 68/(vreg 67*x*vreg 53)
    simp only [r51,r54,r55,r107,r52,r59,inputX]
  · change vreg 50=1-vreg 51
    simp only [r50,r112]
  · change vreg 46=(v (vreg 51)+vreg 68)/vreg 67
    simp only [v,r46,r47,r48,r49,r50,r112,r111]
  · change vreg 42=vreg 46*(vreg 70+vreg 69)-vreg 70*vreg 69
    simp only [r42,r44,r45,r43]
  · change vreg 40=vreg 46*vreg 70*vreg 69
    simp only [r40,r41]
  · change vreg 37=2-3*vreg 40/vreg 42
    simp only [r37,r111,r38,r39,r110]
  · change vreg 36=1-vreg 37
    simp only [r36,r112]
  · change vreg 33=v (vreg 37)-vreg 42
    simp only [v,r33,r34,r35,r36,r112,r111]
  · change vreg 32=vreg 77-vreg 46
    simp only [r32]
  · change vreg 31=vreg 78-vreg 70
    simp only [r31]
  · change vreg 30=vreg 70-vreg 69
    simp only [r30]
  · change vreg 29=c-x
    simp only [r29,inputC,inputX]
  · change vreg 28=x-vreg 51
    simp only [r28,inputX]
  · change vreg 27=vreg 37-c
    simp only [r27,inputC]
  · change vreg 24=c+vreg 78+vreg 69-vreg 77
    simp only [r24,r25,r26,inputC]
  · change vreg 21=x+vreg 78+vreg 70-vreg 77
    simp only [r21,r22,r23,inputX]
  · change vreg 18=vreg 51+vreg 78+vreg 70-vreg 46
    simp only [r18,r19,r20]
  · change vreg 15=vreg 37+vreg 70+vreg 69-vreg 46
    simp only [r15,r16,r17]
  · change vreg 13=1/2-vreg 77
    simp only [r13,r14,r112,r111]
  · change vreg 6=(1/vreg 70-1/vreg 78)-(1/vreg 46-1/vreg 77)
    simp only [r6,r8,r11,r112,r12,r7,r10,r9]
  · change vreg 5=1/2-vreg 70
    simp only [r5,r14,r112,r111]
  · change vreg 0=vreg 69-vreg 78+3*(vreg 69*vreg 78)/2
    simp only [r0,r1,r2,r3,r110,r4,r111]

structure Matches (c x : ℝ) (z : Quantity → ℝ) : Prop where
  mass : Pencil.K c x=z .mass
  gap : Pencil.gap c x=z .gap
  n : Pencil.n c x=z .n
  p : Pencil.p c x=z .p
  m : Pencil.m c x=z .m
  t : Pencil.t c x=z .t
  prod : Pencil.P c x=z .prod
  total : Pencil.S c x=z .total
  ell : Pencil.L c x=z .ell
  disc : Pencil.disc c x=z .disc
  g : Pencil.g c x=z .g
  q : Pencil.q c x=z .q
  coeff : Pencil.V c x=z .coeff
  y : Pencil.y c x=z .y
  residual : Pencil.residual c x=z .residual

theorem divided_difference {c x : ℝ} {z : Quantity → ℝ} (f : Equations c x z) :
    Pencil.delta c x=(x-c)*z .j/6 := by
  rw [f.jE]; unfold Pencil.delta w v; ring

private theorem lowRoot {d l p s : ℝ} (hd : 0<d) (hs : s≠0)
    (hl : l+Real.sqrt d≠0) (eqn : d=l*l-24*p*p/s) :
    (l-Real.sqrt d)/2=12*p*p/(s*(l+Real.sqrt d)) := by
  have sd := Real.sq_sqrt hd.le
  have ds : (l*l-d)*s=24*p*p := by rw [eqn]; field_simp [hs] <;> ring
  apply (eq_div_iff (mul_ne_zero hs hl)).mpr
  linear_combination ds/2-s*sd/2

theorem pencil_matches {c x : ℝ} {z : Quantity → ℝ} (f : Equations c x z)
    (hc : 0<c ∧ c<1) (hx : 0<x ∧ x<1) (ne : x≠c) (hj : 0<z .j)
    (hk : 0<z .mass) (hn : 0<z .n) (hs : 0<z .total)
    (regular : Pencil.L c x=z .ell → Pencil.disc c x=z .disc → 0<z .disc ∧ 0<z .ellR) :
    Matches c x z := by
  have vc : 0<v c := div_pos (mul_pos hc.1 (sub_pos.mpr hc.2)) (by norm_num)
  have vx : 0<v x := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have dc := divided_difference f
  have xc := sub_ne_zero.mpr ne
  have km : Pencil.K c x=z .mass := by
    rw [Pencil.K,dc,f.massE]
    field_simp [hj.ne',xc]
    unfold w; ring
  have gp : Pencil.gap c x=z .gap := by
    rw [Pencil.gap,dc,km,f.gapE]
    field_simp [hj.ne',xc]
    unfold v; ring
  have nn : Pencil.n c x=z .n := by rw [Pencil.n,km,gp,f.nE,f.radE,pow_two]
  have np : z .n*(z .n-z .gap)=z .mass := by
    have rad : 0≤z .rad := by rw [f.radE]; nlinarith [sq_nonneg (z .gap)]
    have rt := Real.sq_sqrt rad
    rw [f.nE]
    linear_combination (rt+f.radE)/4
  have pp : Pencil.p c x=z .p := by
    rw [Pencil.p,nn,gp,f.pE]; apply (eq_div_iff hn.ne').mpr
    simpa only [mul_comm] using np
  have mm : Pencil.m c x=z .m := by
    rw [Pencil.m,km,f.mE,f.massE]; unfold w
    field_simp [vc.ne',vx.ne',hj.ne'] <;> ring
  have tt : Pencil.t c x=z .t := by
    rw [Pencil.t,km,f.tE,f.massE]; unfold w
    field_simp [vc.ne',vx.ne',hj.ne'] <;> ring
  have pr : Pencil.P c x=z .prod := by rw [Pencil.P,nn,mm,f.prodE]
  have tot : Pencil.S c x=z .total := by rw [Pencil.S,nn,mm,f.totalE]
  have ell : Pencil.L c x=z .ell := by rw [Pencil.L,pr,tot,f.ellE]
  have di : Pencil.disc c x=z .disc := by
    rw [Pencil.disc,Pencil.E,ell,pr,tot,f.discE]; ring
  obtain ⟨hd,he⟩ := regular ell di
  have gg : Pencil.g c x=z .g := by
    rw [Pencil.g,ell,di,f.gE,f.ellRE]
    exact lowRoot hd (mul_ne_zero hs.ne' hx.1.ne') (f.ellRE ▸ he.ne') f.discE
  have qq : Pencil.q c x=z .q := by rw [Pencil.q,gg,pr,tot,f.qE]
  have vv : Pencil.V c x=z .coeff := by rw [Pencil.V,qq,mm,tt,f.coeffE]
  have yy : Pencil.y c x=z .y := by rw [Pencil.y,Pencil.W,qq,mm,tt,vv,f.yE,f.wE]
  exact ⟨km,gp,nn,pp,mm,tt,pr,tot,ell,di,gg,qq,vv,yy,by rw [Pencil.residual,yy,vv,f.resE]⟩

theorem matches_of_guards {c x : ℝ} {z : Quantity → ℝ} (f : Equations c x z)
    (h : ∀ i ∈ narrowGuards, 0<z i) :
    Octic.Observation.PencilDomain c x ∧ Matches c x z := by
  have pos (i : Quantity) (hi : i ∈ narrowGuards) := h i hi
  have cc : 0<c ∧ c<1 := ⟨f.cv ▸ pos .c (by decide),
    by have q := pos .cBar (by decide); rw [f.cb] at q; linarith⟩
  have xx : 0<x ∧ x<1 := ⟨f.xv ▸ pos .x (by decide),
    by have q := pos .xBar (by decide); rw [f.xb] at q; linarith⟩
  have xc : x<c := by have q := pos .cxGap (by decide); rw [f.cxE] at q; linarith
  have j := pos .j (by decide)
  have eqn := pencil_matches f cc xx xc.ne j (pos .mass (by decide)) (pos .n (by decide))
    (pos .total (by decide)) (fun _ _ => ⟨pos .disc (by decide),pos .ellR (by decide)⟩)
  refine ⟨⟨cc,xx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,eqn⟩
  · rw [divided_difference f]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr xc) j) (by norm_num)
  · rw [eqn.mass]; exact pos .mass (by decide)
  · rw [eqn.disc]; exact pos .disc (by decide)
  · rw [eqn.coeff]; exact pos .coeff (by decide)
  · rw [eqn.t]; exact pos .t (by decide)
  · rw [eqn.t,eqn.m,← sub_pos,← f.tmE]; exact pos .tm (by decide)
  · rw [eqn.m,eqn.n,← sub_pos,← f.mnE]; exact pos .mn (by decide)
  · rw [eqn.q,eqn.p]; exact ⟨pos .q (by decide),sub_pos.mp (f.pqE ▸ pos .pq (by decide))⟩
  · rw [eqn.g]; exact ⟨pos .g (by decide),sub_pos.mp (f.gBarE ▸ pos .gBar (by decide))⟩
  · rw [eqn.y]; exact ⟨pos .y (by decide),sub_pos.mp (f.yBarE ▸ pos .yBar (by decide))⟩
  · rw [eqn.n,eqn.m,eqn.p,eqn.q,eqn.t,eqn.g,eqn.y,← f.aE,← f.vE,← f.uE,← f.bE]
    exact ⟨pos .shiftA (by decide),pos .shiftV (by decide),pos .shiftU (by decide),pos .shiftB (by decide)⟩

theorem physical_of_guards {c x : ℝ} {z : Quantity → ℝ} (f : Equations c x z)
    (h : ∀ i ∈ narrowGuards, 0<z i) :
    Octic.Observation.PencilDomain c x ∧ Pencil.residual c x=z .residual := by
  obtain ⟨domain,eqn⟩ := matches_of_guards f h
  exact ⟨domain,eqn.residual⟩

end
end ChemProofs.CPERecovery.Cert
