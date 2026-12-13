module

public import ChemProofs.CPENyquistLaw

/-! Signed enclosures for all four Nyquist coordinates and for the inset. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Nyquist
open Cert Cert.Span Calibration
noncomputable section

structure Input where
  a : Span
  h : Span
  b : Span

namespace Input
variable (r : Input)
def e := r.h.sub r.a
def v := (r.a.mul ((Span.point 1).sub r.a)).div (Span.point 2)
def w := (((Span.point 2).sub r.a).div (Span.point 3)).mul r.v
def dcDen := (((Span.point 1).add r.e).sub r.v).sub r.w
def piDen := ((((Span.point 1).neg).add r.e).add r.v).sub r.w
def u := r.e.add r.w
def t := (Span.point 1).add r.v
def size := (r.u.mul r.u).add (r.t.mul r.t)
def dcVal := r.b.div r.dcDen
def piVal := r.b.div r.piDen
def re := (r.b.mul r.u).div r.size
def im := ((r.b.mul r.t).div r.size).neg
def good := decide (-6000000000000000≤r.e.lo ∧ r.e.hi≤6000000000000000) &&
  r.dcDen.apart && r.piDen.apart && r.size.apart

structure Valid (B : Branch) : Prop where
  safe : Safe B
  atDC : r.dcVal.Holds (B.b / B.val 1)
  atPi : r.piVal.Holds (B.b / B.val (-1))
  atRe : r.re.Holds (realPart B)
  atIm : r.im.Holds (imagPart B)

theorem valid {B : Branch} (ha : r.a.Holds B.a) (hh : r.h.Holds B.h)
    (hb : r.b.Holds B.b) (ok : r.good=true) : r.Valid B := by
  simp only [good,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨l,h⟩,a⟩,b⟩,c⟩ := ok
  have two : (Span.point 2).Holds 2 := by norm_num [Holds,Span.point,scale,grid]
  have three : (Span.point 3).Holds 3 := by norm_num [Holds,Span.point,scale,grid]
  have he : r.e.Holds B.e := contains_sub hh ha
  have hv : r.v.Holds B.v :=
    contains_div (contains_mul ha (contains_sub one ha)) two (by decide +kernel)
  have hw : r.w.Holds B.w :=
    contains_mul (contains_div (contains_sub two ha) three (by decide +kernel)) hv
  have u := contains_add he hw
  have t := contains_add one hv
  have m := contains_add (contains_mul u u) (contains_mul t t)
  refine ⟨?_,?_,?_,contains_div (contains_mul hb u) m c,
    contains_neg (contains_div (contains_mul hb t) m c)⟩
  · have bd : (Span.mk (-6000000000000000) 6000000000000000).Holds B.e := widen he l h
    have k := inSegment.mp bd
    norm_num [coord,scale,grid] at k
    exact abs_le.mpr ⟨by linarith [k.1],by linarith [k.2]⟩
  · rw [show B.val 1=1+B.e-B.v-B.w by unfold Branch.val; ring]
    exact contains_div hb (contains_sub (contains_sub (contains_add one he) hv) hw) a
  · rw [show B.val (-1)= -1+B.e+B.v-B.w by unfold Branch.val; ring]
    exact contains_div hb (contains_sub (contains_add (contains_add (contains_neg one) he) hv) hw) b

end Input

def rowA : Input := ⟨⟨5000000000000000,5000000000000000⟩,
  (Span.mk 9846140896000000 9846140996000000),(Span.mk 623723386000000 623723397000000)⟩
def rowV : Input := ⟨(Span.mk 3064503600000000 3064503650000000),
  (Span.mk 8198099134000000 8198099234000000),(Span.mk 61036826200000 61036837200000)⟩
def rowU : Input := ⟨xs,
  (Span.mk 9519406215000000 9519406315000000),(Span.mk 630207399900000 630207410900000)⟩
def rowB : Input := ⟨(Span.mk 6701038680000000 6701038740000000),
  (Span.mk 10986072522000000 10986072622000000),(Span.mk 54552812300000 54552823300000)⟩
def rowD : Input := ⟨⟨3333333333333333,3333333333333334⟩,Span.point 0,Span.point 1⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable {e : Octic.CircuitPair}

theorem rows (h : Octic.Calibrated e) :
    rowA.Valid e.A ∧ rowV.Valid e.V ∧ rowU.Valid e.U ∧ rowB.Valid e.B ∧ rowD.Valid nominalD := by
  have p := parameters h
  have b := enclose h
  have c : rowA.a.Holds e.A.a := by rw [h.half]; exact halfBox
  refine ⟨rowA.valid c p.hA p.bA (by decide +kernel),
    rowV.valid b.g p.hV p.bV (by decide +kernel),
    rowU.valid b.x p.hU p.bU (by decide +kernel),
    rowB.valid b.y p.hB p.bB (by decide +kernel),?_⟩
  apply rowD.valid
  · norm_num [rowD,nominalD,Holds,grid,scale]
  · norm_num [rowD,nominalD,Holds,Span.point,grid,scale]
  · exact one
  · decide +kernel

theorem coordinates (h : Octic.Calibrated e) :
    Rounds (1+e.A.b/e.A.val 1+e.V.b/e.V.val 1+nominalD.b/nominalD.val 1) 3078 10000000000000 ∧
    Rounds (1+e.A.b/e.A.val (-1)+e.V.b/e.V.val (-1)+nominalD.b/nominalD.val (-1)) 70 10000000000000 ∧
    Rounds (1+realPart e.A+realPart e.V+realPart nominalD) 816464 10000000000 ∧
    Rounds (imagPart e.A+imagPart e.V+imagPart nominalD) (-898441) 10000000000 ∧
    Rounds (realPart e.U-realPart e.A) 4714 1000000000 ∧
    Rounds (imagPart e.U-imagPart e.A) (-2033) 1000000000 := by
  obtain ⟨a,v,u,_,d⟩ := rows h
  exact ⟨rounds (contains_add (contains_add (contains_add one a.atDC) v.atDC) d.atDC)
      (by decide +kernel) (by decide +kernel),
    rounds (contains_add (contains_add (contains_add one a.atPi) v.atPi) d.atPi)
      (by decide +kernel) (by decide +kernel),
    rounds (contains_add (contains_add (contains_add one a.atRe) v.atRe) d.atRe)
      (by decide +kernel) (by decide +kernel),
    rounds (contains_add (contains_add a.atIm v.atIm) d.atIm)
      (by decide +kernel) (by decide +kernel),
    rounds (contains_sub u.atRe a.atRe) (by decide +kernel) (by decide +kernel),
    rounds (contains_sub u.atIm a.atIm) (by decide +kernel) (by decide +kernel)⟩

end
end ChemProofs.CPERecovery.Nyquist
