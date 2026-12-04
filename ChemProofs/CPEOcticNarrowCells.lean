module

public import ChemProofs.CPEOcticProgram

/-! Executable checks for a strip of width 0.000012 around the quadratic guide.
    Slopes in x and slopes along the guide are enclosed separately. A midpoint
    enclosure plus the mean value theorem controls each of the two edges. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

def exactSpan (n : ℤ) : Span := ⟨n,n⟩
noncomputable def coord (n : ℤ) : ℝ := (n:ℝ)/scale
def constantJet (s : Span) := Jet.input s (Span.point 0)
def variableJet (s : Span) := Jet.input s (Span.point 1)
def fixedJet (n : ℤ) := constantJet (exactSpan n)

def intercept : ℤ := 4596853500000000
def slope : ℤ := -9097400000000000
def curvature : ℤ := 1180000000000000
def half : ℤ := 5000000000000000
def width : ℤ := 60000000000
def slopeFloor : ℤ := 26000000000000000

def predictJet (c : Jet) : Jet :=
  let d := c.sub (fixedJet half)
  ((fixedJet intercept).add ((fixedJet slope).mul d)).add (((fixedJet curvature).mul d).mul d)

noncomputable def predictor (c : ℝ) : ℝ :=
  let d := c-coord half
  coord intercept+coord slope*d+coord curvature*d*d

def narrowGuards : List Quantity :=
  [.c,.cBar,.x,.xBar,.j,.mass,.rad,.n,.m,.t,.prod,.total,.disc,.ellR,.g,.gBar,
   .q,.p,.coeff,.y,.yBar,.pq,.mn,.tm,.cxGap,.xg,.yc,.shiftA,.shiftU,.shiftV,.shiftB,.pureGap,.gapMargin]
def positiveJet (v : Jet) := v.good && decide (0<v.val.lo)
def transported (base gradient segment anchor : Span) : Span :=
  base.add (gradient.mul (segment.sub anchor))

def cellStart (i : ℕ) : ℤ := 4900000000000000 + (i:ℤ)*320000000000
def cellInterval (i : ℕ) : Span := ⟨cellStart i,cellStart (i+1)⟩
def cellMiddle (i : ℕ) : ℤ := cellStart i+160000000000
def pad : ℤ := width+1
def xInterval (seg : Span) : Span :=
  (predictJet (constantJet seg)).val.add ⟨-pad,pad⟩
def verticalStack (seg : Span) := run Jet.ops program [variableJet (xInterval seg),constantJet seg]
def lookupJet (s : List Jet) (q : Quantity) := peek (Jet.point 0) s q.offset
def vertical (seg : Span) := lookupJet (verticalStack seg)
def alongGuide (seg : Span) : Jet :=
  let c := variableJet seg
  let x := (predictJet c).add (constantJet ⟨-width,width⟩)
  atJet c x .residual
def anchorJet (mid off : ℤ) : Jet :=
  let c := fixedJet mid
  atJet c ((predictJet c).add (fixedJet off)) .residual

def edgeValue (seg : Span) (mid off : ℤ) : Span :=
  transported (anchorJet mid off).val (alongGuide seg).slope seg (exactSpan mid)

def narrowCheck (i : ℕ) : Bool :=
  let s := cellInterval i
  let stack := verticalStack s
  let v := lookupJet stack
  let m := cellMiddle i
  let grad := alongGuide s
  let lower := anchorJet m (-width)
  let upper := anchorJet m width
  (narrowGuards.all fun q => positiveJet (v q)) &&
    (v .residual).good && decide (slopeFloor < (v .residual).slope.lo) &&
    grad.good && lower.good && upper.good &&
    decide ((transported lower.val grad.slope s (exactSpan m)).hi<0) &&
    decide (0<(transported upper.val grad.slope s (exactSpan m)).lo)

end ChemProofs.CPERecovery.Cert
