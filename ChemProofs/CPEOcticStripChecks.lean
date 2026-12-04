module

public import ChemProofs.CPEOcticAffineCover
public import ChemProofs.CPEAffineJet
public import ChemProofs.CPEAffineSmooth

/-! Work on the fixed coordinates (c,e), where x = 0.91 - 0.9 c + e.
    The determinant controls the derivative of a quantity along a zero. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open scoped ContDiff
noncomputable section

def continuation (q : Quantity) (c e : ℝ) := atReal c (wideGuide c+e) q
def stripRect : Rect := ⟨wideC,wideE⟩
def edgeRect (k : ℤ) : Rect := ⟨wideC,exactSpan k⟩
def modelX (r : Rect) :=
  ((Affine.constant (exactSpan guideBase)).add ((Affine.constant (exactSpan guideSlope)).mul (firstAxis r.cs))).add
    (secondAxis r.xs)
def stripVal (r : Rect) := evaluate Affine.ops (firstAxis r.cs) (modelX r)
def alongC (r : Rect) := evaluate AffineJet.ops
  (AffineJet.pack (firstAxis r.cs) (.point 1) true)
  (AffineJet.pack (modelX r) (.constant (exactSpan guideSlope)) true)
def alongE (r : Rect) := evaluate AffineJet.ops
  (AffineJet.pack (firstAxis r.cs) (.point 0) true)
  (AffineJet.pack (modelX r) (.point 1) true)

private theorem chart {r : Rect} {c e : ℝ} (h : r.Holds c e) :
    ∃ u v, unitSpan.Holds u ∧ unitSpan.Holds v ∧
      (firstAxis r.cs).Represents u v c ∧ (modelX r).Represents u v (wideGuide c+e) := by
  obtain ⟨u,hu,uc⟩ := affine_coordinate h.1
  obtain ⟨v,hv,ve⟩ := affine_coordinate h.2
  have C := first_axis h.1 hu hv uc
  have E := second_axis h.2 hu hv ve
  have base := Affine.constant_rep (exact_mem guideBase) u v
  have slope := Affine.constant_rep (exact_mem guideSlope) u v
  exact ⟨u,v,hu,hv,C,Affine.boundAdd hu hv (Affine.boundAdd hu hv (fun _ => base)
    (Affine.boundMul hu hv (fun _ => slope) (fun _ => C))) (fun _ => E) rfl⟩

private theorem strip_smooth {r : Rect} {c e : ℝ} (h : r.Holds c e) (q : Quantity) (ok : (stripVal r q).good=true) :
    (stripVal r q).val.Holds (continuation q c e) ∧
      ContDiffAt ℝ ω (fun z : ℝ × ℝ => continuation q z.1 z.2) (c,e) := by
  obtain ⟨u,v,hu,hv,C,X⟩ := chart h
  have hc : (firstAxis r.cs).Smooth u v (c,e) Prod.fst := fun _ => ⟨C,contDiffAt_fst⟩
  have hx : (modelX r).Smooth u v (c,e) (fun z => wideGuide z.1+z.2) := by
    intro _
    exact ⟨X,by unfold wideGuide; fun_prop⟩
  obtain ⟨val,smooth⟩ := smooth_evaluate hu hv hc hx q ok
  exact ⟨val.range,smooth⟩

private theorem guide_deriv (c e : ℝ) : HasDerivAt (fun t => wideGuide t+e) (coord guideSlope) c := by
  unfold wideGuide
  convert (((hasDerivAt_id c).const_mul (coord guideSlope)).const_add (coord guideBase)).add_const e using 1 <;> simp <;> ring

private theorem c_jet {r : Rect} {c e u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (C : (firstAxis r.cs).Represents u v c) (X : (modelX r).Represents u v (wideGuide c+e)) (q : Quantity) :
    (alongC r q).Bounds u v (fun t => continuation q t e) c := by
  have one : (Affine.point 1).Represents u v (1:ℝ) := by simpa [Affine.point] using Affine.constant_rep (Span.atPoint 1) u v
  exact AffineJet.enclosure hu hv (AffineJet.input C (hasDerivAt_id c) one)
    (AffineJet.input X (guide_deriv c e) (Affine.constant_rep (exact_mem _) _ _)) q

private theorem e_jet {r : Rect} {c e u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (C : (firstAxis r.cs).Represents u v c) (X : (modelX r).Represents u v (wideGuide c+e)) (q : Quantity) :
    (alongE r q).Bounds u v (continuation q c) e := by
  have zero : (Affine.point 0).Represents u v (0:ℝ) := by simpa [Affine.point] using Affine.constant_rep (Span.atPoint 0) u v
  have one : (Affine.point 1).Represents u v (1:ℝ) := by simpa [Affine.point] using Affine.constant_rep (Span.atPoint 1) u v
  exact AffineJet.enclosure hu hv (AffineJet.input C (hasDerivAt_const e c) zero)
    (AffineJet.input X ((hasDerivAt_id e).const_add (wideGuide c)) one) q

private theorem deriv_rep {j : AffineJet} {u v t : ℝ} {f : ℝ → ℝ} (h : j.Bounds u v f t) (ok : j.good=true) :
    j.slope.Represents u v (deriv f t) := by
  obtain ⟨_,d,hd,m⟩ := h ok
  rw [hd.deriv]
  exact m

def tangent (q : Quantity) (c e : ℝ) :=
  deriv (fun t => continuation q t e) c * deriv (continuation .residual c) e -
    deriv (continuation q c) e * deriv (fun t => continuation .residual t e) c

def tangentModel (r : Rect) (q : Quantity) :=
  ((alongC r q).slope.mul (alongE r .residual).slope).sub ((alongE r q).slope.mul (alongC r .residual).slope)

def stripPositive : List Quantity :=
  [.c,.cBar,.x,.xBar,.j,.mass,.rad,.n,.m,.t,.prod,.total,.disc,.ellR,.g,.gBar,.q,.p,.coeff,
   .y,.yBar,.shiftA,.shiftV,.shiftU,.shiftB]
def stripDirections : List (Quantity × Bool) := [(.x,false),(.g,true),(.y,false),(.mn,false),(.pq,false)]
def shapeKeys : List Quantity := [.residual,.x,.g,.y,.mn,.pq]
def positiveModel (m : Affine) := m.good && decide (0<m.val.lo)
def directionCheck (r : Rect) (q : Quantity) (sign : Bool) :=
  let v := tangentModel r q
  (alongC r q).good && (alongE r q).good && v.good &&
    (if sign then decide (0<v.val.lo) else decide (v.val.hi<0))
def stripCheck (r : Rect) :=
  (stripPositive.all fun q => positiveModel (stripVal r q)) &&
    (shapeKeys.all fun q => (stripVal r q).good) &&
    (alongC r .residual).good && (alongE r .residual).good &&
    decide (0<(alongE r .residual).slope.val.lo) &&
    (stripDirections.all fun p => directionCheck r p.1 p.2)

structure StripFacts (c e : ℝ) : Prop where
  positive : ∀ q ∈ stripPositive, 0<continuation q c e
  smooth : ∀ q ∈ shapeKeys, ContDiffAt ℝ ω (fun z : ℝ × ℝ => continuation q z.1 z.2) (c,e)
  transverse : 0<deriv (continuation .residual c) e
  tangents : ∀ q sign, (q,sign) ∈ stripDirections → if sign then 0<tangent q c e else tangent q c e<0

theorem strip_leaf {r : Rect} {c e : ℝ} (ok : stripCheck r=true) (h : r.Holds c e) : StripFacts c e := by
  simp only [stripCheck,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨positive,sm⟩,dc⟩,de⟩,slope⟩,dirs⟩ := ok
  obtain ⟨u,v,hu,hv,C,X⟩ := chart h
  have cSlope (q : Quantity) (g : (alongC r q).good=true) := deriv_rep (c_jet hu hv C X q) g
  have eSlope (q : Quantity) (g : (alongE r q).good=true) := deriv_rep (e_jet hu hv C X q) g
  refine ⟨?_,fun q k => (strip_smooth h q (sm q k)).2,Span.positive (eSlope .residual de).range slope,?_⟩
  · intro q k
    obtain ⟨good,pos⟩ := Bool.and_eq_true_iff.mp (positive q k)
    exact Span.positive (strip_smooth h q good).1 (of_decide_eq_true pos)
  · intro q sign k
    have rr := dirs (q,sign) k
    simp only [directionCheck,Bool.and_eq_true_iff] at rr
    obtain ⟨⟨⟨cq,eqn⟩,good⟩,bound⟩ := rr
    have value : (tangentModel r q).Represents u v (tangent q c e) :=
      Affine.boundSub hu hv
        (Affine.boundMul hu hv (fun _ => cSlope q cq) (fun _ => eSlope .residual de))
        (Affine.boundMul hu hv (fun _ => eSlope q eqn) (fun _ => cSlope .residual dc)) good
    cases sign with
    | false => exact negative value.range (of_decide_eq_true bound)
    | true => exact Span.positive value.range (of_decide_eq_true bound)

def edgeCheck (lower : Bool) (r : Rect) :=
  let b := stripVal r .residual
  b.good && (if lower then decide (b.val.hi<0) else decide (0<b.val.lo))

private theorem edge_sign (lower : Bool) {m : Affine} {x : ℝ} (enclosed : m.val.Holds x)
    (bound : (if lower then decide (m.val.hi<0) else decide (0<m.val.lo))=true) :
    if lower then x<0 else 0<x := by
  cases lower with
  | false => exact Span.positive enclosed (of_decide_eq_true bound)
  | true => exact negative enclosed (of_decide_eq_true bound)

theorem edge_leaf (lower : Bool) {r : Rect} {c e : ℝ} (ok : edgeCheck lower r=true) (h : r.Holds c e) :
    if lower then continuation .residual c e<0 else 0<continuation .residual c e := by
  obtain ⟨good,bound⟩ := Bool.and_eq_true_iff.mp ok
  exact edge_sign lower (m := stripVal r .residual) (strip_smooth h .residual good).1 bound

theorem strip_of_tree {depth code : ℕ}
    (cert : (checkTree (fun r _ => stripCheck r) depth stripRect code).1=true) {c e : ℝ}
    (h : stripRect.Holds c e) : StripFacts c e :=
  checked_tree (fun _ _ ok _ _ b => strip_leaf ok b) cert h

theorem edge_of_tree {depth code : ℕ} (lower : Bool) (k : ℤ)
    (cert : (checkTree (fun r _ => edgeCheck lower r) depth (edgeRect k) code).1=true)
    {c : ℝ} (hc : wideC.Holds c) :
    if lower then continuation .residual c (coord k)<0 else 0<continuation .residual c (coord k) := by
  apply checked_tree (Q := fun a b => if lower then continuation .residual a b<0 else 0<continuation .residual a b)
    (r := edgeRect k) _ cert (show (edgeRect k).Holds c (coord k) from ⟨hc,exact_mem k⟩)
  exact fun _ _ ok _ _ box => edge_leaf lower ok box

end
end ChemProofs.CPERecovery.Cert
