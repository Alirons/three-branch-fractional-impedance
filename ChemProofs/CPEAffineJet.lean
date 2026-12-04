module

public import ChemProofs.CPEAffineAxes
public import ChemProofs.CPEOcticProgram
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! First derivatives with the same two affine coordinates in each operation. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
noncomputable section

structure AffineJet where
  val : Affine
  slope : Affine
  good : Bool
  deriving Repr, Inhabited

namespace AffineJet
def pack (x d : Affine) (guard : Bool) := mk x d (guard && x.good && d.good)
def point (n : ℤ) := pack (.point n) (.point 0) true
def add (a b : AffineJet) := pack (a.val.add b.val) (a.slope.add b.slope) (a.good && b.good)
def sub (a b : AffineJet) := pack (a.val.sub b.val) (a.slope.sub b.slope) (a.good && b.good)
def mul (a b : AffineJet) := pack (a.val.mul b.val) ((a.slope.mul b.val).add (a.val.mul b.slope)) (a.good && b.good)
def div (a b : AffineJet) :=
  let w := a.val.div b.val
  pack w ((a.slope.sub (w.mul b.slope)).div b.val) (a.good && b.good && b.val.val.apart)
def sqrt (a : AffineJet) :=
  let w := a.val.sqrt
  pack w (a.slope.div (w.add w)) (a.good && a.val.val.rootOK)
def ops : Ops AffineJet := ⟨point,add,sub,mul,div,sqrt⟩
def Bounds (j : AffineJet) (u v : ℝ) (f : ℝ → ℝ) (t : ℝ) := j.good=true →
  j.val.Represents u v (f t) ∧ ∃ d, HasDerivAt f d t ∧ j.slope.Represents u v d

private theorem packed {a b : Affine} {k : Bool} (h : (pack a b k).good=true) :
    k=true ∧ a.good=true ∧ b.good=true := by
  obtain ⟨ab,bs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ks,av⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨ks,av,bs⟩

theorem input {a b : Affine} {u v t d : ℝ} {f : ℝ → ℝ} (h : a.Represents u v (f t))
    (df : HasDerivAt f d t) (sb : b.Represents u v d) : (pack a b true).Bounds u v f t :=
  fun _ => ⟨h,d,df,sb⟩

private theorem point_rep (n : ℤ) (u v : ℝ) : (Affine.point n).Represents u v (n:ℝ) :=
  Affine.constant_rep (Span.atPoint n) u v

private theorem jet_add {a b : AffineJet} {u v t : ℝ} {f g : ℝ → ℝ}
    (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (af : a.Bounds u v f t) (bg : b.Bounds u v g t) :
    (a.add b).Bounds u v (fun z => f z+g z) t := by
  intro ok
  obtain ⟨good,val,sl⟩ := packed ok
  obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨a₀,d,df,a₁⟩ := af ga
  obtain ⟨b₀,e,dg,b₁⟩ := bg gb
  exact ⟨Affine.boundAdd hu hv (fun _ => a₀) (fun _ => b₀) val,_,df.add dg,
    Affine.boundAdd hu hv (fun _ => a₁) (fun _ => b₁) sl⟩

private theorem jet_sub {a b : AffineJet} {u v t : ℝ} {f g : ℝ → ℝ}
    (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (af : a.Bounds u v f t) (bg : b.Bounds u v g t) :
    (a.sub b).Bounds u v (fun z => f z-g z) t := by
  intro ok
  obtain ⟨good,val,sl⟩ := packed ok
  obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨a₀,d,df,a₁⟩ := af ga
  obtain ⟨b₀,e,dg,b₁⟩ := bg gb
  exact ⟨Affine.boundSub hu hv (fun _ => a₀) (fun _ => b₀) val,_,df.sub dg,
    Affine.boundSub hu hv (fun _ => a₁) (fun _ => b₁) sl⟩

private theorem jet_mul {a b : AffineJet} {u v t : ℝ} {f g : ℝ → ℝ}
    (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (af : a.Bounds u v f t) (bg : b.Bounds u v g t) :
    (a.mul b).Bounds u v (fun z => f z*g z) t := by
  intro ok
  obtain ⟨good,val,sl⟩ := packed ok
  obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨a₀,d,df,a₁⟩ := af ga
  obtain ⟨b₀,e,dg,b₁⟩ := bg gb
  exact ⟨Affine.boundMul hu hv (fun _ => a₀) (fun _ => b₀) val,_,df.mul dg,
    Affine.boundAdd hu hv (Affine.boundMul hu hv (fun _ => a₁) (fun _ => b₀))
      (Affine.boundMul hu hv (fun _ => a₀) (fun _ => b₁)) sl⟩

private theorem jet_div {a b : AffineJet} {u v t : ℝ} {f g : ℝ → ℝ}
    (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (af : a.Bounds u v f t) (bg : b.Bounds u v g t) :
    (a.div b).Bounds u v (fun z => f z/g z) t := by
  intro ok
  obtain ⟨good,val,sl⟩ := packed ok
  obtain ⟨ab,nz⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨a₀,d,df,a₁⟩ := af ga
  obtain ⟨b₀,e,dg,b₁⟩ := bg gb
  have q := Affine.boundDiv hu hv (fun _ => a₀) (fun _ => b₀)
  have nonzero := Span.nonzero b₀.range nz
  refine ⟨q val,(d-(f t/g t)*e)/g t,?_,Affine.boundDiv hu hv
    (Affine.boundSub hu hv (fun _ => a₁) (Affine.boundMul hu hv q (fun _ => b₁))) (fun _ => b₀) sl⟩
  convert df.fun_div dg nonzero using 1 <;> field_simp [nonzero] <;> ring

private theorem jet_sqrt {a : AffineJet} {u v t : ℝ} {f : ℝ → ℝ}
    (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (af : a.Bounds u v f t) :
    a.sqrt.Bounds u v (fun z => Real.sqrt (f z)) t := by
  intro ok
  obtain ⟨good,val,sl⟩ := packed ok
  obtain ⟨ga,rad⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨a₀,d,df,a₁⟩ := af ga
  have root := Affine.boundSqrt hu hv (fun _ => a₀)
  have pos := (Span.contains_root a₀.range rad).1
  refine ⟨root val,_,df.sqrt pos.ne',?_⟩
  rw [two_mul]
  exact Affine.boundDiv hu hv (fun _ => a₁) (Affine.boundAdd hu hv root root) sl

theorem respects {u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (t : ℝ) :
    Respects ops funOps (fun j f => j.Bounds u v f t) :=
  ⟨fun n => by
      change (point n).Bounds u v (fun _ => realLiteral n) t
      rw [realLiteral_eq]
      exact input (point_rep n _ _) (hasDerivAt_const _ _) (by simpa using point_rep 0 u v),
    jet_add hu hv,jet_sub hu hv,jet_mul hu hv,jet_div hu hv,jet_sqrt hu hv⟩

theorem enclosure {u v t : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    {c x : AffineJet} {C X : ℝ → ℝ} (hc : c.Bounds u v C t) (hx : x.Bounds u v X t) (q : Quantity) :
    (evaluate ops c x q).Bounds u v (fun z => atReal (C z) (X z) q) t := by
  have same : evaluate funOps C X q=fun z => atReal (C z) (X z) q := by
    funext z; exact evaluate_related (evalRespects z) rfl rfl q
  rw [← same]
  exact evaluate_related (respects hu hv t) hc hx q

end AffineJet
end
end ChemProofs.CPERecovery.Cert
