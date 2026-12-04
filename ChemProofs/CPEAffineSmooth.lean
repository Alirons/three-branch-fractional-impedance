module

public import ChemProofs.CPEAffineAxes
public import ChemProofs.CPEOcticProgram
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Analyticity of the regular two-variable expression, including points on
    the diagonal where the physical divided-difference formula is singular. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open scoped ContDiff
noncomputable section

def pairOps : Ops ((ℝ × ℝ) → ℝ) :=
  ⟨fun n _ => realLiteral n,fun f g z => f z+g z,fun f g z => f z-g z,
   fun f g z => f z*g z,fun f g z => f z/g z,fun f z => Real.sqrt (f z)⟩

def Affine.Smooth (m : Affine) (u v : ℝ) (z : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :=
  m.good=true → m.Represents u v (f z) ∧ ContDiffAt ℝ ω f z

theorem smooth_respects {u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) (z : ℝ × ℝ) :
    Respects Affine.ops pairOps (fun m => m.Smooth u v z) := by
  constructor
  · intro n _
    change (Affine.point n).Represents u v (realLiteral n) ∧ ContDiffAt ℝ ω (fun _ => realLiteral n) z
    rw [realLiteral_eq]
    exact ⟨Affine.constant_rep (Span.atPoint n) u v,contDiffAt_const⟩
  · intro a b f g af bg ok
    obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨Affine.boundAdd hu hv (fun h => (af h).1) (fun h => (bg h).1) ok,(af ga).2.add (bg gb).2⟩
  · intro a b f g af bg ok
    obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨Affine.boundSub hu hv (fun h => (af h).1) (fun h => (bg h).1) ok,(af ga).2.sub (bg gb).2⟩
  · intro a b f g af bg ok
    obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨Affine.boundMul hu hv (fun h => (af h).1) (fun h => (bg h).1) ok,(af ga).2.mul (bg gb).2⟩
  · intro a b f g af bg ok
    obtain ⟨ga,inv⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,ny⟩ := Bool.and_eq_true_iff.mp inv
    obtain ⟨gb,_⟩ := Bool.and_eq_true_iff.mp ab
    have nz := Span.nonzero (bg gb).1.range ny
    exact ⟨Affine.boundDiv hu hv (fun h => (af h).1) (fun h => (bg h).1) ok,(af ga).2.div (bg gb).2 nz⟩
  · intro a f af ok
    obtain ⟨t,_⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b,_⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨s,rad⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨ga,_⟩ := Bool.and_eq_true_iff.mp s
    have nz := (Span.contains_root (af ga).1.range rad).1.ne'
    exact ⟨Affine.boundSqrt hu hv (fun h => (af h).1) ok,(af ga).2.sqrt nz⟩

theorem smooth_evaluate {u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) {z : ℝ × ℝ}
    {a b : Affine} {f g : ℝ × ℝ → ℝ} (af : a.Smooth u v z f) (bg : b.Smooth u v z g) (q : Quantity) :
    (evaluate Affine.ops a b q).Smooth u v z (fun t => atReal (f t) (g t) q) := by
  have same : evaluate pairOps f g q=fun t => atReal (f t) (g t) q := by
    funext t
    have obs : Respects pairOps realOps (fun (h : ℝ × ℝ → ℝ) r => h t=r) := by
      constructor <;> intros <;> simp_all [pairOps,realOps]
    exact evaluate_related obs rfl rfl q
  rw [← same]
  exact evaluate_related (smooth_respects hu hv z) af bg q

end
end ChemProofs.CPERecovery.Cert
