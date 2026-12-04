module

public import ChemProofs.CPEOcticRealization
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Local analytic continuation of a physical zero with a nonzero x derivative. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation
open Collision
open scoped Topology ContDiff
noncomputable section

theorem pencil_smooth {c x : ℝ} (h : PencilDomain c x) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => Pencil.residual z.1 z.2) (c,x) := by
  let At (f : ℝ → ℝ → ℝ) := ContDiffAt ℝ ω (fun z : ℝ × ℝ => f z.1 z.2) (c,x)
  have cv : ContDiff ℝ ω v := by unfold v; fun_prop
  have cw : ContDiff ℝ ω w := by unfold w; fun_prop
  have cd : At Pencil.delta := by dsimp [At,Pencil.delta]; fun_prop
  have ck : At Pencil.K := by dsimp [At,Pencil.K]; apply ContDiffAt.div _ cd h.deltaNeg.ne; fun_prop
  have cg : At Pencil.gap := by
    dsimp [At,Pencil.gap]
    exact (ck.mul (by fun_prop)).div cd h.deltaNeg.ne
  have cn : At Pencil.n := by
    dsimp [At,Pencil.n]
    have rad : (Pencil.gap c x)^2+4*Pencil.K c x≠0 := by
      nlinarith [h.kPos,sq_nonneg (Pencil.gap c x)]
    exact (cg.add (((cg.pow 2).add (contDiffAt_const.mul ck)).sqrt rad)).div_const 2
  have cp : At Pencil.p := cn.sub cg
  have cm : At Pencil.m := by dsimp [At,Pencil.m]; exact (by fun_prop : ContDiffAt ℝ ω (fun z : ℝ × ℝ => w z.2) (c,x)).div ck h.kPos.ne'
  have ct : At Pencil.t := by dsimp [At,Pencil.t]; exact (by fun_prop : ContDiffAt ℝ ω (fun z : ℝ × ℝ => w z.1) (c,x)).div ck h.kPos.ne'
  have cP : At Pencil.P := cn.mul cm
  have cS : At Pencil.S := cn.add cm
  have sp : 0<Pencil.S c x := add_pos ((h.low.trans h.middle).trans h.high) (h.low.trans h.middle)
  have cL : At Pencil.L := (contDiffAt_const.sub ((contDiffAt_const.mul cP).div cS sp.ne')).sub contDiffAt_snd
  have cE : At Pencil.E := (contDiffAt_const.mul (cP.pow 2)).div (cS.mul contDiffAt_snd) (mul_pos sp h.xRange.1).ne'
  have cD : At Pencil.disc := (cL.pow 2).sub (contDiffAt_const.mul cE)
  have cG : At Pencil.g := (cL.sub (cD.sqrt h.discPos.ne')).div_const 2
  have cq : At Pencil.q := ((cv.contDiffAt.comp _ cG).add cP).div cS sp.ne'
  have cV : At Pencil.V := (cq.mul (cm.add ct)).sub (cm.mul ct)
  have cW : At Pencil.W := (cq.mul cm).mul ct
  have cy : At Pencil.y := contDiffAt_const.sub ((contDiffAt_const.mul cW).div cV h.vPos.ne')
  exact (cv.contDiffAt.comp _ cy).sub cV

/-- Scalar implicit function theorem, retaining analyticity at an endpoint of
    a closed parameter range by giving an extension to a neighbourhood. -/
theorem analytic_zero {f : ℝ × ℝ → ℝ} {c x : ℝ} (smooth : ContDiffAt ℝ ω f (c,x))
    (zero : f (c,x)=0) (reg : deriv (fun y => f (c,y)) x≠0) :
    ∃ ψ : ℝ → ℝ, ψ c=x ∧ AnalyticAt ℝ ψ c ∧ ∀ᶠ u in 𝓝 c, f (u,ψ u)=0 := by
  have pn : (ω : WithTop ℕ∞)≠0 := by simp
  let L := (fderiv ℝ f (c,x)) ∘L (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have fixed : HasFDerivAt (fun y => f (c,y)) L x :=
    (smooth.differentiableAt pn).hasFDerivAt.comp x (hasFDerivAt_prodMk_right c x)
  have nz : L 1≠0 := fixed.hasDerivAt.deriv ▸ reg
  have scalar (y : ℝ) : L y = y*(L 1) := by
    calc
      L y = L (y • (1:ℝ)) := by simp
      _ = y*(L 1) := by rw [map_smul]; rfl
  let inv : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have invert : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv)
    · apply ContinuousLinearMap.ext
      intro y
      change L ((L 1)⁻¹*y)=y
      rw [scalar ((L 1)⁻¹*y)]; field_simp [nz] <;> ring
    · apply ContinuousLinearMap.ext
      intro y
      change (L 1)⁻¹*L y=y
      rw [scalar y]; field_simp [nz] <;> ring
  let ψ := smooth.implicitFunction pn invert
  refine ⟨ψ,smooth.implicitFunction_apply_self pn invert,(smooth.contDiffAt_implicitFunction pn invert).analyticAt,?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction pn invert] with u hu
  exact hu.trans zero

theorem physical_analytic_zero {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0)
    (reg : deriv (Pencil.residual c) x≠0) :
    ∃ ψ : ℝ → ℝ, ψ c=x ∧ AnalyticAt ℝ ψ c ∧ ∀ᶠ u in 𝓝 c, Pencil.residual u (ψ u)=0 :=
  analytic_zero (pencil_smooth h) zero reg

end
end ChemProofs.CPERecovery.Octic.Observation
