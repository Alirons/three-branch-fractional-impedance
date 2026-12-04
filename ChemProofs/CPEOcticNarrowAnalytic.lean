module

public import ChemProofs.CPEOcticNarrow
public import ChemProofs.CPEOcticImplicit

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open scoped Topology
noncomputable section

/-- Every point of the closed strip is physical; each vertical section has
    one zero, with the strict derivative bound also valid on the edges. -/
theorem band_from_cells (cert : ∀ i < 625, narrowCheck i=true) {c : ℝ} (hc : c ∈ Set.Icc ((49:ℝ)/100) (51/100)) :
    (∀ x : ℝ, |x-predictor c| ≤ 6/1000000 →
      Octic.Observation.PencilDomain c x ∧ Pencil.p c x<1/2 ∧ 13/5<deriv (Pencil.residual c) x) ∧
    ∃! x : ℝ, |x-predictor c| ≤ 6/1000000 ∧ Pencil.residual c x=0 := by
  have h := narrow_of_checks cert hc
  simpa only [mem_narrow_window] using And.intro h.1 h.2.2

theorem analytic_band_from_cells (cert : ∀ i < 625, narrowCheck i=true) {c x : ℝ} (hc : c ∈ Set.Icc ((49:ℝ)/100) (51/100))
    (hx : |x-predictor c| ≤ 6/1000000) (zero : Pencil.residual c x=0) :
    ∃ ψ : ℝ → ℝ, ψ c=x ∧ AnalyticAt ℝ ψ c ∧
      ∀ᶠ u in 𝓝 c, |ψ u-predictor u| < 6/1000000 ∧ Pencil.residual u (ψ u)=0 := by
  have facts := narrow_of_checks cert hc
  have ⟨domain,_,pos⟩ := facts.1 x (mem_narrow_window.mpr hx)
  have interior : |x-predictor c| < 6/1000000 := by
    have ⟨l,r⟩ := mem_narrow_window.mpr hx
    have strictL := lt_of_le_of_ne l (fun e => facts.2.1.1.ne ((congrArg (Pencil.residual c) e).trans zero))
    have strictR := lt_of_le_of_ne r (fun e => facts.2.1.2.ne' ((congrArg (Pencil.residual c) e).symm.trans zero))
    have w : coord width=(6:ℝ)/1000000 := by norm_num [coord,scale,grid,width]
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨ψ,value,analytic,eqn⟩ := Octic.Observation.physical_analytic_zero domain zero
    (lt_trans (by norm_num : (0:ℝ)<13/5) pos).ne'
  refine ⟨ψ,value,analytic,?_⟩
  have pred : Continuous predictor := by unfold predictor; fun_prop
  have cont := (analytic.continuousAt.sub pred.continuousAt).abs
  have within := cont.eventually_lt_const (show |ψ c-predictor c|<6/1000000 by simpa only [value] using interior)
  exact within.and eqn

end
end ChemProofs.CPERecovery.Cert
