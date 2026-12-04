module

public import ChemProofs.CPEOcticNarrowAnalytic
public import ChemProofs.CPEOcticNarrowCertificate

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open scoped Topology
noncomputable section

/-- Every point of the closed strip is physical; each vertical section has
    one zero, with the strict derivative bound also valid on the edges. -/
theorem narrow_family {c : ℝ} (hc : c ∈ Set.Icc ((49:ℝ)/100) (51/100)) :
    (∀ x : ℝ, |x-predictor c| ≤ 6/1000000 →
      Octic.Observation.PencilDomain c x ∧ Pencil.p c x<1/2 ∧ 13/5<deriv (Pencil.residual c) x) ∧
    ∃! x : ℝ, |x-predictor c| ≤ 6/1000000 ∧ Pencil.residual c x=0 :=
  band_from_cells all_narrow_cells hc

theorem narrow_analytic_branch {c x : ℝ} (hc : c ∈ Set.Icc ((49:ℝ)/100) (51/100))
    (hx : |x-predictor c| ≤ 6/1000000) (zero : Pencil.residual c x=0) :
    ∃ ψ : ℝ → ℝ, ψ c=x ∧ AnalyticAt ℝ ψ c ∧
      ∀ᶠ u in 𝓝 c, |ψ u-predictor u| < 6/1000000 ∧ Pencil.residual u (ψ u)=0 :=
  analytic_band_from_cells all_narrow_cells hc hx zero

end
end ChemProofs.CPERecovery.Cert

#print axioms ChemProofs.CPERecovery.Cert.narrow_family
#print axioms ChemProofs.CPERecovery.Cert.narrow_analytic_branch
