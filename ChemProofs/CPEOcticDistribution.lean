module

public import ChemProofs.CPEOcticGlobalChecks
public import ChemProofs.CPEOcticPhysicalArc

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision Octic.Observation
noncomputable section

theorem certifiedEnclosure : GlobalEnclosure where
  outer := physical_in_strip exterior_cover
  facts hc he := strip_properties continuation_cover ⟨inSegment.mpr hc,inSegment.mpr he⟩
  edges c hc := ⟨edge_properties (lower := true) lower_cover (inSegment.mpr hc),
    edge_properties (lower := false) upper_cover (inSegment.mpr hc)⟩

/-- All physical zeros, their endpoint degeneracies, and both projections to
    the exponents of a single circuit. All numerical hypotheses are discharged. -/
theorem physical_distribution :
    ∃ l r xr, Endpoints certifiedEnclosure l r xr ∧
      (∀ c x : ℝ, (PencilDomain c x ∧ Pencil.residual c x=0) ↔ c ∈ Set.Ioo l r ∧ x=certifiedEnclosure.X c) ∧
      (∀ c ∈ Set.Ioo l r, AnalyticAt ℝ certifiedEnclosure.X c) ∧
      (∀ α β : ℝ, (∃ h₁ h₂, Own.Conductances α β h₁ h₂) ↔ ∃ c ∈ Set.Ioo l r,
        (α=c ∧ β=certifiedEnclosure.observed .g c) ∨ (α=certifiedEnclosure.X c ∧ β=certifiedEnclosure.observed .y c)) ∧
      (∀ α : ℝ, (∃! p : ℝ × ℝ × ℝ, Own.Conductances α p.1 p.2.1 p.2.2) ↔ α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r) ∧
      (∀ α : ℝ, (∃ β h₁ h₂, Own.Conductances α β h₁ h₂) ↔ α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r) := by
  obtain ⟨l,r,xr,h⟩ := certifiedEnclosure.endpoints
  exact ⟨l,r,xr,h,GlobalEnclosure.physical_iff h,fun _ => GlobalEnclosure.graph_analytic h,
    GlobalEnclosure.own_arcs h,GlobalEnclosure.unique_components h,GlobalEnclosure.alpha_range h⟩

theorem branch_directions :
    StrictAntiOn certifiedEnclosure.X parameterInterval ∧
    StrictMonoOn (certifiedEnclosure.observed .g) parameterInterval ∧
    StrictAntiOn (certifiedEnclosure.observed .y) parameterInterval ∧
    StrictAntiOn (certifiedEnclosure.observed .mn) parameterInterval ∧
    StrictAntiOn (certifiedEnclosure.observed .pq) parameterInterval :=
  ⟨certifiedEnclosure.x_decreases,
   certifiedEnclosure.observe_direction (sign := true) (by decide) (by decide),
   certifiedEnclosure.observe_direction (sign := false) (by decide) (by decide),
   certifiedEnclosure.observe_direction (sign := false) (by decide) (by decide),
   certifiedEnclosure.observe_direction (sign := false) (by decide) (by decide)⟩

/-- The component and exponent bounds refer to the unique admissible ordered
    input at the half-order section. -/
theorem half_order_unique :
    ∃ x ∈ Set.Ioo Octic.left Octic.right, Pencil.residual (1/2) x=0 ∧
      ∃ β s a d : ℝ, β=Pencil.g (1/2) x ∧ s=Pencil.n (1/2) x ∧ Own.Conductances (1/2) β a d ∧
        β ∈ Set.Ioo (306449/1000000:ℝ) (306452/1000000) ∧ s ∈ Set.Ioo (463120/1000000:ℝ) (463122/1000000) ∧
        a ∈ Set.Ioo (984613/1000000:ℝ) (984615/1000000) ∧ d ∈ Set.Ioo (819807/1000000:ℝ) (819813/1000000) ∧
        ∀ β' a' d', Own.Conductances (1/2) β' a' d' → β'=β ∧ a'=a ∧ d'=d := by
  obtain ⟨l,r,xr,ends⟩ := certifiedEnclosure.endpoints
  obtain ⟨x,box,zero,β,s,a,d,betaEq,sEq,h,bBox,sBox,aBox,dBox⟩ := half_section
  refine ⟨x,box,zero,β,s,a,d,betaEq,sEq,h,bBox,sBox,aBox,dBox,?_⟩
  intro β' a' d' k
  have eqn := GlobalEnclosure.beta_unique ends ⟨a',d',k⟩ ⟨a,d,h⟩
  subst β'
  exact ⟨rfl,Own.conductances_unique k h⟩

end
end ChemProofs.CPERecovery.Cert

#print axioms ChemProofs.CPERecovery.Cert.physical_distribution
#print axioms ChemProofs.CPERecovery.Cert.branch_directions
#print axioms ChemProofs.CPERecovery.Cert.half_order_unique
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.observed_exponents_analytic
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.inverse_projection_analytic
