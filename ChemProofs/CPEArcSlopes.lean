module

public import ChemProofs.CPEOcticDistribution
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Section 4. Derivatives in the coordinates of the *same* circuit.
    The second arc uses α=X(c), not c, as its independent variable. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Cert.GlobalEnclosure
open Filter Topology Octic.Observation
noncomputable section

set_option maxHeartbeats 2000000

variable {b : GlobalEnclosure} {l r xr c : ℝ}

private theorem inside (ends : Endpoints b l r xr) (hc : c ∈ Set.Ioo l r) :
    c ∈ interior parameterInterval := by
  have lo := ends.left.1
  have hi := ends.right.2
  norm_num [coord,leftSpan,scale,grid,Own.endCHi] at lo hi
  rw [parameterInterval,interior_Icc]
  norm_num [coord,wideC,scale,grid]
  constructor <;> linarith [hc.1,hc.2]

/-- First derivatives of all five observables, along the actual zero graph. -/
theorem graph_signs (b : GlobalEnclosure) (hc : c ∈ interior parameterInterval) :
    deriv b.X c<0 ∧ 0<deriv (b.observed .g) c ∧ deriv (b.observed .y) c<0 ∧
    deriv (b.observed .mn) c<0 ∧ deriv (b.observed .pq) c<0 := by
  have facts := b.at_root (interior_subset hc)
  have slope (key : Quantity) (hk : key ∈ shapeKeys) :
      deriv (b.observed key) c *
        RegularSections.verticalDeriv (continuation .residual) c (b.graph.root c) =
        tangent key c (b.graph.root c) :=
    b.graph.observable_slope hc (facts.smooth key hk)
  have neg (key : Quantity) (hk : key ∈ shapeKeys) (hs : (key,false) ∈ stripDirections) :
      deriv (b.observed key) c<0 := by
    have t : tangent key c (b.graph.root c)<0 := facts.tangents key false hs
    rw [← slope key hk] at t
    exact neg_of_mul_neg_left t facts.transverse.le
  have g : 0<tangent .g c (b.graph.root c) := facts.tangents .g true (by decide)
  rw [← slope .g (by decide)] at g
  rw [← show b.observed .x = b.X from funext b.observed_x]
  exact ⟨neg .x (by decide) (by decide),pos_of_mul_pos_left g facts.transverse.le,
    neg .y (by decide) (by decide),neg .mn (by decide) (by decide),neg .pq (by decide) (by decide)⟩

def secondArc (b : GlobalEnclosure) (l r α : ℝ) := b.observed .y (b.inverseX l r α)

private theorem quotient_rule {X Y F : ℝ → ℝ} {c : ℝ}
    (h : Y =ᶠ[𝓝 c] F ∘ X) (a : DifferentiableAt ℝ X c)
    (v : DifferentiableAt ℝ F (X c)) (dx : deriv X c < 0) (dy : deriv Y c < 0) :
    F (X c)=Y c ∧ deriv F (X c)=deriv Y c / deriv X c ∧ 0<deriv F (X c) := by
  have chain := (v.hasDerivAt.comp c a.hasDerivAt).congr_of_eventuallyEq h
  have eq : deriv F (X c) = deriv Y c / deriv X c := (eq_div_iff dx.ne).mpr chain.deriv.symm
  exact ⟨h.eq_of_nhds.symm,eq,by rw [eq]; exact div_pos_of_neg_of_neg dy dx⟩

/-- Both formulas displayed immediately before the inverse-function argument.
    The identity near c is differentiated before dividing by X'(c). -/
theorem arc_slopes (ends : Endpoints b l r xr) (hc : c ∈ Set.Ioo l r) :
    0 < deriv (b.observed .g) c ∧
    b.secondArc l r (b.X c)=b.observed .y c ∧
    deriv (b.secondArc l r) (b.X c)=deriv (b.observed .y) c / deriv b.X c ∧
    0 < deriv (b.secondArc l r) (b.X c) := by
  obtain ⟨dx,dg,dy,_⟩ := b.graph_signs (inside ends hc)
  have analytic : AnalyticAt ℝ (b.secondArc l r) (b.X c) :=
    (inverse_projection_analytic ends hc).2
  have local_id : b.observed .y =ᶠ[𝓝 c] (b.secondArc l r ∘ b.X) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with t ht
    simp only [Function.comp_apply,secondArc,inverseX_apply ends ht]
  exact ⟨dg,quotient_rule (X:=b.X) (Y:=b.observed .y) (F:=b.secondArc l r)
    local_id (graph_analytic ends hc).differentiableAt analytic.differentiableAt dx dy⟩

theorem physical_slopes :
    ∃ l r xr, Endpoints certifiedEnclosure l r xr ∧
      ∀ c ∈ Set.Ioo l r,
      0<deriv (certifiedEnclosure.observed .g) c ∧
      deriv (certifiedEnclosure.secondArc l r) (certifiedEnclosure.X c) =
        deriv (certifiedEnclosure.observed .y) c / deriv certifiedEnclosure.X c ∧
      0<deriv (certifiedEnclosure.secondArc l r) (certifiedEnclosure.X c) := by
  obtain ⟨l,r,xr,h⟩ := certifiedEnclosure.endpoints
  refine ⟨l,r,xr,h,?_⟩
  intro c hc
  obtain ⟨g,_,eq,pos⟩ := arc_slopes h hc
  exact ⟨g,eq,pos⟩

end
end ChemProofs.CPERecovery.Cert.GlobalEnclosure
