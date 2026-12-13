module

public import ChemProofs.CPEArcSlopes
public import ChemProofs.CPEEliminantCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! One-sided limits in the coordinates of a single circuit and
    the derivative equation defining the right boundary. -/
@[expose] public section
namespace ChemProofs.CPERecovery
open Filter Topology Collision Octic.Observation
noncomputable section

theorem coefficient_derivatives (x : ℝ) :
    HasDerivAt v ((1-2*x)/2) x ∧ HasDerivAt w ((2-6*x+3*x^2)/6) x := by
  have t : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
  have dv : HasDerivAt v ((1-2*x)/2) x := by
    convert (t.mul (t.const_sub 1)).div_const 2 using 1
    · rfl
    ring
  refine ⟨dv,?_⟩
  convert ((t.const_sub 2).mul dv).div_const 3 using 1
  · rfl
  unfold v
  ring

namespace Cert.GlobalEnclosure
attribute [local irreducible] evaluate
set_option maxHeartbeats 1200000

variable {b : GlobalEnclosure} {l r xr : ℝ}

theorem right_slope (h : Endpoints b l r xr) :
    0<deriv v xr ∧ Own.S xr r=2*deriv w xr/deriv v xr := by
  obtain ⟨dv,dw⟩ := coefficient_derivatives xr
  rw [dv.deriv,dw.deriv,h.level,Own.endM]
  have hi := h.lastX.2
  unfold Own.endXHi at hi
  have e : 0<1-2*xr := by linarith
  constructor
  · positivity
  · field_simp
    <;> ring

private theorem interior_ends (h : Endpoints b l r xr) :
    l ∈ interior parameterInterval ∧ r ∈ interior parameterInterval := by
  have a := h.left
  have c := h.right
  rw [parameterInterval,interior_Icc]
  norm_num [LeftLocation,Set.mem_Ioo,coord,leftSpan,wideC,scale,grid,Own.endCLo,Own.endCHi] at a c ⊢
  constructor <;> constructor <;> linarith

private theorem arc_continuity (b : GlobalEnclosure) {u : ℝ} (hu : u ∈ interior parameterInterval) :
    ContinuousAt (fun c => (c,b.observed .g c)) u ∧
    ContinuousAt (fun c => (b.X c,b.observed .y c)) u := by
  have obs (k : Quantity) (hk : k ∈ shapeKeys) : ContinuousAt (b.observed k) u :=
    (b.observe_continuous hk).continuousAt (mem_interior_iff_mem_nhds.mp hu)
  have x : ContinuousAt b.X u := by
    rw [← show b.observed .x = b.X from funext b.observed_x]
    exact obs .x (by decide)
  exact ⟨continuousAt_id.prodMk (obs .g (by decide)),x.prodMk (obs .y (by decide))⟩

theorem arc_limits (h : Endpoints b l r xr) :
    Tendsto (fun c => (c,b.observed .g c)) (𝓝[>] l) (𝓝 (l,b.observed .g l)) ∧
    Tendsto (fun c => (b.X c,b.observed .y c)) (𝓝[>] l) (𝓝 (l,b.observed .y l)) ∧
    b.observed .g l < b.observed .y l ∧
    Tendsto (fun c => (c,b.observed .g c)) (𝓝[<] r) (𝓝 (r,xr)) ∧
    Tendsto (fun c => (b.X c,b.observed .y c)) (𝓝[<] r) (𝓝 (xr,r)) ∧ xr<r := by
  obtain ⟨hl,hr⟩ := interior_ends h
  obtain ⟨a,b'⟩ := b.arc_continuity hl
  obtain ⟨c,d⟩ := b.arc_continuity hr
  refine ⟨a.tendsto.mono_left nhdsWithin_le_nhds,?_,?_,?_,?_,?_⟩
  · simpa only [h.start] using b'.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] l ≤ 𝓝 l)
  · linarith [h.gLeft.2,h.yLeft.1]
  · simpa only [h.exponents.1] using c.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] r ≤ 𝓝 r)
  · simpa only [h.finish,h.exponents.2] using d.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] r ≤ 𝓝 r)
  · have lo := h.right.1
    have hi := h.lastX.2
    norm_num [Own.endCLo,Own.endXHi] at lo hi
    linarith

end Cert.GlobalEnclosure
end
end ChemProofs.CPERecovery
