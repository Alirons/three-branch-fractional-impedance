module

public import ChemProofs.CPEArcLimits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Appendix B in the original x coordinate. The reconstruction below
    is valid on the whole strip, including the diagonal. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision Octic.Observation
open scoped ContDiff Topology
noncomputable section
attribute [local irreducible] evaluate
set_option maxHeartbeats 1600000

/-- Conversion from the certified rationalized expressions to the printed
    square-root formulas. No cancellation of c-x is used. -/
theorem strip_formulas {c x : ℝ} {z : Quantity → ℝ} (f : Equations c x z)
    (pos : ∀ key ∈ stripPositive, 0<z key) :
    z .p=z .n-z .gap ∧ z .m=w x/z .mass ∧ z .t=w c/z .mass ∧
    z .g=(z .ell-Real.sqrt (z .disc))/2 ∧ z .residual=v (z .y)-z .coeff := by
  have vc : 0<v c := div_pos (mul_pos (f.cv ▸ pos .c (by decide))
    (f.cb ▸ pos .cBar (by decide))) (by norm_num)
  have vx : 0<v x := div_pos (mul_pos (f.xv ▸ pos .x (by decide))
    (f.xb ▸ pos .xBar (by decide))) (by norm_num)
  have hj := pos .j (by decide)
  have hn := pos .n (by decide)
  have hs := mul_pos (pos .total (by decide)) (show 0<x from f.xv ▸ pos .x (by decide))
  refine ⟨?_,?_,?_,?_,f.resE⟩
  · have np : z .n*(z .n-z .gap)=z .mass := by
      have rt := Real.sq_sqrt (pos .rad (by decide)).le
      rw [f.nE]
      linear_combination (rt+f.radE)/4
    rw [f.pE]
    exact (div_eq_iff hn.ne').mpr (np.symm.trans (mul_comm _ _))
  · rw [f.mE,f.massE,w]
    field_simp
    ring
  · rw [f.tE,f.massE,w]
    field_simp
    ring
  · have rt := Real.sq_sqrt (pos .disc (by decide)).le
    have ds : (z .ell*z .ell-z .disc)*(z .total*x)=24*z .prod*z .prod := by
      apply (eq_div_iff hs.ne').mp
      rw [f.discE]
      ring
    rw [f.gE]
    symm
    apply (eq_div_iff (mul_ne_zero hs.ne' (pos .ellR (by decide)).ne')).mpr
    rw [f.ellRE]
    linear_combination ds/2-(z .total*x)*rt/2

def phi (c x : ℝ) := atReal c x .residual

theorem strip_coordinates :
    parameterInterval=Set.Icc (47/100:ℝ) (60/100) ∧
    coord wideE.lo= -(2/1000:ℝ) ∧ coord wideE.hi=(2/1000:ℝ) ∧
    ∀ c, wideGuide c=91/100-9/10*c := by
  norm_num [parameterInterval,wideC,wideE,wideGuide,guideBase,guideSlope,coord,scale,grid]
  intro c
  ring

theorem strip_zero {c : ℝ} (hc : c ∈ parameterInterval) :
    let lo := wideGuide c+coord wideE.lo
    let hi := wideGuide c+coord wideE.hi
    phi c lo<0 ∧ 0<phi c hi ∧
    ∀ x ∈ Set.Icc lo hi, phi c x=0 ↔ x=certifiedEnclosure.X c := by
  have h := certifiedEnclosure.edges c hc
  refine ⟨h.1,h.2,?_⟩
  intro x hx
  have e : x-wideGuide c ∈ offsetInterval := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  constructor
  · intro zero
    have z : continuation .residual c (x-wideGuide c)=0 := by
      unfold continuation
      rw [show wideGuide c+(x-wideGuide c)=x by ring]
      exact zero
    have a := certifiedEnclosure.graph.eq_root hc e z
    unfold GlobalEnclosure.X
    linarith
  · intro eq
    rw [eq]
    exact (certifiedEnclosure.graph.root_spec hc).2

theorem strip_vertical {c x : ℝ} (hc : c ∈ parameterInterval)
    (he : x-wideGuide c ∈ offsetInterval) : 0<deriv (phi c) x := by
  have d := (certifiedEnclosure.facts hc he).transverse
  have a := (differentiableAt_of_deriv_ne_zero d.ne').hasDerivAt
  have t : HasDerivAt (fun u : ℝ => u-wideGuide c) 1 x :=
    (hasDerivAt_id' x).sub_const _
  have b := a.comp x t
  have e : (continuation .residual c ∘ fun u : ℝ => u-wideGuide c) = phi c := by
    funext u
    simp only [Function.comp_apply,continuation,phi,show wideGuide c+(u-wideGuide c)=u by ring]
  rw [e,mul_one] at b
  rwa [b.deriv]

theorem section_quotient {F H : ℝ → ℝ → ℝ} {I : Set ℝ} {a b c : ℝ}
    (h : RegularSections F I a b) (hc : c ∈ interior I)
    (smooth : ContDiffAt ℝ ω (fun z : ℝ × ℝ => H z.1 z.2) (c,h.root c)) :
    deriv (fun t => H t (h.root t)) c =
      RegularSections.determinant H F c (h.root c) /
        RegularSections.verticalDeriv F c (h.root c) := by
  have hm := interior_subset hc
  obtain ⟨m,_⟩ := h.root_spec hm
  exact (eq_div_iff (h.vertical c hm _ ⟨m.1.le,m.2.le⟩).ne').mpr (h.observable_slope hc smooth)

end
end ChemProofs.CPERecovery.Cert
