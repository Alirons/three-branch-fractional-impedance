module

public import ChemProofs.CPEDoubleCancellationCurve
public import ChemProofs.CPEEliminantCalculus
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Sections 2–3 and Appendix C. The real reciprocal curve, including
    its derivative, strict convexity and the continuous diagonal values. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation
open Filter Topology
noncomputable section

def domain : Set ℝ := Set.Ioo (3/2) 3
variable {x y z : ℝ}

theorem curve_point (h : x ∈ domain) : Point x (curve x) := by
  have l := (sub_pos.mpr h.1).ne'
  have r := (sub_pos.mpr h.2).ne'
  refine ⟨h.1,h.2,?_⟩
  have ll : low x*(x-3/2)=1 := div_mul_cancel₀ 1 l
  have rr : high x*(3-x)=1 := div_mul_cancel₀ 1 r
  unfold curve
  linear_combination (9/4)*(3-x)*ll+18*(x-3/2)*rr

theorem quotient_formula (h : x ∈ domain) :
    curve x=x^3/((x-3/2)*(3-x)) := by
  apply (eq_div_iff (mul_ne_zero (sub_pos.mpr h.1).ne' (sub_pos.mpr h.2).ne')).mpr
  rw [← mul_assoc]
  exact (curve_point h).law

private theorem derivatives (h : x ∈ domain) :
    HasDerivAt low (-(low x)^2) x ∧ HasDerivAt high ((high x)^2) x := by
  have t : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
  constructor
  · convert (t.sub_const (3/2)).inv (sub_pos.mpr h.1).ne' using 1
    · funext u; simp [low]
    · simp [low,div_eq_mul_inv]
  · convert (t.const_sub 3).inv (sub_pos.mpr h.2).ne' using 1
    · funext u; simp [high]
    · simp [high,div_pow]

theorem derivative_curve (h : x ∈ domain) : HasDerivAt curve (slope x x) x := by
  obtain ⟨l,r⟩ := derivatives h
  have t : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
  convert (((t.neg.sub_const (9/2)).add (l.const_mul (9/4))).add (r.const_mul 18)) using 1
  · rfl
  · unfold slope; ring

theorem curvature (h : x ∈ domain) :
    deriv (deriv curve) x=(9/2)/(x-3/2)^3+36/(3-x)^3 ∧ 0<deriv (deriv curve) x := by
  have eq : deriv curve =ᶠ[𝓝 x] fun t => slope t t := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with t ht
    exact (derivative_curve ht).deriv
  obtain ⟨l,r⟩ := derivatives h
  have a : HasDerivAt (fun t => slope t t) (2*second x x x) x := by
    convert (((hasDerivAt_const x (-1:ℝ)).sub ((l.const_mul (9/4)).mul l)).add
      ((r.const_mul 18).mul r)) using 1
    · rfl
    · unfold second; ring
  rw [eq.deriv_eq,a.deriv]
  constructor
  · unfold second low high
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  · linarith only [second_gt_eighteen (curve_point h) (curve_point h) (curve_point h)]

theorem strict_convexity : StrictConvexOn ℝ domain curve := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · exact fun _ h => (derivative_curve h).continuousAt.continuousWithinAt
  · exact fun _ h => (curvature h).2

theorem repeated_secants (hx : x ∈ domain) (hy : y ∈ domain) (hz : z ∈ domain) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ => second t.1 t.2.1 t.2.2) (x,y,z) ∧
    18<second x y z ∧ (4/9)*curve x<second x y z ∧
    2*second x x x=deriv (deriv curve) x := by
  have l := curve_point hx
  have r := curve_point hy
  have t := curve_point hz
  refine ⟨?_,second_gt_eighteen l r t,second_gt_value l r t,?_⟩
  · unfold second low high
    have x₁ := (sub_pos.mpr hx.1).ne'
    have x₂ := (sub_pos.mpr hx.2).ne'
    have y₁ := (sub_pos.mpr hy.1).ne'
    have y₂ := (sub_pos.mpr hy.2).ne'
    have z₁ := (sub_pos.mpr hz.1).ne'
    have z₂ := (sub_pos.mpr hz.2).ne'
    fun_prop (disch := assumption)
  · rw [(curvature hx).1]
    unfold second low high
    simp only [div_eq_mul_inv,← inv_pow]
    ring

theorem adjacent_secants (hx : x ∈ domain) (hy : y ∈ domain) (hz : z ∈ domain)
    (xy : x<y) (yz : y<z) :
    (curve y-curve x)/(y-x)=slope x y ∧ (curve z-curve y)/(z-y)=slope y z ∧
    slope x y<slope y z := by
  have a := curve_point hx
  have b := curve_point hy
  have c := curve_point hz
  rw [chord a b,chord b c]
  exact ⟨mul_div_cancel_left₀ _ (sub_pos.mpr xy).ne',mul_div_cancel_left₀ _ (sub_pos.mpr yz).ne',
    sub_pos.mp ((step (y:=y) a c).symm ▸
      mul_pos (sub_pos.mpr (xy.trans yz)) (lt_trans (by norm_num) (second_gt_eighteen a b c)))⟩

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
