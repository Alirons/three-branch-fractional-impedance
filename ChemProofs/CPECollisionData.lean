module

public import ChemProofs.CPECancellationFamily
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A one-parameter construction for ambiguity on the T=2 cancellation locus. -/

@[expose] public section

namespace ChemProofs.CPERecovery.Collision

noncomputable section

def v (a : ℝ) := a*(1-a)/2
def w (a : ℝ) := (2-a)*v a/3
/-- Signed coefficient identities for a GL branch with roots u,-j,-k. -/
def Compatible (a u j k : ℝ) : Prop :=
  v a = u*(j+k)-j*k ∧ w a = u*j*k


/- The first branch order can be fixed independently in each existence certificate. -/
namespace Pencil

/-- The first pair of possible cubics shares p and -n. Their third roots
are -t and -m. Consequently K=pn and gap=n-p. -/
def delta (c x : ℝ) := w c-w x
def K (c x : ℝ) := (w c*v x-w x*v c)/delta c x
def gap (c x : ℝ) := K c x*(v x-v c)/delta c x
def n (c x : ℝ) := (gap c x+Real.sqrt ((gap c x)^2+4*K c x))/2
def p (c x : ℝ) := n c x-gap c x
def t (c x : ℝ) := w c/K c x
def m (c x : ℝ) := w x/K c x

/-- The competing cubics both contain -n and -m. The exponent x is one
known root of their compatibility cubic. The other admissible root is g. -/
def P (c x : ℝ) := n c x*m c x
def S (c x : ℝ) := n c x+m c x
def L (c x : ℝ) := 3-3*P c x/S c x-x
def E (c x : ℝ) := 6*(P c x)^2/(S c x*x)
def disc (c x : ℝ) := (L c x)^2-4*E c x
def g (c x : ℝ) := (L c x-Real.sqrt (disc c x))/2
def q (c x : ℝ) := (v (g c x)+P c x)/S c x

/-- The remaining original cubic has roots q,-m,-t. Its last two
coefficients prescribe its exponent y, leaving just one scalar equation. -/
def V (c x : ℝ) := q c x*(m c x+t c x)-m c x*t c x
def W (c x : ℝ) := q c x*m c x*t c x
def y (c x : ℝ) := 2-3*W c x/V c x
def residual (c x : ℝ) := v (y c x)-V c x

private theorem pn_eq {c x : ℝ} (hK : 0 < K c x) : p c x*n c x = K c x := by
  have h := Real.sq_sqrt (show 0 ≤ (gap c x)^2+4*K c x by nlinarith [sq_nonneg (gap c x)])
  unfold p n
  linear_combination h/4

theorem first_pair {c x : ℝ} (hd : delta c x ≠ 0) (hK : 0 < K c x) :
    Compatible c (p c x) (n c x) (t c x) ∧ Compatible x (p c x) (n c x) (m c x) := by
  have kp := pn_eq hK
  have ts : K c x*t c x = w c := by unfold t; field_simp [hK.ne']
  have ms : K c x*m c x = w x := by unfold m; field_simp [hK.ne']
  have ka : K c x-t c x*gap c x = v c := by
    unfold t gap
    field_simp [hK.ne',hd]
    unfold K delta
    field_simp [show w c-w x ≠ 0 from hd]
    <;> ring
  have kb : K c x-m c x*gap c x = v x := by
    unfold m gap
    field_simp [hK.ne',hd]
    unfold K delta
    field_simp [show w c-w x ≠ 0 from hd]
    <;> ring
  have dif : p c x-n c x = -gap c x := by unfold p; ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linear_combination -ka-kp-(t c x)*dif
  · rw [kp,ts]
  · linear_combination -kb-kp-(m c x)*dif
  · rw [kp,ms]

/-- If x is one possible exponent for the common negative pair, division
by X-x leaves a quadratic with sum L and product E. -/
theorem other_exponent {c x : ℝ} (h₀ : Compatible x (p c x) (n c x) (m c x))
    (hx : x ≠ 0) (hs : S c x ≠ 0) (hdisc : 0 ≤ disc c x) :
    Compatible (g c x) (q c x) (n c x) (m c x) := by
  obtain ⟨hv,hw⟩ := h₀
  change v x = p c x*S c x-P c x at hv
  have hp : w x = p c x*P c x := by unfold P; linear_combination hw
  have cx : x*(1-x)*((2-x)*S c x-3*P c x)-6*(P c x)^2 = 0 := by
    have v₀ : x*(1-x) = 2*(p c x*S c x-P c x) := by unfold v at hv; linear_combination 2*hv
    have w₀ : (2-x)*(p c x*S c x-P c x) = 3*p c x*P c x := by
      unfold w at hp
      linear_combination 3*hp-(2-x)*hv
    linear_combination ((2-x)*S c x-3*P c x)*v₀+2*(S c x)*w₀
  have sq := Real.sq_sqrt hdisc
  have quad : (g c x)^2-L c x*g c x+E c x = 0 := by
    unfold g disc
    unfold disc at sq
    linear_combination sq/4
  have gpoly : g c x*(1-g c x)*((2-g c x)*S c x-3*P c x)-6*(P c x)^2 = 0 := by
    have qclear : S c x*x*(g c x)^2-((3-x)*S c x-3*P c x)*x*g c x+6*(P c x)^2 = 0 := by
      calc
        _ = S c x*x*((g c x)^2-L c x*g c x+E c x) := by
          unfold L E
          field_simp [hs,hx] <;> ring
        _ = 0 := by rw [quad]; ring
    have h : x*(g c x*(1-g c x)*((2-g c x)*S c x-3*P c x)-6*(P c x)^2) = 0 := by
      linear_combination (g c x-x)*qclear+(g c x)*cx
    exact (mul_eq_zero.mp h).resolve_left hx
  have hq : q c x*S c x = v (g c x)+P c x := by unfold q; exact div_mul_cancel₀ _ hs
  constructor
  · change v (g c x) = q c x*S c x-P c x
    linarith
  · have H : (2-g c x)*v (g c x)*S c x-3*(v (g c x)+P c x)*P c x = 0 := by
      unfold v
      linear_combination gpoly/2
    have hm : S c x*(w (g c x)-q c x*n c x*m c x) = 0 := by
      unfold w
      change _ = 0
      have pr : n c x*m c x = P c x := rfl
      rw [show q c x*n c x*m c x = q c x*P c x by rw [← pr]; ring]
      linear_combination H/3-P c x*hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hs)

theorem last_original {c x : ℝ} (hv : V c x ≠ 0) (hz : residual c x = 0) :
    Compatible (y c x) (q c x) (m c x) (t c x) := by
  have e : v (y c x) = V c x := sub_eq_zero.mp hz
  refine ⟨e,?_⟩
  change w (y c x) = W c x
  unfold w
  rw [e]
  unfold y
  field_simp [hv]
  <;> ring

end Pencil

/-- Specialization for the hidden-pole example. -/
def a₀ : ℝ := 1/12

/-- The first pair of possible cubics shares p and -n. Their third roots
are -t and -m. Consequently K=pn and gap=n-p. -/
def delta (x : ℝ) := w a₀-w x
def K (x : ℝ) := (w a₀*v x-w x*v a₀)/delta x
def gap (x : ℝ) := K x*(v x-v a₀)/delta x
def n (x : ℝ) := (gap x+Real.sqrt ((gap x)^2+4*K x))/2
def p (x : ℝ) := n x-gap x
def t (x : ℝ) := w a₀/K x
def m (x : ℝ) := w x/K x

/-- The competing cubics both contain -n and -m. The exponent x is one
known root of their compatibility cubic. The other admissible root is g. -/
def P (x : ℝ) := n x*m x
def S (x : ℝ) := n x+m x
def L (x : ℝ) := 3-3*P x/S x-x
def E (x : ℝ) := 6*(P x)^2/(S x*x)
def disc (x : ℝ) := (L x)^2-4*E x
def g (x : ℝ) := (L x-Real.sqrt (disc x))/2
def q (x : ℝ) := (v (g x)+P x)/S x

/-- The remaining original cubic has roots q,-m,-t. Its last two
coefficients prescribe its exponent y, leaving just one scalar equation. -/
def V (x : ℝ) := q x*(m x+t x)-m x*t x
def W (x : ℝ) := q x*m x*t x
def y (x : ℝ) := 2-3*W x/V x
def residual (x : ℝ) := v (y x)-V x

theorem first_pair {x : ℝ} (hd : delta x ≠ 0) (hK : 0 < K x) :
    Compatible a₀ (p x) (n x) (t x) ∧ Compatible x (p x) (n x) (m x) :=
  Pencil.first_pair (c := a₀) (x := x) hd hK

/-- If x is one possible exponent for the common negative pair, division
by X-x leaves a quadratic with sum L and product E. -/
theorem other_exponent {x : ℝ} (h₀ : Compatible x (p x) (n x) (m x))
    (hx : x ≠ 0) (hs : S x ≠ 0) (hdisc : 0 ≤ disc x) :
    Compatible (g x) (q x) (n x) (m x) :=
  Pencil.other_exponent (c := a₀) (x := x) h₀ hx hs hdisc

theorem last_original {x : ℝ} (hv : V x ≠ 0) (hz : residual x = 0) :
    Compatible (y x) (q x) (m x) (t x) :=
  Pencil.last_original (c := a₀) (x := x) hv hz

end
end ChemProofs.CPERecovery.Collision
