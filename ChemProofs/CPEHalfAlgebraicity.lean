module

public import ChemProofs.CPEHalfNorm
public import ChemProofs.CPECalibratedExamples
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Connect the polynomial certificate to the physical half-order example. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic
open HalfNorm
open Collision (v w)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem final_cubic {x : ℝ} (C : Controls x) (zero : residual x=0) :
    2*(V x)^3+(2*V x-3*W x)*(V x-3*W x)=0 := by
  have eq : v (y x) = V x := sub_eq_zero.mp zero
  have yv : y x*V x=2*V x-3*W x := by
    change (2-3*W x/V x)*V x=_
    rw [sub_mul,div_mul_cancel₀ _ C.vPos.ne']
  unfold v at eq
  have yv' : (y x-1)*V x=V x-3*W x := by linear_combination yv
  rw [← yv',← yv]
  linear_combination -2*(V x)^2*eq

private theorem scaled_cubic {x : ℝ} (C : Controls x) (zero : residual x=0)
    (H h D : ℝ) :
    HalfNorm.last (scalar ℝ) (3*m x) (H*t x) H h (h*S x) (h*P x) D (D*g x)=0 := by
  have qs : q x*S x = v (g x)+P x := div_mul_cancel₀ _ C.sPos.ne'
  unfold v at qs
  let Q := 2*(h*S x)*(D*D)
  have qeq : h*(D*g x*(D-D*g x))+2*(h*P x)*(D*D)=Q*q x := by
    unfold Q
    linear_combination -2*h*D^2*qs
  let F := 3*H*Q
  have veq : Q*q x*(3*m x*H+3*(H*t x))-Q*(3*m x*(H*t x))=F*V x := by
    change _=3*H*Q*(q x*(m x+t x)-m x*t x)
    ring
  have weq : Q*q x*(3*m x*(H*t x))=F*W x := by
    change _=3*H*Q*(q x*m x*t x)
    ring
  simp only [HalfNorm.last,scalar,Nat.cast_ofNat]
  rw [qeq,veq,weq]
  change 2*(F*V x*(F*V x*(F*V x)))+F*((2*(F*V x)-3*(F*W x))*(F*V x-3*(F*W x)))=0
  linear_combination F^3*(final_cubic C zero)

private theorem scaled_g {x : ℝ} (C : Controls x) (h : ℝ) :
    let J := h*S x
    let R := h*P x
    let D := x*h*J
    (D*g x)^2=x*h*((3-x)*J-3*R)*(D*g x)+(0-6*(R*R*D)) := by
  have sq : Real.sqrt ((L x)^2-4*E x)^2=(L x)^2-4*E x := Real.sq_sqrt C.discPos.le
  have eq : (g x)^2-L x*g x+E x=0 := by
    change ((L x-Real.sqrt ((L x)^2-4*E x))/2)^2-
      L x*((L x-Real.sqrt ((L x)^2-4*E x))/2)+E x=0
    linear_combination sq/4
  have xn : x≠0 := by linarith [C.xBand.1]
  have ls : L x*S x=(3-x)*S x-3*P x := by
    change (3-3*P x/S x-x)*S x=_
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ C.sPos.ne']
    ring
  have es : E x*(S x*x)=6*(P x)^2 := div_mul_cancel₀ _ (mul_ne_zero C.sPos.ne' xn)
  have gq : S x*x*(g x)^2-((3-x)*S x-3*P x)*x*g x+6*(P x)^2=0 := by
    linear_combination S x*x*eq + x*g x*ls - es
  dsimp only
  linear_combination h^4*S x*x*gq

private theorem middle_zero {x : ℝ} (C : Controls x) (zero : residual x=0)
    (H A : ℝ) :
    middle (scalar ℝ) x (3*m x) (H*t x) H A (A*n x)=0 := by
  have seq : 3*(A*n x)+A*(3*m x)=3*A*S x := by
    change _=3*A*(n x+m x)
    ring
  have peq : A*n x*(3*m x)=3*A*P x := by
    change _=3*A*(n x*m x)
    ring
  simp only [middle,scalar,Nat.cast_ofNat,Nat.cast_zero]
  rw [seq,peq]
  exact remove_zero (scaled_g C (3*A)) (scaled_cubic C zero H (3*A) _)

private theorem scale_identities {x : ℝ} (C : Controls x) :
    let d := 4*(x*x)-10*x+3
    let j := x*(x-1)
    let A := 2*(d*d)
    2*d*K x=j ∧ A*gap x=6*j*(2*x-1) ∧ (x-2)*d=3*m x ∧ d=8*j*t x := by
  intro d j A
  have hd := C.deltaNeg.ne
  have hk := C.kPos.ne'
  have keq : 2*d*K x=j := by
    change 2*d*((w firstOrder*v x-w x*v firstOrder)/delta x)=j
    rw [← mul_div_assoc]
    apply (div_eq_iff hd).mpr
    change 2*d*(w firstOrder*v x-w x*v firstOrder)=j*(w firstOrder-w x)
    unfold firstOrder w v d j
    ring
  refine ⟨keq,?_,?_,?_⟩
  · change A*(K x*(v x-v firstOrder)/delta x)=_
    rw [← mul_div_assoc]
    apply (div_eq_iff hd).mpr
    have z : A*K x=d*j := by unfold A; linear_combination d*keq
    rw [← mul_assoc,z]
    change d*j*(v x-v firstOrder)=6*j*(2*x-1)*(w firstOrder-w x)
    unfold firstOrder w v d j
    ring
  · change (x-2)*d=3*(w x/K x)
    rw [← mul_div_assoc]
    apply (eq_div_iff hk).mpr
    unfold w v
    dsimp only [j] at keq
    linear_combination (x-2)/2*keq
  · change d=8*j*(w firstOrder/K x)
    rw [← mul_div_assoc]
    apply (eq_div_iff hk).mpr
    unfold firstOrder w v
    linear_combination keq/2

/-- The univariate eliminant vanishes at the calibrated radical zero.
All inequalities required to clear denominators come from the initial interval. -/
theorem half_eliminates {x : ℝ} (hx : x ∈ Set.Icc left right) (zero : residual x=0) :
    eliminant (scalar ℝ) x=0 := by
  let d := 4*(x*x)-10*x+3
  let j := x*(x-1)
  let A := 2*(d*d)
  have C := controls hx
  obtain ⟨ke,ge,me,te⟩ := scale_identities C
  have sq := Real.sq_sqrt (show 0 ≤ (gap x)^2+4*K x by
    linarith [sq_nonneg (gap x),C.kPos])
  have nq : (n x)^2=gap x*n x+K x := by
    change ((gap x+Real.sqrt ((gap x)^2+4*K x))/2)^2=
      gap x*((gap x+Real.sqrt ((gap x)^2+4*K x))/2)+K x
    linear_combination sq/4
  have nu : (A*n x)^2=6*j*(2*x-1)*(A*n x)+A*(j*d) := by
    have k : A*K x=j*d := by unfold A; linear_combination d*ke
    linear_combination A^2*nq + A*n x*ge + A*k
  simp only [eliminant,scalar,Nat.cast_ofNat,Nat.cast_one]
  apply outer_zero nu
  change middle (scalar ℝ) x ((x-2)*d) d (8*j) A (A*n x)=0
  change (x-2)*d=3*m x at me
  change d=8*j*t x at te
  have mid := middle_zero C zero (8*j) A
  rw [← te] at mid
  rw [me]
  exact mid

/-- Only c=1/2 and the half-section equation enter this proof. -/
theorem half_root_algebraic {x : ℝ} (hx : x ∈ Set.Icc left right) (zero : residual x=0) :
    IsAlgebraic ℚ x := HalfNorm.algebraic (half_eliminates hx zero)

theorem Calibrated.algebraic_root {e : CircuitPair} (h : Calibrated e) :
    IsAlgebraic ℚ e.U.a := half_root_algebraic h.band h.zero

end
end ChemProofs.CPERecovery.Octic

namespace ChemProofs.CPERecovery.Calibration

/-- Both rounded data and the two physical fits use this very algebraic zero. -/
theorem algebraic_table :
    ∃ e : Octic.CircuitPair, Octic.Calibrated e ∧ IsAlgebraic ℚ e.U.a ∧ Table e ∧
      TwoFits 8 e nominalD := by
  obtain ⟨e,_,h,t,w,_⟩ := common_witness
  exact ⟨e,h,h.algebraic_root,t,w⟩

end ChemProofs.CPERecovery.Calibration
