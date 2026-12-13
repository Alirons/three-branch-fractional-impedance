module

public import ChemProofs.CPEArcLimits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The secant comparison of Appendix A and the polynomial G of Appendix B. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision
noncomputable section

theorem Z_secants {a d e : ℝ} (ha : 0<a ∧ a<1) (de : d<e) (he : e<1)
    (small : Z a e<2/3) :
    Z a 1=(2-a)/(3*(1-a)) ∧ 2/3<Z a 1 ∧
    0<(Z a 1-Z a e)/(1-e) ∧ (Z a 1-Z a e)/(1-e)<(Z a e-Z a d)/(e-d) := by
  have den := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) ha.1) (sub_pos.mpr ha.2)
  have atOne : Z a 1=(2-a)/(3*(1-a)) := by
    unfold Z J
    field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne']
    ring
  have gt : 2/3<Z a 1 := by
    rw [atOne,lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ha.2))]
    linarith [ha.1]
  refine ⟨atOne,gt,div_pos (sub_pos.mpr (small.trans gt)) (sub_pos.mpr he),?_⟩
  apply (div_lt_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr de)).mpr
  have id : (Z a e-Z a d)*(1-e)-(Z a 1-Z a e)*(e-d)=
      (e-d)*(1-e)*(1-d)*(4-a-d-e)/(3*a*(1-a)) := by unfold Z J; ring
  apply sub_pos.mp
  rw [id]
  exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr de) (sub_pos.mpr he))
    (sub_pos.mpr (de.trans he))) (by linarith [ha.2])) den

def orderPolynomial (T P u : ℝ) := u*(1-u)*((2-u)*T-3*P)-6*P^2

theorem eliminate_pole {a r n m : ℝ} (h : Compatible a r n m) :
    orderPolynomial (n+m) (n*m) a=0 := by
  have id : w a*(n+m)=n*m*(v a+n*m) := by rw [h.1,h.2]; ring
  unfold w v at id
  unfold orderPolynomial
  linear_combination 6*id

theorem divide_order {T P x : ℝ} (hs : 0<T) (hp : 0<P) (hx : 0<x) (hx' : x<1)
    (root : orderPolynomial T P x=0) :
    let l := 3-3*P/T-x
    let e := 6*P^2/(T*x)
    (∀ u, orderPolynomial T P u=T*(u-x)*(u^2-l*u+e)) ∧
      orderPolynomial T P 1= -6*P^2 ∧ 1-l+e<0 ∧
      0<l^2-4*e ∧ (l-Real.sqrt (l^2-4*e))/2<1 ∧ 1<(l+Real.sqrt (l^2-4*e))/2 := by
  let l := 3-3*P/T-x
  let e := 6*P^2/(T*x)
  have fac (u : ℝ) : orderPolynomial T P u=T*(u-x)*(u^2-l*u+e) := by
    have eq : (u-x)*(T*x)*(u^2-l*u+e)=x*orderPolynomial T P u-u*orderPolynomial T P x := by
      dsimp [l,e,orderPolynomial]
      field_simp
      ring
    rw [root] at eq
    apply mul_left_cancel₀ hx.ne'
    linear_combination -eq
  have atOne : orderPolynomial T P 1= -6*P^2 := by unfold orderPolynomial; ring
  have sign : T*(1-x)*(1-l+e)<0 := by
    have h : orderPolynomial T P 1<0 := by rw [atOne]; nlinarith only [sq_pos_of_pos hp]
    simpa only [fac 1,one_pow,mul_one] using h
  have neg := neg_of_mul_neg_right sign (mul_pos hs (sub_pos.mpr hx')).le
  have lt : (l-2)^2<l^2-4*e := by linarith
  have hd := lt_of_le_of_lt (sq_nonneg (l-2)) lt
  have sq := Real.sq_sqrt hd.le
  have nn := Real.sqrt_nonneg (l^2-4*e)
  have a : l-2<Real.sqrt (l^2-4*e) := by nlinarith
  have b : 2-l<Real.sqrt (l^2-4*e) := by nlinarith
  exact ⟨fac,atOne,neg,hd,by linarith,by linarith⟩

theorem order_derivative (T P x : ℝ) :
    HasDerivAt (orderPolynomial T P) (T*(2-6*x+3*x^2)-3*P*(1-2*x)) x := by
  have t : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
  convert ((t.mul (t.const_sub 1)).mul (((t.const_sub 2).mul_const T).sub_const (3*P))).sub_const
    (6*P^2) using 1
  · rfl
  simp only [Pi.mul_apply]
  ring

theorem descending_order {g x T P : ℝ} (gx : g<x) (x1 : x<1)
    (tpos : 0<T) (ppos : 0<P) (fg : orderPolynomial T P g=0) (fx : orderPolynomial T P x=0) :
    deriv (orderPolynomial T P) x<0 := by
  rw [(order_derivative T P x).deriv]
  let A := 3*P-3*T
  let B := 2*T-3*P
  have relation : T*(x^2+x*g+g^2)+A*(x+g)+B=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr gx.ne')
    rw [mul_zero]
    dsimp [A,B]
    unfold orderPolynomial at fx fg
    linear_combination fx-fg
  have factor (z : ℝ) : orderPolynomial T P z=(z-x)*(z-g)*(T*z+T*(x+g)+A) := by
    unfold orderPolynomial at fx ⊢
    dsimp [A,B] at relation ⊢
    linear_combination fx+(z-x)*relation
  have atOne : (1-x)*(1-g)*(T*1+T*(x+g)+A)<0 := by
    rw [← factor]
    simp only [orderPolynomial,sub_self,mul_zero,zero_mul,zero_sub,neg_lt_zero]
    positivity
  have v1 := neg_of_mul_neg_right atOne (mul_pos (sub_pos.mpr x1) (sub_pos.mpr (gx.trans x1))).le
  have vx : T*x+T*(x+g)+A<0 := by linarith [mul_pos tpos (sub_pos.mpr x1)]
  have eqn : T*(2-6*x+3*x^2)-3*P*(1-2*x)=(x-g)*(T*x+T*(x+g)+A) := by
    dsimp [A,B] at relation ⊢
    linear_combination relation
  rw [eqn]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr gx) vx

end
end ChemProofs.CPERecovery.Octic.Observation.Own
