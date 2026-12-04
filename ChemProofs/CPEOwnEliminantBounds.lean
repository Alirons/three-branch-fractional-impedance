module

public import ChemProofs.CPEOcticPhysicalBox
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Polynomial degree and discriminant bounds used in the own-exponent criterion. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision Polynomial
noncomputable section

def eliminantPoly (a b : ℝ) : Polynomial ℝ :=
  let A := C (2-a)
  let B := 2-X
  let k := C (3*a*(1-a))
  let e := 3*X*(1-X)
  let j := 3*(C a+X)-2-C (a^2)-C a*X-X^2
  C (w b)*e*k*(A*k+B*e)-C (v b)*A*B*j*e*k-A^2*B^2*j^3

theorem eval_eliminant (a b d : ℝ) : (eliminantPoly a b).eval d=eliminant a b d := by
  simp [eliminantPoly,eliminant,J]

theorem eliminant_degree (a b : ℝ) (hi : a<1) :
    (eliminantPoly a b).natDegree=8 ∧ (eliminantPoly a b).coeff 8=(2-a)^2 := by
  have nz : (2-a)^2≠0 := pow_ne_zero 2 (by linarith)
  have bound : (eliminantPoly a b).natDegree≤8 := by
    dsimp only [eliminantPoly]
    compute_degree!
  have top : (eliminantPoly a b).coeff 8=(2-a)^2 := by
    dsimp only [eliminantPoly]
    compute_degree <;> norm_num <;> ring
  exact ⟨bound.antisymm (le_natDegree_of_ne_zero (top.trans_ne nz)),top⟩

theorem physical_discriminant {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) :
    1/4<Pencil.disc c x := by
  let T := Pencil.S c x
  let P := Pencil.P c x
  let L := Pencil.L c x
  let E := Pencil.E c x
  let g := Pencil.g c x
  have hm := h.low.trans h.middle
  have hn := hm.trans h.high
  have hp : 0<P := mul_pos hn hm
  have ht : 0<T := add_pos hn hm
  have hx := h.xRange.1
  obtain ⟨ac,ax,ag,ay⟩ := Pencil.forward h.deltaNeg.ne h.kPos hx ht h.discPos.le h.vPos zero
  obtain ⟨_,gx,_,_⟩ := Octic.exponent_order h.positive.1 h.positive.2 h.low h.middle h.high
    h.cRange h.xRange h.gRange h.yRange ac ax ag ay
  have gHi : g<1/2 := gx.trans (physical_box h zero).xHi
  have poly : x*(1-x)*((2-x)*T-3*P)-6*P^2=0 := by
    have vv : v x=Pencil.p c x*T-P := ax.1
    have ww : w x=Pencil.p c x*P := by change w x=_; rw [ax.2]; dsimp [P,Pencil.P]; ring
    unfold w v at ww; unfold v at vv
    linear_combination 6*T*ww-6*P*vv
  have eqOne : (1-x)*(T*x)*(1-L+E)=x*(-6*P^2)-(x*(1-x)*((2-x)*T-3*P)-6*P^2) := by
    change (1-x)*(T*x)*(1-(3-3*P/T-x)+6*P^2/(T*x))=_
    field_simp [hx.ne',ht.ne'] <;> ring
  have neg : 1-L+E<0 := by
    have product : (1-x)*(T*x)*(1-L+E)<0 := by
      rw [eqOne,poly,sub_zero]; exact mul_neg_of_pos_of_neg hx (by nlinarith only [sq_pos_of_pos hp])
    exact neg_of_mul_neg_right product (mul_pos (sub_pos.mpr h.xRange.2) (mul_pos ht hx)).le
  have sq : (Real.sqrt (Pencil.disc c x))^2=L^2-4*E := Real.sq_sqrt h.discPos.le
  have root : g^2-L*g+E=0 := by
    change ((L-Real.sqrt (Pencil.disc c x))/2)^2-L*((L-Real.sqrt (Pencil.disc c x))/2)+E=0
    linear_combination sq/4
  have gap : 1+g-L<0 := by
    have product : (1-g)*(1+g-L)<0 := by nlinarith only [root,neg]
    exact neg_of_mul_neg_right product (by linarith only [gHi])
  have distance : 1/2<Real.sqrt (Pencil.disc c x) := by
    have e : g=(L-Real.sqrt (Pencil.disc c x))/2 := rfl
    linarith only [e,gap,gHi]
  have scaled := mul_pos (sub_pos.mpr distance) (show 0<Real.sqrt (Pencil.disc c x)+1/2 by linarith only [distance])
  nlinarith only [scaled,Real.sq_sqrt h.discPos.le]

end
end ChemProofs.CPERecovery.Octic.Observation.Own

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.eliminant_degree
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.physical_discriminant
