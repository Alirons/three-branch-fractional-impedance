module

public import ChemProofs.CPEDoubleCancellation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exclusion in the project's original full-impedance and cancellation predicates. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation
noncomputable section

private theorem factor_coefficients {A : Branch} {p j t : ℝ}
    (fac : ∀ z, A.val z=(z-p)*(z+j)*(z+t)) :
    A.e=j+t-p ∧ A.v=p*(j+t)-j*t ∧ A.w=p*j*t := by
  have atZero := fac 0
  have atOne := fac 1
  have atNeg := fac (-1)
  unfold Branch.val at atZero atOne atNeg
  exact ⟨by linear_combination (atOne+atNeg)/2-atZero,
    by linear_combination (atNeg-atOne)/2,by linear_combination -atZero⟩

private theorem factor_slopes {A : Branch} {p j t : ℝ}
    (fac : ∀ z, A.val z=(z-p)*(z+j)*(z+t)) :
    A.slope p=(p+j)*(p+t) ∧ A.slope (-t)=(p+t)*(t-j) := by
  obtain ⟨ee,vv,_⟩ := factor_coefficients fac
  constructor <;> unfold Branch.slope <;> rw [ee,vv] <;> ring

/-- Test one candidate cubic for a GL branch with strictly positive conductance shift. -/
def PhysicalPoleTest (p n m : ℝ) : Prop :=
  let V := p*(n+m)-n*m
  let W := p*n*m
  let a := 2-3*W/V
  0<V ∧ 0<a ∧ a<1 ∧ 2*V=a*(1-a) ∧ 0<a+n+m-p

/-- Each row of the four-visible-pole test is necessary and sufficient for an actual
    GL branch. The weight is prescribed freely, including the measured positive weight. -/
theorem physical_pole_test_iff (p n m b : ℝ) : PhysicalPoleTest p n m ↔
    ∃ A : Branch, 0<A.h ∧ A.b=b ∧ ∀ z, A.val z=(z-p)*(z+n)*(z+m) := by
  let V := p*(n+m)-n*m
  let W := p*n*m
  let a := 2-3*W/V
  change (0<V ∧ 0<a ∧ a<1 ∧ 2*V=a*(1-a) ∧ 0<a+n+m-p) ↔ _
  constructor
  · rintro ⟨vpos,alo,ahi,coef,cond⟩
    let A : Branch := ⟨a,a+n+m-p,b,alo,ahi⟩
    refine ⟨A,cond,rfl,?_⟩
    intro z
    have vv : A.v=V := by change a*(1-a)/2=V; linear_combination -coef/2
    have divided := div_mul_cancel₀ (3*W) vpos.ne'
    have ww : A.w=W := by
      unfold Branch.w
      rw [vv]
      change ((2-a)/3)*V=W
      dsimp only [a]
      linear_combination divided/3
    have ee : A.e=n+m-p := by change a+n+m-p-a=n+m-p; ring
    rw [Branch.val,ee,vv,ww]
    dsimp only [V,W]
    ring
  · rintro ⟨A,conductance,_,fac⟩
    obtain ⟨ee,vv,ww⟩ := factor_coefficients fac
    change A.v=V at vv
    change A.w=W at ww
    have vpos : 0<V := vv ▸ A.coeffs.1
    have rel := A.coeffs.2.2.1
    rw [vv,ww] at rel
    have ae : a=A.a := by
      apply mul_right_cancel₀ vpos.ne'
      dsimp only [a]
      linear_combination rel-div_mul_cancel₀ (3*W) vpos.ne'
    rw [ae]
    unfold Branch.e at ee
    refine ⟨vpos,A.ha,A.ha',?_,by linarith only [ee,conductance]⟩
    unfold Branch.v at vv
    linear_combination -2*vv

private theorem cancellation_balance {A B I : Branch} {r : ℝ} (hr : r<0)
    (cancel : Cancelled A B I r) : A.b*B.slope r+B.b*A.slope r=0 := by
  obtain ⟨ha,hb,_,_,_,_,regular⟩ := cancel
  have nz (V : Branch) (hv : V.val r=0) : V.cofactor r 0≠0 := by
    intro zero
    have value := V.at_root_factor hv 0
    rw [zero,mul_zero] at value
    have nr : V.val 0≠0 := by simpa [Branch.val] using (neg_ne_zero.mpr V.w_pos.ne')
    exact nr value
  have atZero := regular 0
  rw [A.at_root_factor ha 0,B.at_root_factor hb 0] at atZero
  have eqn : A.b*B.cofactor r 0+B.b*A.cofactor r 0 =
      (0-r)*(A.b*(0+2*r+B.e)+B.b*(0+2*r+A.e)) := by
    apply mul_right_cancel₀ (mul_ne_zero (sub_pos.mpr hr).ne' (mul_ne_zero (nz A ha) (nz B hb)))
    linear_combination atZero
  unfold Branch.cofactor at eqn
  unfold Branch.slope
  linear_combination eqn

/-- Two cancelling assignments with a common pure branch cannot have the same full
    impedance. The original model predicates accept arbitrary baselines and weights.
    The other hypotheses are the observed pole layout and regularity of the pure branch. -/
theorem no_same_impedance_of_two_cancellations {p q n m t k d e : ℝ} {A B C D I : Branch}
    (hq : 0<q) (qp : q<p) (hm : 0<m) (mt : m<t) (tn : t<n) (mk : m<k) (kn : k<n)
    (weight : A.b≠0) (ip : I.val p≠0) (iq : I.val q≠0)
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t)) (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t))
    (fc : ∀ z, C.val z=(z-p)*(z+m)*(z+k)) (fd : ∀ z, D.val z=(z-q)*(z+n)*(z+k))
    (cancelT : Cancelled A B I (-t)) (cancelK : Cancelled C D I (-k)) :
    ¬ Same d A B I e C D I := by
  intro same
  have hp := hq.trans qp
  have ht := hm.trans mt
  have hk := hm.trans mk
  have hn := ht.trans tn
  have hpt := add_pos hp ht
  have hpk := add_pos hp hk
  have hqt := add_pos hq ht
  have hqk := add_pos hq hk
  have hnt := sub_pos.mpr tn
  have hkm := sub_pos.mpr mk
  have hfit := (baseline same).2
  have flip : Fits B A I D C I := by
    unfold Fits num den at hfit ⊢
    linear_combination hfit
  have zA : A.val p=0 := by rw [fa]; ring
  have zB : B.val q=0 := by rw [fb]; ring
  have zC : C.val p=0 := by rw [fc]; ring
  have zD : D.val q=0 := by rw [fd]; ring
  have pe := exclusive_residue hfit zA zC
    (by rw [fb]; exact mul_ne_zero (mul_ne_zero (sub_pos.mpr qp).ne' (add_pos hp hm).ne') hpt.ne')
    ip (by rw [fd]; exact mul_ne_zero (mul_ne_zero (sub_pos.mpr qp).ne' (add_pos hp hn).ne') hpk.ne') ip
  have qe := exclusive_residue flip zB zD
    (by rw [fa]; exact mul_ne_zero (mul_ne_zero (sub_neg.mpr qp).ne (add_pos hq hn).ne') hqt.ne')
    iq (by rw [fc]; exact mul_ne_zero (mul_ne_zero (sub_neg.mpr qp).ne (add_pos hq hm).ne') hqk.ne') iq
  have ft := cancellation_balance (neg_lt_zero.mpr ht) cancelT
  have fk := cancellation_balance (neg_lt_zero.mpr hk) cancelK
  obtain ⟨ap,at'⟩ := factor_slopes fa
  obtain ⟨bq,bt⟩ := factor_slopes fb
  obtain ⟨cp,ck⟩ := factor_slopes fc
  obtain ⟨dq,dk⟩ := factor_slopes fd
  rw [ap,cp] at pe
  rw [bq,dq] at qe
  rw [at',bt] at ft
  rw [ck,dk] at fk
  let s := A.b/((p+t)*(n-t))
  let v := C.b/((p+k)*(k-m))
  have snz : s≠0 := div_ne_zero weight (mul_pos hpt hnt).ne'
  have ax : s*((p+t)*(n-t))=A.b := div_mul_cancel₀ _ (mul_pos hpt hnt).ne'
  have cx : v*((p+k)*(k-m))=C.b := div_mul_cancel₀ _ (mul_pos hpk hkm).ne'
  have bx : s*((q+t)*(t-m))=B.b := by
    apply mul_right_cancel₀ (mul_pos hpt hnt).ne'
    linear_combination (q+t)*(t-m)*ax+ft
  have dx : v*((q+k)*(n-k))=D.b := by
    apply mul_right_cancel₀ (mul_pos hpk hkm).ne'
    linear_combination (q+k)*(n-k)*cx-fk
  apply no_two_with_equal_residues (other:=v) hq qp hm mt tn mk kn snz _ _ A B C D fa fb fc fd
  · apply mul_right_cancel₀ (mul_pos hpt hpk).ne'
    linear_combination (p+m)*(p+k)*ax-(p+n)*(p+t)*cx+pe
  · apply mul_right_cancel₀ (mul_pos hqt hqk).ne'
    linear_combination (q+n)*(q+k)*bx-(q+m)*(q+t)*dx+qe

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
