module

public import ChemProofs.CPEHalfAlgebraicity
public import ChemProofs.CPEQuantifiedPoles
public import ChemProofs.CPEPolynomialDetails
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree

/-! Quantified auxiliary claims in the calculations of §§3–5 and Appendices A and C. -/
@[expose] public section
namespace ChemProofs.CPERecovery
open Polynomial Global
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 800000

namespace Octic.Observation

theorem numerator_degree {A B : Branch} {p q : ℝ} (l : Layout A B p q)
    (a : 0<A.b) (b : 0<B.b) :
    l.quadratic.natDegree=2 ∧ l.quadratic.coeff 2=A.b+B.b := by
  have eq : l.quadratic = C (A.b+B.b)*X^2+
      C (A.b*(l.extraB-q)+B.b*(l.extraA-p))*X + C (-A.b*q*l.extraB-B.b*p*l.extraA) := by
    simp only [Layout.quadratic,lin,map_add,map_sub,map_neg,map_mul]
    ring
  have coeff : l.quadratic.coeff 2=A.b+B.b := by
    rw [eq]
    simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  have low : 2 ≤ l.quadratic.natDegree := by
    by_contra! bad
    exact (add_pos a b).ne' (coeff.symm.trans (coeff_eq_zero_of_natDegree_lt bad))
  exact ⟨le_antisymm (by rw [eq]; compute_degree!) low,coeff⟩

namespace Own
open Collision

/-- The short-root estimates, with the intermediate strict inequalities in Appendix A. -/
theorem short_estimates {b q s z : ℝ} (hb : 0<b ∧ b<1) (hz : 0<z) (zs : z<s)
    (f : Compatible b q s z) :
    q=w b/(s*z) ∧ v b≤1/8 ∧ w b<1/12 ∧
      (s*z)^2<w b*(s+z) ∧ w b*(s+z)<2*w b*s ∧ z^3<2*w b ∧ 2*w b<1/6 ∧ z<2/3 := by
  have hs := hz.trans zs
  have vb : 0<v b := div_pos (mul_pos hb.1 (sub_pos.mpr hb.2)) two_pos
  have wb : 0<w b := div_pos (mul_pos (by linarith [hb.2]) vb) (by norm_num)
  have vbmax : v b≤1/8 := by unfold v; nlinarith only [sq_nonneg (2*b-1)]
  have wbmax : w b<1/12 := by unfold w; nlinarith only [mul_pos hb.1 vb,vbmax]
  have eq : (s*z)^2+v b*(s*z)=w b*(s+z) := by rw [f.1,f.2]; ring
  have left : (s*z)^2<w b*(s+z) := by linarith only [eq,mul_pos vb (mul_pos hs hz)]
  have right : w b*(s+z)<2*w b*s := by linarith only [mul_pos wb (sub_pos.mpr zs)]
  have cube : z^3<2*w b := by
    apply lt_of_mul_lt_mul_left _ hs.le
    nlinarith only [left,right,mul_pos (mul_pos hs (sub_pos.mpr zs)) (sq_pos_of_pos hz)]
  refine ⟨(eq_div_iff (mul_pos hs hz).ne').mpr (by rw [f.2]; ring),
    vbmax,wbmax,left,right,cube,by linarith only [wbmax],?_⟩
  by_contra! large
  have zsq : (2/3:ℝ)^2≤z^2 := by nlinarith [hz]
  nlinarith only [mul_le_mul large zsq (sq_nonneg _) hz.le,cube,wbmax]

theorem positive_J {a d : ℝ} (ha : 0<a ∧ a<1) (hd : d<1) (hz : 0<Z a d) : 0<J a d := by
  have den := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) ha.1) (sub_pos.mpr ha.2)
  have e := (lt_div_iff₀ den).mp hz
  rw [zero_mul] at e
  exact pos_of_mul_pos_right e (by linarith)

end Own
end Octic.Observation

namespace Nyquist
open Calibration

/-- Expose the single sample delay in the normalized branch transfer. -/
theorem one_step_delay (A : Branch) {z : ℂ} (nz : z≠0) :
    part A z = z⁻¹*((A.b:ℂ)/(den A z/z^3)) ∧ (point Real.pi)⁻¹ = -1 := by
  refine ⟨?_,by rw [points.2.1]; norm_num⟩
  rw [part,div_div_eq_mul_div,← mul_div_assoc]
  congr 1
  field_simp
  <;> ring

theorem negative_at_pi {e : Octic.CircuitPair} (h : Octic.Calibrated e) :
    e.A.val (-1)<0 ∧ e.V.val (-1)<0 ∧ e.U.val (-1)<0 ∧ e.B.val (-1)<0 ∧ nominalD.val (-1)<0 := by
  obtain ⟨a,v,u,b,d⟩ := rows h
  exact ⟨(bound _ a.safe).2,(bound _ v.safe).2,(bound _ u.safe).2,(bound _ b.safe).2,(bound _ d.safe).2⟩

end Nyquist

namespace Branch

def pairPolynomial (s t x : ℝ) := s*x^3+(3*t-3*s)*x^2+(2*s-3*t)*x+6*t^2

theorem pair_endpoints (s : ℝ) {t : ℝ} (ht : 0<t) :
    pairPolynomial s t 0=6*t^2 ∧ pairPolynomial s t 1=6*t^2 ∧ 0<6*t^2 ∧
    (s=0 → 3*t≠0 ∧ ∀ x, pairPolynomial s t x=3*t*x^2-3*t*x+6*t^2) := by
  refine ⟨by unfold pairPolynomial; ring,by unfold pairPolynomial; ring,by positivity,?_⟩
  rintro rfl
  exact ⟨by positivity,fun x => by unfold pairPolynomial; ring⟩

/-- The exponent-polynomial argument quantifies over *all* roots even if
the shift or physical realizability of a candidate has not yet been tested. -/
theorem pair_root_bound {s t x y z : ℝ} (ht : 0<t)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (a : pairPolynomial s t x=0) (b : pairPolynomial s t y=0) (c : pairPolynomial s t z=0) :
    x=y ∨ x=z ∨ y=z := by
  by_contra! h
  obtain ⟨xy,xz,yz⟩ := h
  unfold pairPolynomial at a b c
  have f := cubic_factor xy xz yz a b c
  rcases le_or_gt 0 s with hs|hs
  · have sg := mul_nonneg hs (mul_nonneg (mul_nonneg hx.1.le hy.1.le) hz.1.le)
    nlinarith only [f 0,sg,sq_pos_of_pos ht]
  · have sg := mul_neg_of_neg_of_pos hs (mul_pos
      (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) (sub_pos.mpr hz.2))
    nlinarith only [f 1,sg,sq_pos_of_pos ht]

end Branch

namespace Global

/-- Leading terms at an extremal negative pole. For a simple occurrence
the sign depends on which end is selected. At order two every double
occurrence is negative and simple occurrences contribute zero. -/
theorem extremal_term {A : Branch} {p r s : ℝ} (hp : 0<p) (hr : 0<r) (wa : 0<A.b)
    (fa : ∀ z, A.val z=(z-p)*(z+r)*(z+s)) :
    let atR := evalRingHom (-r)
    let u := A.b/((-r-p)*(s-r))
    (s≠r → At atR (emb (lin (-r))*term A) u ∧
      At atR (emb (lin (-r))^2*term A) 0) ∧
    (r<s → u<0) ∧ (s<r → 0<u) ∧
    (s=r → At atR (emb (lin (-r))^2*term A) (A.b/(-r-p)) ∧ A.b/(-r-p)<0) := by
  have rp : -r-p<0 := by linarith
  have fac := RealPair.as_poly _ fa
  have lc (a : ℝ) : emb (lin a)≠0 := lin_nz a
  dsimp only
  refine ⟨?_,fun h => div_neg_of_pos_of_neg wa (mul_neg_of_neg_of_pos rp (sub_pos.mpr h)),
    fun h => div_pos wa (mul_pos_of_neg_of_neg rp (sub_neg.mpr h)),?_⟩
  · intro ne
    have reg : (evalRingHom (-r)) (lin p*lin (-s))≠0 := by
      simp only [coe_evalRingHom,eval_mul,lin,eval_sub,eval_X,eval_C]
      exact mul_ne_zero rp.ne (sub_ne_zero.mpr (fun h => ne (by linarith)))
    constructor
    · refine ⟨C A.b,lin p*lin (-s),reg,?_,?_⟩
      · rw [term,fac,map_mul,map_mul,map_mul]
        rw [← mul_div_assoc]
        apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (lc p) (lc (-r))) (lc (-s)))
          (mul_ne_zero (lc p) (lc (-s)))).mpr
        ring
      · simp [lin,show -r+s=s-r by ring]
    · refine ⟨lin (-r)*C A.b,lin p*lin (-s),reg,?_,?_⟩
      · rw [term,fac,map_mul,map_mul,map_mul,map_mul]
        rw [← mul_div_assoc]
        apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (lc p) (lc (-r))) (lc (-s)))
          (mul_ne_zero (lc p) (lc (-s)))).mpr
        ring
      · simp [lin]
  · intro eq; subst s
    refine ⟨⟨C A.b,lin p,by simpa [lin] using rp.ne,?_,by simp [lin]⟩,div_neg_of_pos_of_neg wa rp⟩
    rw [term,fac,map_mul,map_mul]
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (lc p) (lc (-r))) (lc (-r))) (lc p)).mpr
    ring

end Global

end
end ChemProofs.CPERecovery
