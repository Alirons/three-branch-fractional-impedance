module

public import ChemProofs.CPEReciprocalCalculus
public import ChemProofs.CPEPairMultiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The secants in Sections 3–4, the quantitative inequality of
    Appendix C.1 and the monic-denominator version of Appendix C.2. -/
@[expose] public section
namespace ChemProofs.CPERecovery
noncomputable section
namespace Collision.DoubleCancellation

/-- The two individual slope computations do not require the impossible triple. -/
theorem moving_negative {q j k l : ℝ} (hq : 0<q) (hj : 0<j) (hk : 0<k) (kl : k<l)
    (u : admissiblePoles q j l) (v : admissiblePoles q j k) :
    let x := 1/j+1/l-1/q
    let y := 1/j+1/k-1/q
    x<y ∧ slope x y=1/(q*j) ∧ 0<1/(q*j) := by
  have a := point_of_poles hq hj (hk.trans kl) u
  have b := point_of_poles hq hj hk v
  have lt : 1/j+1/l-1/q<1/j+1/k-1/q := by linarith [one_div_lt_one_div_of_lt hk kl]
  refine ⟨lt,?_,by positivity⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr lt.ne')
  rw [← chord a b]
  field_simp
  <;> ring

theorem moving_positive {p q j k : ℝ} (hq : 0<q) (qp : q<p) (hj : 0<j) (hk : 0<k)
    (u : admissiblePoles q j k) (v : admissiblePoles p j k) :
    let x := 1/j+1/k-1/q
    let y := 1/j+1/k-1/p
    x<y ∧ slope x y= -1/(j*k) ∧ -1/(j*k)<0 := by
  have a := point_of_poles hq hj hk u
  have b := point_of_poles (hq.trans qp) hj hk v
  have lt : 1/j+1/k-1/q<1/j+1/k-1/p := by linarith [one_div_lt_one_div_of_lt hq qp]
  refine ⟨lt,?_,div_neg_of_neg_of_pos (by norm_num) (mul_pos hj hk)⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr lt.ne')
  rw [← chord a b]
  field_simp
  <;> ring

theorem second_formula (x y z : ℝ) :
    second x y z=(9/4)/((x-3/2)*(y-3/2)*(z-3/2))+18/((3-x)*(3-y)*(3-z)) := by
  simp only [second,low,high,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Bound for arbitrary adjacent increments. Only the U point needs the
    ordinate PNM. The other arguments may be repeated. -/
theorem increment_bound {P N M x y z w : ℝ}
    (hp : 0<P) (mn : M<N) (half : P/2<M) (u : Point x (P*N*M))
    (hy : y ∈ domain) (hz : z ∈ domain) (hw : w ∈ domain)
    (yx : y<x) (wz : w<z) :
    slope x z-slope y w=(x-y)*second y w x+(z-w)*second w x z ∧
    P*((x-y)+(z-w))<slope x z-slope y w := by
  have bound {a b : ℝ} (ha : a ∈ domain) (hb : b ∈ domain) : P<second x a b := by
    by_cases small : P≤18
    · exact small.trans_lt (second_gt_eighteen u (curve_point ha) (curve_point hb))
    · have big : 3/2<M := by linarith
      have prod : 9/4<N*M := by
        nlinarith only [mul_pos (show 0<M by linarith) (sub_pos.mpr mn),
          mul_pos (sub_pos.mpr big) (show 0<M+3/2 by linarith)]
      nlinarith only [second_gt_value u (curve_point ha) (curve_point hb),mul_pos hp (sub_pos.mpr prod)]
  have id : slope x z-slope y w=(x-y)*second y w x+(z-w)*second w x z := by
    linear_combination step (y:=w) (curve_point hy) u + step (y:=x) (curve_point hw) (curve_point hz)
  have a : P<second y w x := by
    rw [show second y w x=second x y w by unfold second; ring]
    exact bound hy hw
  have b : P<second w x z := by
    rw [show second w x z=second x w z by unfold second; ring]
    exact bound hw hz
  exact ⟨id,by nlinarith only [id,mul_pos (sub_pos.mpr yx) (sub_pos.mpr a),
    mul_pos (sub_pos.mpr wz) (sub_pos.mpr b)]⟩

theorem reversed_bound {P Q N M T : ℝ} (hp : 0<P) (pq : P<Q) (mn : M<N) (nt : N<T)
    (u : Point (N+M-P) (P*N*M)) (v : Point (N+M-Q) (Q*N*M))
    (a : Point (N+T-P) (P*N*T)) (b : Point (M+T-Q) (Q*M*T)) :
    P*(2*(Q-P)+(N-M))<P*N-Q*M := by
  have sa : slope (N+M-P) (N+T-P)=P*N := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show N+T-P≠N+M-P by linarith))
    linear_combination -(chord u a)
  have sb : slope (N+M-Q) (M+T-Q)=Q*M := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show M+T-Q≠N+M-Q by linarith))
    linear_combination -(chord v b)
  have half : P/2<M := by linarith only [u.lo,a.hi,nt]
  have h := (increment_bound (y:=N+M-Q) (z:=N+T-P) (w:=M+T-Q) hp mn half u
    ⟨v.lo,v.hi⟩ ⟨a.lo,a.hi⟩ ⟨b.lo,b.hi⟩ (by linarith) (by linarith)).2
  rw [sa,sb] at h
  linarith only [h]

end Collision.DoubleCancellation

namespace Branch
theorem fixed_denominators {A B D : Branch} {p n : ℝ} (hp : 0<p) (hn : 0<n)
    (ha : A.val p=0 ∧ A.val (-n)=0) (hb : B.val p=0 ∧ B.val (-n)=0)
    (hd : D.val p=0 ∧ D.val (-n)=0) : A.P=B.P ∨ A.P=D.P ∨ B.P=D.P := by
  have eq {U V : Branch} (u : U.val p=0) (v : V.val p=0) (e : U.a=V.a) : U.P=V.P := by
    have sh : (U.h-V.h)*p^2=0 := by
      unfold val Branch.e Branch.w Branch.v at u v
      rw [e] at u
      linear_combination u-v
    have he := sub_eq_zero.mp ((mul_eq_zero.mp sh).resolve_right (pow_ne_zero 2 hp.ne'))
    rw [Branch.P,Branch.P,e,he]
  rcases pair_at_most_two hp hn ha hb hd with e|e|e
  · exact Or.inl (eq ha.1 hb.1 e)
  · exact Or.inr (Or.inl (eq ha.1 hd.1 e))
  · exact Or.inr (Or.inr (eq hb.1 hd.1 e))
end Branch
end
end ChemProofs.CPERecovery
