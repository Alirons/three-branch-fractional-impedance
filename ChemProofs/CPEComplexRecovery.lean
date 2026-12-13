module

public import ChemProofs.CPEPoleLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Recovery from the value after multiplication by a real quadratic, §§3 and 5. -/
@[expose] public section
namespace ChemProofs.CPERecovery.PoleLimits
open Global Complex
noncomputable section

theorem incidence_cubic (R : Row) :
    let k := R.key.1
    let l := R.key.2
    let f := fun a : ℝ => k*a^3+(3*l-3*k)*a^2+(2*k-3*l)*a-6*l^2
    k*R.branch.w=l*(R.branch.v+l) ∧ R.root=(R.branch.v+l)/k ∧
      f R.branch.a=0 ∧ f 1<0 ∧ 0<k := by
  dsimp only
  obtain ⟨v,w⟩ := R.coefficients
  have id : R.key.1*R.branch.w=R.key.2*(R.branch.v+R.key.2) := by rw [v,w]; ring
  refine ⟨id,(eq_div_iff R.key_pos.1.ne').mpr (by rw [v]; ring),?_,?_,R.key_pos.1⟩
  · unfold Branch.w Branch.v at id
    linear_combination 6*id
  · nlinarith only [sq_pos_of_pos R.key_pos.2]

variable {z : ℂ} {p s a b : ℝ}

private theorem sep (im : z.im≠0) (r : ℝ) : z-r≠0 :=
  sub_ne_zero.mpr fun h => im (by rw [h]; rfl)

/-- Either nonreal zero suffices in the degree-eight argument. -/
theorem one_incident (im : z.im≠0) (ha : 0<a)
    (eq : (a:ℂ)/(z-p)=(b:ℂ)/(z-s)) : a=b ∧ p=s := by
  have e := (div_eq_div_iff (sep im p) (sep im s)).mp eq
  have hi := congrArg Complex.im e
  have hr := congrArg Complex.re e
  simp only [mul_re,mul_im,ofReal_im,ofReal_re,sub_im,sub_re,sub_zero,zero_mul,add_zero] at hi hr
  have ab : a=b := mul_right_cancel₀ im hi
  rw [← ab] at hr
  exact ⟨ab,by linarith only [mul_left_cancel₀ ha.ne' hr]⟩

/-- The two complex directions cannot be real multiples. -/
theorem nonreal_ratio (im : z.im≠0) (ps : p≠s) :
    ((1/(z-p))/(1/(z-s))).im ≠ 0 := by
  rw [one_div,one_div,inv_div_inv,div_im,← sub_div]
  apply div_ne_zero _ (normSq_pos.mpr (sep im p)).ne'
  simp only [sub_im,ofReal_im,sub_zero,sub_re,ofReal_re]
  convert mul_ne_zero im (sub_ne_zero.mpr ps.symm) using 1
  ring

theorem pure_pair (B : Branch) (pure : B.h=0) {r : ℝ} (pos : 0<r) (root : B.val r=0) :
    let z := TwoRate.point (TwoRate.key B r)
    0<z.im ∧ Nyquist.den B z=0 ∧ Nyquist.den B (star z)=0 ∧ z≠star z := by
  have key := TwoRate.pure_key B pure pos root
  let z := TwoRate.point (TwoRate.key B r)
  have hi : 0<z.im := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr key)) two_pos
  have eq : Nyquist.den B z=0 := by
    rw [← Nyquist.polynomial]
    exact (TwoRate.complex_key _ key B root).mpr rfl
  refine ⟨hi,eq,?_,?_⟩
  · have c := congrArg (star : ℂ → ℂ) eq
    simpa [Nyquist.den] using c
  · change z≠star z
    intro e
    have f := congrArg Complex.im e
    simp at f
    linarith

end
end ChemProofs.CPERecovery.PoleLimits
