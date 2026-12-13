module

public import ChemProofs.CPEOwnExponents
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-! Appendix A. Differential identities behind the secant proof. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
noncomputable section

theorem deriv_J (a d : ℝ) : HasDerivAt (J a) (3-a-2*d) d := by
  have t : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id' d
  have h := (((((t.const_add a).const_mul 3).sub_const 2).sub_const (a^2)).sub
    (t.const_mul a)).sub (t.pow 2)
  convert h using 1
  · rfl
  ring

theorem deriv_S {a d : ℝ} (ha : 0<a ∧ a<1) (hd : 0<d ∧ d<1) :
    HasDerivAt (S a) ((2-a)^2*((1-a)*(1-d)^2+a*d^2)/(3*d^2*(1-d)^2)) d ∧
    0<deriv (S a) d := by
  have t : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id' d
  have den := (t.const_mul 3).mul (t.const_sub 1)
  have nz : 0<3*d*(1-d) := mul_pos (mul_pos (by norm_num) hd.1) (sub_pos.mpr hd.2)
  have h : HasDerivAt (S a) ((2-a)^2*((1-a)*(1-d)^2+a*d^2)/(3*d^2*(1-d)^2)) d := by
    convert ((deriv_J a d).const_mul (2-a)).div den nz.ne' using 1
    · rfl
    simp only [J,Pi.mul_apply]
    field_simp [hd.1.ne',(sub_pos.mpr hd.2).ne']
    ring
  refine ⟨h,?_⟩
  rw [h.deriv]
  have v := sq_pos_of_pos (sub_pos.mpr hd.2)
  have u := sq_pos_of_pos hd.1
  exact div_pos (mul_pos (sq_pos_of_pos (by linarith [ha.2]))
    (add_pos (mul_pos (sub_pos.mpr ha.2) v) (mul_pos ha.1 u)))
    (mul_pos (mul_pos (by norm_num) u) v)

theorem deriv_Z (a d : ℝ) : HasDerivAt (Z a)
    ((-J a d+(2-d)*(3-a-2*d))/(3*a*(1-a))) d := by
  have t : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id' d
  convert ((t.const_sub 2).mul (deriv_J a d)).div_const (3*a*(1-a)) using 1
  · rfl
  ring

theorem curvature_Z {a d : ℝ} (ha : 0<a ∧ a<1) (hd : d<1) :
    HasDerivAt (deriv (Z a)) ((6*d+2*a-10)/(3*a*(1-a))) d ∧
    (6*d+2*a-10)/(3*a*(1-a))<0 ∧ Z a 1=(2-a)/(3*(1-a)) ∧ 2/3<Z a 1 := by
  have den := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) ha.1) (sub_pos.mpr ha.2)
  have eq : Z a 1=(2-a)/(3*(1-a)) := by
    unfold Z J
    field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne']
    ring
  refine ⟨?_,div_neg_of_neg_of_pos (by linarith [ha.2]) den,eq,?_⟩
  · rw [show deriv (Z a)=(fun x => (-J a x+(2-x)*(3-a-2*x))/(3*a*(1-a))) from
      funext fun x => (deriv_Z a x).deriv]
    have t : HasDerivAt (fun x : ℝ => x) 1 d := hasDerivAt_id' d
    convert ((deriv_J a d).neg.add ((t.const_sub 2).mul ((t.const_mul 2).const_sub (3-a)))).div_const
      (3*a*(1-a)) using 1
    ring
  · rw [eq]
    apply (div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr ha.2))).mpr
    linarith [ha.1]

end
end ChemProofs.CPERecovery.Octic.Observation.Own
