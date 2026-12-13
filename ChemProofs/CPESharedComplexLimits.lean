module

public import ChemProofs.CPESharedLimits
public import ChemProofs.CPEFigureFive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Both shared-pole limits for unrestricted complex approaches to the
    pole and to infinity. The real-variable versions are also available. -/
@[expose] public section
namespace ChemProofs.CPERecovery
open Filter Topology Complex
noncomputable section

namespace Global.SharedPole
variable {p m : ℝ}

def complexBasic (x y : ℝ) (z : ℂ) := 1/((z+x)*(z+y))
def complexG (I : RealPair p p) (z : ℂ) :=
  (I.A.branch.b:ℂ)*complexBasic I.A.x I.A.y z + (I.B.branch.b:ℂ)*complexBasic I.B.x I.B.y z

theorem complex_infinity {ι : Type*} {f : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i => ‖z i‖) f atTop) (I : RealPair p p) :
    Tendsto (fun i => z i^2*complexG I (z i)) f (𝓝 ((I.A.branch.b:ℂ)+I.B.branch.b)) := by
  have inv : Tendsto (fun i => (z i)⁻¹) f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact hz.inv_tendsto_atTop
  have unit (x y : ℝ) : Tendsto (fun i => z i^2*complexBasic x y (z i)) f (𝓝 1) := by
    let a (u : ℂ) := 1/((1+x*u)*(1+y*u))
    have c : ContinuousAt a 0 := by unfold a; fun_prop (disch:=simp)
    have t := c.tendsto.comp inv
    rw [show a 0=1 by simp [a]] at t
    apply t.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
    have nz : z i≠0 := norm_pos_iff.mp hi
    change a ((z i)⁻¹) = z i^2*complexBasic x y (z i)
    unfold a complexBasic
    rw [show 1+(x:ℂ)*(z i)⁻¹=(z i+x)/z i by field_simp,
      show 1+(y:ℂ)*(z i)⁻¹=(z i+y)/z i by field_simp]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have t := ((unit I.A.x I.A.y).const_mul (I.A.branch.b:ℂ)).add
    ((unit I.B.x I.B.y).const_mul (I.B.branch.b:ℂ))
  rw [mul_one,mul_one] at t
  apply t.congr'
  filter_upwards with i
  unfold complexG
  ring

private theorem quotientC (m x : ℝ) :
    Tendsto (fun z : ℂ => (z+m)/(z+x)) (𝓝[≠] (-(m:ℂ))) (𝓝 (if x=m then 1 else 0)) := by
  by_cases eq : x=m
  · subst x
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (div_self (show z+(m:ℂ)≠0 from fun h => hz (eq_neg_of_add_eq_zero_left h))).symm
  · rw [ite_eq_right eq]
    have nz : -(m:ℂ)+x≠0 := by
      rw [← ofReal_neg,← ofReal_add,ofReal_ne_zero]
      exact fun e => eq (by linarith)
    have c : ContinuousAt (fun z : ℂ => (z+m)/(z+x)) (-(m:ℂ)) := by fun_prop (disch:=assumption)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s:={-(m:ℂ)}ᶜ))
    simpa only [neg_add_cancel,zero_div] using t

private theorem simpleC (m x y : ℝ) (ne : y≠m) :
    Tendsto (fun z : ℂ => (z+m)*complexBasic x y z) (𝓝[≠] (-(m:ℂ)))
      (𝓝 ((if x=m then 1 else 0)/((y:ℂ)-m))) := by
  have t : Tendsto (fun z : ℂ => z+y) (𝓝[≠] (-(m:ℂ))) (𝓝 ((y:ℂ)-m)) := by
    rw [show (y:ℂ)-m= -(m:ℂ)+y by ring]
    exact (continuousAt_id.add continuousAt_const).continuousWithinAt
  apply ((quotientC m x).div t (sub_ne_zero.mpr (ofReal_injective.ne ne))).congr'
  filter_upwards with z
  simp only [Pi.div_apply,complexBasic,div_eq_mul_inv,mul_inv_rev]
  ring

theorem complex_unit (S : Split p) (d : Bool) (v : d=false → ¬(S.x=m ∧ S.y=m)) :
    Tendsto (fun z : ℂ => (z+m)^(if d then 2 else 1 : ℕ) * complexBasic S.x S.y z)
      (𝓝[≠] (-(m:ℂ))) (𝓝 (score p m d S.branch.P : ℂ)) := by
  rw [score_spec S d v]
  cases d
  · simp only [Bool.false_eq_true,↓reduceIte,pow_one]
    by_cases y : S.y=m
    · have x : S.x≠m := fun h => v rfl ⟨h,y⟩
      simpa [mark,x,y,complexBasic,mul_comm] using simpleC m S.y S.x x
    · by_cases x : S.x=m <;> simpa [mark,x,y] using simpleC m S.x S.y y
  · have t := (quotientC m S.x).mul (quotientC m S.y)
    have eq : (if S.x=m then (1:ℂ) else 0)*(if S.y=m then 1 else 0)=(mark m true S.x S.y:ℂ) := by
      by_cases x : S.x=m <;> by_cases y : S.y=m <;> simp [x,y,mark]
    rw [eq] at t
    apply t.congr'
    filter_upwards with z
    simp [complexBasic,div_eq_mul_inv]
    ring

theorem complex_nearest (I : RealPair p p) (d : Bool)
    (va : d=false → ¬(I.A.x=m ∧ I.A.y=m)) (vb : d=false → ¬(I.B.x=m ∧ I.B.y=m)) :
    Tendsto (fun z : ℂ => (z+m)^(if d then 2 else 1 : ℕ)*complexG I z)
      (𝓝[≠] (-(m:ℂ))) (𝓝 (moment m d I : ℂ)) := by
  simp only [moment,ofReal_add,ofReal_mul]
  apply (((complex_unit I.A d va).const_mul (I.A.branch.b:ℂ)).add
    ((complex_unit I.B d vb).const_mul (I.B.branch.b:ℂ))).congr'
  filter_upwards with z
  dsimp only [complexG]
  ring

end Global.SharedPole

namespace Calibration
theorem caption_rounding {a : ℝ} (h : Rounds a 7728776 100000000) :
    Rounds a 77288 10000000000 := by
  norm_num [Rounds,Set.mem_Ioo,Cert.coord,Cert.scale,Cert.grid] at h ⊢
  constructor <;> linarith
end Calibration
end
end ChemProofs.CPERecovery
