module

public import ChemProofs.CPESharedPoleMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The two limits B and R_* used for coincident resistive poles. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Global.SharedPole
open Filter Topology
noncomputable section
variable {p m : ℝ}

def basic (x y z : ℝ) := 1/((z+x)*(z+y))
def G (I : RealPair p p) (z : ℝ) :=
  I.A.branch.b * basic I.A.x I.A.y z + I.B.branch.b * basic I.B.x I.B.y z

theorem g_eq (I : RealPair p p) {z : ℝ} (hz : z ≠ p) :
    G I z=(z-p)*(I.A.branch.b/I.A.branch.val z + I.B.branch.b/I.B.branch.val z) := by
  rw [G,I.A.factor,I.B.factor]
  have nz := sub_ne_zero.mpr hz
  simp only [basic,div_eq_mul_inv,mul_inv_rev]
  field_simp
  <;> ring

theorem at_infinity (I : RealPair p p) :
    Tendsto (fun z => z^2*G I z) atTop (𝓝 (I.A.branch.b+I.B.branch.b)) := by
  have unit (x y : ℝ) : Tendsto (fun z => z^2*basic x y z) atTop (𝓝 1) := by
    have t (a : ℝ) : Tendsto (fun z : ℝ => 1+a*z⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero,add_zero] using
        ((show Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul a).const_add 1
    have prod := (t x).mul (t y)
    rw [one_mul] at prod
    have inv := prod.inv₀ one_ne_zero
    rw [inv_one] at inv
    apply inv.congr'
    filter_upwards [eventually_gt_atTop 0] with z hz
    change ((1+x*z⁻¹)*(1+y*z⁻¹))⁻¹ = z^2*basic x y z
    rw [show 1+x*z⁻¹=(z+x)/z by field_simp,
        show 1+y*z⁻¹=(z+y)/z by field_simp]
    simp only [basic,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have t (A : Split p) := (unit A.x A.y).const_mul A.branch.b
  have eq := (t I.A).add (t I.B)
  simp only [mul_one] at eq
  apply eq.congr'
  filter_upwards with z
  dsimp only [G]
  ring

private theorem quotient (m x : ℝ) :
    Tendsto (fun z : ℝ => (z+m)/(z+x)) (𝓝[≠] (-m)) (𝓝 (if x=m then 1 else 0)) := by
  by_cases eq : x=m
  · subst x
    rw [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (div_self (show z+m≠0 from fun h => hz (eq_neg_of_add_eq_zero_left h))).symm
  · rw [if_neg eq]
    have nz : -m+x ≠ 0 := by intro h; apply eq; linarith
    have c : ContinuousAt (fun z : ℝ => (z+m)/(z+x)) (-m) := by fun_prop (disch:=assumption)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s:={-m}ᶜ))
    simpa only [neg_add_cancel,zero_div] using t

private theorem simple (m x y : ℝ) (ne : y≠m) :
    Tendsto (fun z => (z+m)*basic x y z) (𝓝[≠] (-m))
      (𝓝 ((if x=m then 1 else 0)/(y-m))) := by
  have t : Tendsto (fun z : ℝ => z+y) (𝓝[≠] (-m)) (𝓝 (y-m)) := by
    rw [show y-m= -m+y by ring]
    exact (continuousAt_id.add continuousAt_const).continuousWithinAt
  apply ((quotient m x).div t (sub_ne_zero.mpr ne)).congr'
  filter_upwards with z
  simp only [Pi.div_apply,basic,div_eq_mul_inv,mul_inv_rev]
  ring

theorem unit_limit (S : Split p) (d : Bool) (v : d=false → ¬(S.x=m ∧ S.y=m)) :
    Tendsto (fun z => (z+m)^(if d then 2 else 1 : ℕ) * basic S.x S.y z) (𝓝[≠] (-m))
      (𝓝 (score p m d S.branch.P)) := by
  rw [score_spec S d v]
  cases d
  · simp only [Bool.false_eq_true,↓reduceIte,pow_one]
    by_cases y : S.y=m
    · have x : S.x≠m := fun h => v rfl ⟨h,y⟩
      simpa only [mark,x,y,if_pos,if_neg,Bool.false_eq_true,basic,mul_comm,↓reduceIte]
        using simple m S.y S.x x
    · by_cases x : S.x=m <;> simpa [mark,x,y] using simple m S.x S.y y
  · have t := (quotient m S.x).mul (quotient m S.y)
    have eq : (if S.x=m then (1:ℝ) else 0)*(if S.y=m then 1 else 0)=mark m true S.x S.y := by
      by_cases x : S.x=m <;> by_cases y : S.y=m <;> simp [x,y,mark]
    rw [eq] at t
    apply t.congr'
    filter_upwards with z
    simp [basic,div_eq_mul_inv]
    <;> ring

theorem nearest (I : RealPair p p) (d : Bool)
    (va : d=false → ¬(I.A.x=m ∧ I.A.y=m)) (vb : d=false → ¬(I.B.x=m ∧ I.B.y=m))
    (ma : m≤I.A.x ∧ m≤I.A.y) (mb : m≤I.B.x ∧ m≤I.B.y)
    (hit : if d then (I.A.x=m ∧ I.A.y=m) ∨ (I.B.x=m ∧ I.B.y=m)
           else I.A.Has m ∨ I.B.Has m) :
    0<moment m d I ∧ Tendsto (fun z => (z+m)^(if d then 2 else 1 : ℕ)*G I z)
      (𝓝[≠] (-m)) (𝓝 (moment m d I)) := by
  constructor
  · rw [moment,score_spec I.A d va,score_spec I.B d vb]
    have left := mul_nonneg I.A.weight.le (mark_nonneg d ma.1 ma.2)
    have right := mul_nonneg I.B.weight.le (mark_nonneg d mb.1 mb.2)
    cases d
    · change I.A.Has m ∨ I.B.Has m at hit
      rcases hit with a|b
      · exact add_pos_of_pos_of_nonneg (mul_pos I.A.weight (mark_simple_pos _ ma.1 ma.2 a)) right
      · exact add_pos_of_nonneg_of_pos left (mul_pos I.B.weight (mark_simple_pos _ mb.1 mb.2 b))
    · change (I.A.x=m ∧ I.A.y=m) ∨ (I.B.x=m ∧ I.B.y=m) at hit
      rcases hit with ⟨x,y⟩|⟨x,y⟩
      · exact add_pos_of_pos_of_nonneg (mul_pos I.A.weight (by simp [mark,x,y])) right
      · exact add_pos_of_nonneg_of_pos left (mul_pos I.B.weight (by simp [mark,x,y]))
  · apply (((unit_limit I.A d va).const_mul I.A.branch.b).add
      ((unit_limit I.B d vb).const_mul I.B.branch.b)).congr'
    filter_upwards with z
    dsimp only [G]
    ring

end
end ChemProofs.CPERecovery.Global.SharedPole
