module

public import ChemProofs.CPETableRounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Evaluation of the discrete impedance, including the point at infinity
    and the complex unit circle. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Nyquist
open Polynomial Complex Model Filter Topology
noncomputable section

def den (B : Branch) (z : ℂ) := z^3 + (B.e:ℂ)*z^2 - (B.v:ℂ)*z - B.w
def part (B : Branch) (z : ℂ) := (B.b:ℂ)*z^2 / den B z
def response (d : ℝ) (A B D : Branch) (z : ℂ) :=
  (d:ℂ)+part A z + part B z + part D z
def point (Ω : ℝ) := exp ((Ω:ℂ)*I)

theorem points : point 0=1 ∧ point Real.pi=-1 ∧ point (Real.pi/2)=I := by
  simp [point,exp_pi_mul_I,exp_pi_div_two_mul_I]

theorem circle (Ω : ℝ) : ‖point Ω‖=1 := by
  simp [point,norm_exp]

theorem polynomial (B : Branch) (z : ℂ) : B.P.eval₂ ofRealHom z=den B z := by
  rw [B.polynomial_form]
  simp only [den,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,ofRealHom_eq_coe]

theorem transfer (K : Network) (s : Step) {z : ℂ}
    (a : den (K.A s) z ≠ 0) (b : den (K.B s) z ≠ 0) (c : den (K.D s) z ≠ 0) :
    (K.top s).eval₂ ofRealHom z / (K.bottom s).eval₂ ofRealHom z =
    response K.d (K.A s) (K.B s) (K.D s) z := by
  simp only [Network.top,Network.bottom,Network.properNum,CPERecovery.den,num,
    eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,ofRealHom_eq_coe,polynomial,response,part]
  field_simp
  ring

theorem dc (B : Branch) (h : 0≤B.h) :
    B.val 1=B.h+(1-B.a)*(2-B.a)*(3-B.a)/6 ∧ 0<B.val 1 := by
  have eq : B.val 1=B.h+(1-B.a)*(2-B.a)*(3-B.a)/6 := by
    unfold Branch.val Branch.e Branch.w Branch.v
    ring
  rw [eq]
  exact ⟨rfl,add_pos_of_nonneg_of_pos h
    (div_pos (mul_pos (mul_pos (sub_pos.mpr B.ha') (by linarith [B.ha']))
      (by linarith [B.ha'])) (by norm_num))⟩

def Safe (B : Branch) := |B.e|≤3/5

theorem bound (B : Branch) (h : Safe B) :
    |B.e|+|B.v|+|B.w| < 1 ∧ B.val (-1)<0 := by
  have hv : 0<B.v := div_pos (mul_pos B.ha (sub_pos.mpr B.ha')) two_pos
  have v : B.v≤1/8 := by unfold Branch.v; nlinarith only [sq_nonneg (2*B.a-1)]
  have w : B.w≤B.v := by
    unfold Branch.w
    exact mul_le_of_le_one_left hv.le (by linarith [B.ha])
  have all : |B.e|+|B.v|+|B.w|<1 := by
    rw [abs_of_pos hv,abs_of_pos B.w_pos]
    unfold Safe at h
    linarith
  refine ⟨all,?_⟩
  unfold Branch.val
  linarith [le_abs_self B.e,le_abs_self B.v,neg_le_abs B.w]

theorem regular (B : Branch) (h : Safe B) {z : ℂ} (hz : ‖z‖=1) : den B z≠0 := by
  intro zero
  have eq : z^3 = -((B.e:ℂ)*z^2)+(B.v:ℂ)*z+B.w := by
    unfold den at zero
    linear_combination zero
  have le := (norm_add_le (-((B.e:ℂ)*z^2)+(B.v:ℂ)*z) (B.w:ℂ)).trans
    (add_le_add_left (norm_add_le (-((B.e:ℂ)*z^2)) ((B.v:ℂ)*z)) _)
  rw [← eq] at le
  simp only [norm_pow,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,hz,one_pow,mul_one] at le
  exact (bound B h).1.not_ge le

theorem exchange (e : Octic.CircuitPair) (z : ℂ)
    (a : den e.A z≠0) (v : den e.V z≠0) (u : den e.U z≠0) (b : den e.B z≠0) :
    part e.A z + part e.V z = part e.U z + part e.B z := by
  have pol := TwoRate.remove_common (e.sameImpedance 1)
  unfold TwoRate.PairFits at pol
  have eq := congrArg (fun P : Polynomial ℝ => P.eval₂ ofRealHom z) pol
  simp only [eval₂_add,eval₂_mul,eval₂_C,ofRealHom_eq_coe,polynomial] at eq
  unfold part
  field_simp
  linear_combination z^2*eq

theorem at_real (B : Branch) (x : ℝ) : part B (x:ℂ)=(↑(B.b*x^2/B.val x):ℂ) := by
  simp only [part,den,Branch.val,ofReal_div,ofReal_add,ofReal_sub,ofReal_pow,ofReal_mul]

def realPart (B : Branch) :=
  B.b*(B.e+B.w)/((B.e+B.w)*(B.e+B.w)+(1+B.v)*(1+B.v))
def imagPart (B : Branch) :=
  -(B.b*(1+B.v)/((B.e+B.w)*(B.e+B.w)+(1+B.v)*(1+B.v)))

theorem at_i (B : Branch) : (part B I).re = realPart B ∧ (part B I).im = imagPart B := by
  unfold part realPart imagPart den
  rw [I_pow_three,I_sq,div_re,div_im]
  constructor <;> simp [normSq_apply] <;> ring

theorem at_zero (d : ℝ) (A B D : Branch) : response d A B D 0=d := by
  simp [response,part]

/-- The limit holds along every complex approach with divergent modulus. -/
theorem infinity {ι : Type*} {f : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i => ‖z i‖) f atTop) (d : ℝ) (A B D : Branch) :
    Tendsto (fun i => response d A B D (z i)) f (𝓝 (d:ℂ)) := by
  have inv : Tendsto (fun i => (z i)⁻¹) f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact hz.inv_tendsto_atTop
  have branch (C : Branch) : Tendsto (fun i => part C (z i)) f (𝓝 0) := by
    let g (u : ℂ) := (C.b:ℂ)*u / (1+(C.e:ℂ)*u-(C.v:ℂ)*u^2-(C.w:ℂ)*u^3)
    have cont : ContinuousAt g 0 := by unfold g; fun_prop (disch:=simp)
    have eq : g 0=0 := by simp [g]
    have t := cont.tendsto.comp inv
    rw [eq] at t
    apply t.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
    have nz : z i≠0 := norm_pos_iff.mp hi
    change g ((z i)⁻¹) = part C (z i)
    unfold g part den
    rw [← mul_div_mul_right _ _ (pow_ne_zero 3 nz)]
    congr 1 <;> field_simp <;> ring
  have c : Tendsto (fun _ : ι => (d:ℂ)) f (𝓝 (d:ℂ)) := tendsto_const_nhds
  have t := ((c.add (branch A)).add (branch B)).add (branch D)
  simp only [add_zero] at t
  exact t

end
end ChemProofs.CPERecovery.Nyquist
