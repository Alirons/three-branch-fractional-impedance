module

public import ChemProofs.CPEContinuous
import Mathlib.Tactic.FieldSimp

/-! The normalized survival function and density displayed in Section 6. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Spectrum
noncomputable section

def tau (l : Leg) := (l.R*l.cpe.Q)^(1/l.cpe.a)
def location (l : Leg) := -Real.log (tau l)
def scale (l : Leg) := 1/l.cpe.a
def t (l : Leg) (u : ℝ) := l.cpe.a * (u+Real.log (tau l))

theorem log_tau (l : Leg) : Real.log (tau l) = (key l).b / (key l).a := by
  rw [tau,Real.log_rpow (mul_pos l.pos l.cpe.pos)]
  simp only [key]
  ring

theorem t_eq (l : Leg) (u : ℝ) :
    t l u = (key l).a*u+(key l).b ∧ t l u=(u-location l)/scale l := by
  simp only [t,location,scale,log_tau,key]
  constructor <;> field_simp [l.cpe.lo.ne']
  ring

theorem key_iff (l r : Leg) : key l=key r ↔ location l=location r ∧ scale l=scale r := by
  constructor
  · intro h
    have a : l.cpe.a=r.cpe.a := congrArg Key.a h
    simp [location,log_tau,h,scale,a]
  · rintro ⟨e,f⟩
    simp only [scale,one_div,inv_inj] at f
    have a : (key l).a=(key r).a := f
    rw [location,location,neg_inj,log_tau,log_tau,a] at e
    field_simp [(key r).lo.ne'] at e
    exact Key.ext a e

def total (K : Network) := K.first.R+K.second.R
def mixing (K : Network) (l : Leg) := l.R / total K
def survival (K : Network) (l : Leg) (u : ℝ) := mixing K l / (1+Real.exp (t l u))
def density (K : Network) (l : Leg) (u : ℝ) :=
  mixing K l * l.cpe.a * Real.exp (t l u) / (1+Real.exp (t l u))^2
def normalized (K : Network) (u : ℝ) :=
  (K.first.R/(1+(Real.exp u*tau K.first)^K.first.cpe.a) +
    K.second.R/(1+(Real.exp u*tau K.second)^K.second.cpe.a)) / total K

theorem normalized_eq (K : Network) (u : ℝ) :
    normalized K u = survival K K.first u + survival K K.second u := by
  have term (l : Leg) : (Real.exp u*tau l)^l.cpe.a = Real.exp (t l u) := by
    have ht : 0<tau l := Real.rpow_pos_of_pos (mul_pos l.pos l.cpe.pos) _
    rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos u) ht),
      Real.log_mul (Real.exp_pos u).ne' ht.ne',Real.log_exp,t,mul_comm l.cpe.a]
  unfold normalized survival mixing
  rw [term,term]
  ring

theorem survival_deriv (K : Network) (l : Leg) (u : ℝ) :
    HasDerivAt (survival K l) (-density K l u) u := by
  have dh : HasDerivAt (t l) l.cpe.a u := by
    unfold t
    simpa only [mul_one] using ((hasDerivAt_id' u).add_const (Real.log (tau l))).const_mul l.cpe.a
  have nz := (add_pos (show (0:ℝ)<1 from one_pos) (Real.exp_pos (t l u))).ne'
  have h := (hasDerivAt_const u (mixing K l)).div (dh.exp.const_add 1) nz
  unfold survival density
  convert h using 1
  ring

theorem logistic_comparison (K : Network) (u : ℝ) :
    mixing K K.first+mixing K K.second=1 ∧
    normalized K u = survival K K.first u + survival K K.second u ∧
    -deriv (normalized K) u = density K K.first u + density K K.second u := by
  have tot : 0<total K := add_pos K.first.pos K.second.pos
  refine ⟨?_,normalized_eq K u,?_⟩
  · unfold mixing
    rw [← add_div]
    exact div_self tot.ne'
  · rw [show normalized K=survival K K.first+survival K K.second
          from funext (normalized_eq K),
        ((survival_deriv K K.first u).add (survival_deriv K K.second u)).deriv]
    ring

end
end ChemProofs.CPERecovery.Model.Spectrum
