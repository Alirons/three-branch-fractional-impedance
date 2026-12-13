module

public import ChemProofs.CPENyquistLaw
public import ChemProofs.CPEDoubleCancellationImpedance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! Scalar identities in Sections 2 and 4, including physical realization
    of the cubic test for a prescribed sampling interval and weight. -/
@[expose] public section
namespace ChemProofs.CPERecovery
open Filter Topology Model
noncomputable section
namespace Branch

theorem increasing_quotient (B : Branch) :
    (∀ z : ℝ, 0<z → B.val z/z^2=z+B.h-B.a-B.v/z-B.w/z^2) ∧
    StrictMonoOn (fun z : ℝ => B.val z/z^2) (Set.Ioi 0) := by
  constructor
  · intro z hz
    unfold val e
    field_simp
    ring
  intro x hx y hy lt
  change 0<x at hx
  change 0<y at hy
  apply (div_lt_div_iff₀ (pow_pos hx 2) (pow_pos hy 2)).mpr
  apply sub_pos.mp
  have hv := B.coeffs.1
  have hw := B.w_pos
  have id : B.val y*x^2 - B.val x*y^2 =
      (y-x)*(x^2*y^2+B.v*x*y+B.w*(x+y)) := by unfold val; ring
  rw [id]
  exact mul_pos (sub_pos.mpr lt) (by positivity)

theorem positive_simple (B : Branch) (h : 0≤B.h) :
    B.val 0<0 ∧ ∃ r ∈ Set.Ioo (0:ℝ) 1, B.val r=0 ∧ 0<B.slope r ∧
      ∀ t, 0<t → B.val t=0 → t=r := by
  have neg : B.val 0<0 := by simpa [val] using neg_neg_of_pos B.w_pos
  have cont : Continuous B.val := by unfold val; fun_prop
  obtain ⟨r,hr,zero⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨neg,(Nyquist.dc B h).2⟩)
  refine ⟨neg,r,hr,zero,?_,fun t ht eq => B.positive_unique ht hr.1 eq zero⟩
  have id : r*B.slope r=r^3+B.v*r+2*B.w := by
    unfold slope
    unfold val at zero
    linear_combination 2*zero
  have hr' := hr.1
  have hv := B.coeffs.1
  have hw := B.w_pos
  exact pos_of_mul_pos_right (id.symm ▸ (by positivity : 0<r^3+B.v*r+2*B.w)) hr'.le

theorem pure_discriminant (B : Branch) :
    4*B.a*B.w-B.v^2=B.a^2*(1-B.a)*(13-5*B.a)/12 ∧ 0<4*B.a*B.w-B.v^2 := by
  have id : 4*B.a*B.w-B.v^2=B.a^2*(1-B.a)*(13-5*B.a)/12 := by unfold w v; ring
  refine ⟨id,?_⟩
  rw [id]
  have ha := B.ha
  have h1 := sub_pos.mpr B.ha'
  have h2 : 0<13-5*B.a := by linarith [B.ha']
  positivity

theorem recover_order (B : Branch) : B.a=2-3*B.w/B.v := by
  apply (eq_sub_iff_add_eq).mpr
  field_simp [B.coeffs.1.ne']
  nlinarith only [B.coeffs.2.2.1]

theorem read_factors {B : Branch} {p j k : ℝ}
    (fac : ∀ z, B.val z=(z-p)*(z+j)*(z+k)) :
    B.v=p*(j+k)-j*k ∧ B.w=p*j*k ∧
    B.a=2-3*(p*j*k)/(p*(j+k)-j*k) ∧ B.h=B.a+j+k-p := by
  have z := fac 0
  have u := fac 1
  have m := fac (-1)
  unfold val e at z u m
  have hv : B.v=p*(j+k)-j*k := by linear_combination (m-u)/2
  have hw : B.w=p*j*k := by linear_combination -z
  exact ⟨hv,hw,by rw [← hv,← hw]; exact B.recover_order,
    by linear_combination (u+m)/2-z⟩

end Branch

open Collision.DoubleCancellation in
theorem cubic_leg_iff (s : Step) {b : ℝ} (hb : 0<b) (p j k : ℝ) :
    PhysicalPoleTest p j k ↔
    ∃! l : Leg, (l.normal s).b=b ∧ ∀ z, (l.normal s).val z=(z-p)*(z+j)*(z+k) := by
  rw [physical_pole_test_iff p j k b]
  constructor
  · rintro ⟨B,h,w,fac⟩
    obtain ⟨l,el⟩ := realize_leg s B h (w.symm ▸ hb)
    refine ⟨l,by dsimp only; rw [el]; exact ⟨w,fac⟩,?_⟩
    rintro t ⟨wt,ft⟩
    apply leg_injective s
    rw [el]
    obtain ⟨_,_,a,h₁⟩ := Branch.read_factors fac
    obtain ⟨_,_,a',h₂⟩ := Branch.read_factors ft
    exact Branch.ext (a'.trans a.symm) (by rw [h₂,h₁,a,a']) (wt.trans w.symm)
  · rintro ⟨l,⟨w,fac⟩,_⟩
    exact ⟨l.normal s,l.shift_pos s,w,fac⟩

theorem small_pure_order (q : ℝ) :
    Tendsto (fun a : ℝ => q^3-a*q^2-(a*(1-a)/2)*q-(2-a)/3*(a*(1-a)/2))
      (𝓝[>] (0:ℝ)) (𝓝 (q^3)) := by
  have c : Continuous (fun a : ℝ => q^3-a*q^2-(a*(1-a)/2)*q-(2-a)/3*(a*(1-a)/2)) := by
    fun_prop
  simpa using (c.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto

end
end ChemProofs.CPERecovery
