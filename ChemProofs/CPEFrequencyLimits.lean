module

public import ChemProofs.CPELogistic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The positive-real-axis argument of Section 6, independent of
    identifiability of finite mixtures. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Spectrum
open Filter Topology Complex
open scoped Classical
noncomputable section

def resistance (l : Leg) (x : ℝ) := l.R / (1+l.R*l.cpe.Q*x^l.cpe.a)
def resistive (K : Network) (x : ℝ) := resistance K.first x + resistance K.second x
def axis (K : Network) (x : ℝ) := K.d + resistive K x + 1/(K.pureCPE.Q*x^K.pureCPE.a)

theorem axis_eq (K : Network) {x : ℝ} (hx : 0<x) :
    (axis K x:ℂ) = impedance K (x:ℂ) := by
  simp only [axis,resistive,resistance,impedance,legZ,ofReal_add,ofReal_mul,ofReal_div,
    ofReal_one,ofReal_cpow hx.le]
  ring

private theorem regular_real (k : Key) {x : ℝ} (hx : 0<x) : factor k (log (x:ℂ))≠0 := by
  have pos : 0 < 1 + Real.exp (k.a*Real.log x + k.b) := add_pos one_pos (Real.exp_pos _)
  simpa only [factor,argZ,ofReal_log hx.le,ofReal_add,ofReal_one,ofReal_exp,ofReal_mul] using
    (ofReal_ne_zero.mpr pos.ne')

/-- Continue the cleared identity before recovering any parameter. -/
theorem extend_axis {K L : Network} (e : EqualSpectra K L) (x : ℝ) (hx : 0<x) :
    axis K x=axis L x := by
  let S : Finset Key := {key K.first,key K.second,key L.first,key L.second}
  have k1 : key K.first ∈ S := by simp [S]
  have k2 : key K.second ∈ S := by simp [S]
  have l1 : key L.first ∈ S := by simp [S]
  have l2 : key L.second ∈ S := by simp [S]
  let g := fun z => background K z - background L z
  let w := fun k => mass K k - mass L k
  have dg : Differentiable ℂ g := by unfold g background; fun_prop
  have zero (u : ℝ) : g (line u) + ∑ k ∈ S, (w k:ℂ) / factor k (line u) = 0 := by
    have hu := Real.exp_pos u
    have hs := mul_ne_zero (ofReal_ne_zero.mpr hu.ne') I_ne_zero
    have h := e (Real.exp u) hu
    rw [decomposition K hs S k1 k2,decomposition L hs S l1 l2,log_ofReal_mul hu I_ne_zero,
      Real.log_exp,log_I] at h
    simp only [g,w,line,ofReal_sub,sub_div,Finset.sum_sub_distrib]
    linear_combination h
  let z := log (x:ℂ)
  have nz : ∏ k ∈ S, factor k z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => regular_real k hx
  have van : g z + ∑ k ∈ S, (w k:ℂ) / factor k z = 0 := by
    apply mul_right_cancel₀ nz
    rw [zero_mul,add_mul,Finset.sum_mul,← cleared_zero S w dg zero z]
    unfold cleared
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [← Finset.mul_prod_erase _ _ hk,← mul_assoc,div_mul_cancel₀ _ (regular_real k hx)]
  apply ofReal_injective
  rw [axis_eq K hx,axis_eq L hx,decomposition K (ofReal_ne_zero.mpr hx.ne') S k1 k2,
    decomposition L (ofReal_ne_zero.mpr hx.ne') S l1 l2]
  simp only [g,w,z,ofReal_sub,sub_div,Finset.sum_sub_distrib] at van
  linear_combination van

theorem resistance_tau (l : Leg) {x : ℝ} (hx : 0<x) :
    resistance l x=l.R/(1+(x*tau l)^l.cpe.a) := by
  have pq := mul_pos l.pos l.cpe.pos
  unfold resistance tau
  rw [Real.mul_rpow hx.le (Real.rpow_nonneg pq.le _),← Real.rpow_mul pq.le,
    one_div,inv_mul_cancel₀ l.cpe.lo.ne',Real.rpow_one,mul_comm (x^l.cpe.a)]

theorem normalized_axis (K : Network) (u : ℝ) :
    resistive K (Real.exp u)/total K=normalized K u := by
  rw [resistive,resistance_tau _ (Real.exp_pos u),resistance_tau _ (Real.exp_pos u)]
  rfl

theorem high (K : Network) : Tendsto (axis K) atTop (𝓝 K.d) := by
  have leg (l : Leg) : Tendsto (resistance l) atTop (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => 1+l.R*l.cpe.Q*x^l.cpe.a) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        ((tendsto_rpow_atTop l.cpe.lo).const_mul_atTop (mul_pos l.pos l.cpe.pos))
    exact tendsto_const_nhds.div_atTop t
  have pureLimit : Tendsto (fun x : ℝ => 1/(K.pureCPE.Q*x^K.pureCPE.a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop K.pureCPE.lo).const_mul_atTop K.pureCPE.pos)
  have d : Tendsto (fun _ : ℝ => K.d) atTop (𝓝 K.d) := tendsto_const_nhds
  simpa only [add_zero] using (d.add ((leg K.first).add (leg K.second))).add pureLimit

theorem power_zero {a : ℝ} (ha : 0<a) :
    Tendsto (fun x : ℝ => x^a) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x^a) (𝓝[>] 0) (𝓝 ((0:ℝ)^a)) :=
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).continuousWithinAt
  rwa [Real.zero_rpow ha.ne'] at t

theorem low (K : Network) : Tendsto (resistive K) (𝓝[>] 0) (𝓝 (total K)) := by
  have leg (l : Leg) : Tendsto (resistance l) (𝓝[>] 0) (𝓝 l.R) := by
    have t : Tendsto (fun x : ℝ => 1+l.R*l.cpe.Q*x^l.cpe.a) (𝓝[>] 0) (𝓝 1) := by
      simpa only [mul_zero,add_zero] using
        ((power_zero l.cpe.lo).const_mul (l.R*l.cpe.Q)).const_add 1
    simpa only [div_one] using
      (tendsto_const_nhds (x:=l.R)).div t one_ne_zero
  exact (leg K.first).add (leg K.second)

theorem leading (K : Network) :
    Tendsto (fun x : ℝ => x^K.pureCPE.a * axis K x) (𝓝[>] 0) (𝓝 (1/K.pureCPE.Q)) := by
  have t := (power_zero K.pureCPE.lo).mul ((low K).const_add K.d)
  have s := t.add_const (1/K.pureCPE.Q)
  rw [zero_mul,zero_add] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0<x at hx
  have nz := (Real.rpow_pos_of_pos hx K.pureCPE.a).ne'
  unfold axis
  dsimp
  field_simp [nz,K.pureCPE.pos.ne']
  <;> ring

theorem recover_limits {K L : Network} (e : EqualSpectra K L) :
    K.d=L.d ∧ K.pureCPE=L.pureCPE ∧ total K=total L := by
  have same : axis K =ᶠ[𝓝[>] 0] axis L :=
    (eventually_mem_nhdsWithin).mono fun x hx => extend_axis e x hx
  have top : axis K =ᶠ[atTop] axis L :=
    (eventually_gt_atTop 0).mono fun x hx => extend_axis e x hx
  have d := tendsto_nhds_unique ((high K).congr' top) (high L)
  have order {A B : Network} (s : axis A =ᶠ[𝓝[>] 0] axis B) : B.pureCPE.a ≤ A.pureCPE.a := by
    by_contra! lt
    have t := (power_zero (sub_pos.mpr lt)).mul (leading A)
    rw [zero_mul] at t
    have z : Tendsto (fun x : ℝ => x^B.pureCPE.a * axis B x) (𝓝[>] 0) (𝓝 0) := by
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin,s] with x hx eq
      change 0<x at hx
      dsimp
      rw [eq,← mul_assoc,← Real.rpow_add hx,sub_add_cancel]
    exact (one_div_ne_zero B.pureCPE.pos.ne') (tendsto_nhds_unique (leading B) z)
  have a := le_antisymm (order same.symm) (order same)
  have scaled : (fun x : ℝ => x^K.pureCPE.a * axis K x) =ᶠ[𝓝[>] 0]
      fun x => x^L.pureCPE.a * axis L x := by
    filter_upwards [same] with x eq
    rw [eq,a]
  have q := tendsto_nhds_unique ((leading K).congr' scaled) (leading L)
  simp only [one_div,inv_inj] at q
  have c : K.pureCPE=L.pureCPE := CPE.ext a q
  have res : resistive K =ᶠ[𝓝[>] 0] resistive L := by
    filter_upwards [same] with x eq
    rw [axis,axis,d,c] at eq
    exact add_left_cancel (add_right_cancel eq)
  exact ⟨d,c,tendsto_nhds_unique ((low K).congr' res) (low L)⟩

end
end ChemProofs.CPERecovery.Model.Spectrum
