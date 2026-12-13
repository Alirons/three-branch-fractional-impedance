module

public import ChemProofs.CPETableRounding
public import ChemProofs.CPESharedSeven
import Mathlib.Tactic.LinearCombination

/-! Figure 5 at the original scale, including the three numerical labels
    and the complete list of poles of the new record. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Calibration
open Model Model.Signal Polynomial SharedSeven Cert
open scoped Polynomial
noncomputable section

variable {e : Octic.CircuitPair}

theorem original (e : Octic.CircuitPair) : Rounds e.s 65021972 100000000 := by
  have cont : Continuous nominalD.val := by unfold Branch.val; fun_prop
  have hl : nominalD.val (6502197151/10000000000)<0 := by
    norm_num [Branch.val,Branch.e,Branch.w,Branch.v,nominalD]
  have hr : 0<nominalD.val (6502197249/10000000000) := by
    norm_num [Branch.val,Branch.e,Branch.w,Branch.v,nominalD]
  obtain ⟨r,hrange,zr⟩ := intermediate_value_Icc (by norm_num :
    (6502197151/10000000000:ℝ) ≤ 6502197249/10000000000) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
  obtain ⟨hq,qp,ps⟩ := e.positives
  rw [nominalD.positive_unique ((hq.trans qp).trans ps)
    (show 0<r by linarith [hrange.1]) e.pureRoot zr]
  norm_num [Rounds,coord,scale,grid]
  constructor <;> linarith [hrange.1,hrange.2]

set_option maxHeartbeats 850000 in
theorem replace_pure (h : Octic.Calibrated e) :
    ∃ D : Branch, D.h=0 ∧ D.b=1 ∧ D.val e.p=0 ∧ Rounds D.a 7728776 100000000 := by
  have bp := inSegment.mp (enclose h).p
  norm_num [coord,scale,grid] at bp
  let g (a : ℝ) := -e.p^3+a*e.p^2+(a*(1-a)/2)*e.p+(2-a)/3*(a*(1-a)/2)
  have p0 := e.positives.1.trans e.positives.2.1
  have l2 := pow_le_pow_left₀ (by norm_num) bp.1 2
  have l3 := pow_le_pow_left₀ (by norm_num) bp.1 3
  have r2 := pow_le_pow_left₀ p0.le bp.2 2
  have r3 := pow_le_pow_left₀ p0.le bp.2 3
  have lo : g (772877551/10000000000)<0 := by
    dsimp [g]; linarith only [bp.2,l3,r2]
  have hi : 0<g (772877649/10000000000) := by
    dsimp [g]; linarith only [bp.1,l2,r3]
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨a,ha,z⟩ := intermediate_value_Icc (by norm_num :
    (772877551/10000000000:ℝ) ≤ 772877649/10000000000) cont.continuousOn
    (show 0 ∈ Set.Icc _ _ from ⟨lo.le,hi.le⟩)
  change g a=0 at z
  refine ⟨⟨a,0,1,by linarith [ha.1],by linarith [ha.2]⟩,rfl,rfl,?_,?_⟩
  · dsimp [Branch.val,Branch.e,Branch.v,Branch.w]
    dsimp [g] at z
    linear_combination -z
  · norm_num [Rounds,coord,scale,grid]
    constructor <;> linarith [ha.1,ha.2]

theorem figure5 (h : Octic.Calibrated e) :
    ∃ (D : Branch) (K L : Network) (N : ℝ[X]) (k : ℝ × ℝ),
      Table e ∧ Rounds e.s 65021972 100000000 ∧ Rounds e.p 35677135 100000000 ∧
      Rounds D.a 7728776 100000000 ∧ D.h=0 ∧ D.b=1 ∧ D.val e.p=0 ∧
      e.A.val e.p=0 ∧ e.U.val e.p=0 ∧
      K.d=1 ∧ L.d=1 ∧ K.A unitStep=e.A ∧ K.B unitStep=e.V ∧
      L.A unitStep=e.U ∧ L.B unitStep=e.B ∧ K.D unitStep=D ∧ L.D unitStep=D ∧
      K.Distinct unitStep ∧ L.Distinct unitStep ∧
      K.output unitStep pulse=L.output unitStep pulse ∧ ¬K.Equivalent L ∧
      Network.FitsTrace 7 N (bottom e k) (K.output unitStep pulse) ∧
      (∀ J : Network, J.Distinct unitStep → K.output unitStep pulse=J.output unitStep pulse →
        K.Equivalent J ∨ L.Equivalent J) ∧
      (∀ z : ℂ, (bottom e k).eval₂ Complex.ofRealHom z =
        ((roots7 e k).map (fun r => z-r)).prod) ∧
      (roots7 e k).Nodup ∧ 0<(TwoRate.point k).im ∧ (star (TwoRate.point k)).im<0 := by
  obtain ⟨D,hd,wd,zd,ad⟩ := replace_pure h
  obtain ⟨K,L,N,k,l,ka,kv,lu,lb,kd,ld,dk,dl,eq,ne,fit,all⟩ :=
    shared_trace e unitStep one_pos hd wd zd
  have hk := TwoRate.pure_key D hd (e.positives.1.trans e.positives.2.1) zd
  exact ⟨D,K,L,N,_,table h,original e,rounds (enclose h).p (by decide +kernel) (by decide +kernel),
    ad,hd,wd,zd,by rw [e.splitA]; ring,by rw [e.splitU]; ring,k,l,ka,kv,lu,lb,kd,ld,dk,dl,
    eq,ne,fit,all,SharedSeven.split e hk,SharedSeven.distinct e hk⟩

end
end ChemProofs.CPERecovery.Calibration
