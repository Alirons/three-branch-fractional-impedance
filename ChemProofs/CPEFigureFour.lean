module

public import ChemProofs.CPENyquistBounds
public import ChemProofs.CPEEndToEnd
import Mathlib.Tactic.LinearCombination

/-! Full unit-circle equality and the labeled values of Figure 4. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Nyquist
open Calibration Complex Model Model.Signal
noncomputable section
variable {e : Octic.CircuitPair}

theorem all_frequencies (h : Octic.Calibrated e) (Ω : ℝ) :
    let z := point Ω
    den e.A z ≠ 0 ∧ den e.V z ≠ 0 ∧ den e.U z ≠ 0 ∧ den e.B z ≠ 0 ∧ den nominalD z ≠ 0 ∧
    response 1 e.A e.V nominalD z = response 1 e.U e.B nominalD z ∧
    part e.B z-part e.V z = -(part e.U z-part e.A z) := by
  obtain ⟨a,v,u,b,d⟩ := rows h
  have A := regular _ a.safe (circle Ω)
  have V := regular _ v.safe (circle Ω)
  have U := regular _ u.safe (circle Ω)
  have B := regular _ b.safe (circle Ω)
  have eq := exchange e _ A V U B
  refine ⟨A,V,U,B,regular _ d.safe (circle Ω),?_,?_⟩
  · unfold response
    linear_combination eq
  · linear_combination -eq

theorem figure4 (h : Octic.Calibrated e) :
    let H := response 1 e.A e.V nominalD
    let δ := part e.U I - part e.A I
    e.A.val (-1)<0 ∧ e.V.val (-1)<0 ∧ nominalD.val (-1)<0 ∧
    (H 1).im=0 ∧ (H (-1)).im=0 ∧ (H (-1)).re<1 ∧
    Rounds (H 1).re 3078 10000000000000 ∧ Rounds (H (-1)).re 70 10000000000000 ∧
    Rounds (H I).re 816464 10000000000 ∧ Rounds (H I).im (-898441) 10000000000 ∧
    Rounds δ.re 4714 1000000000 ∧ Rounds δ.im (-2033) 1000000000 ∧
    part e.B I-part e.V I = -δ := by
  obtain ⟨a,v,_,_,d⟩ := rows h
  obtain ⟨dc0,pi0,re0,im0,dr,di⟩ := coordinates h
  have exactDelta := (all_frequencies h (Real.pi/2)).2.2.2.2.2.2
  rw [points.2.2] at exactDelta
  have at1 (B : Branch) : part B 1 = (↑(B.b/B.val 1):ℂ) := by simpa using at_real B 1
  have atM (B : Branch) : part B (-1) = (↑(B.b/B.val (-1)):ℂ) := by
    simpa using at_real B (-1)
  have lt : 1+e.A.b/e.A.val (-1)+e.V.b/e.V.val (-1)+nominalD.b/nominalD.val (-1)<1 := by
    apply pi0.2.trans
    norm_num [Cert.coord,Cert.scale,Cert.grid]
  refine ⟨(bound _ a.safe).2,(bound _ v.safe).2,(bound _ d.safe).2,?_,?_,?_,?_,?_,?_,?_,?_,?_,exactDelta⟩
  all_goals simp only [response,at1,atM,ofReal_im,ofReal_re,add_im,add_re,sub_re,sub_im,
    (at_i _).1,(at_i _).2,zero_add]
  all_goals first | exact lt | exact dc0 | exact pi0 | exact re0 | exact im0 | exact dr | exact di | rfl

/-- The numerical and analytic statements refer to the same record whose
    entire physical fibre consists of these two classes. -/
theorem table_trace (h : Octic.Calibrated e) :
    ∃ (K L : Network) (N Q : Polynomial ℝ), K.d=1 ∧ L.d=1 ∧
      K.A unitStep=e.A ∧ K.B unitStep=e.V ∧ L.A unitStep=e.U ∧ L.B unitStep=e.B ∧
      K.D unitStep=nominalD ∧ L.D unitStep=nominalD ∧
      Network.FitsTrace 8 N Q (K.output unitStep pulse) ∧
      K.output unitStep pulse=L.output unitStep pulse ∧ ¬K.Equivalent L ∧
      (∀ J : Network, K.output unitStep pulse=J.output unitStep pulse →
        K.Equivalent J ∨ L.Equivalent J) ∧ Table e := by
  let s := unitStep
  obtain ⟨ha,hv,hu,hb⟩ := e.conductances
  obtain ⟨wa,wv,wu,wb⟩ := e.weights
  have wd : 0<nominalD.b := by norm_num [nominalD]
  obtain ⟨K,k,ka,kv,kd⟩ := Network.realize s one_pos ha hv (c:=nominalD) rfl wa wv wd
  obtain ⟨L,l,lu,lb,ld⟩ := Network.realize s one_pos hu hb (c:=nominalD) rfl wu wb wd
  have same : K.output s pulse = L.output s pulse := by
    rw [Network.impulse_iff,Network.same_iff,k,l,ka,kv,kd,lu,lb,ld]
    exact e.sameImpedance 1
  have ne : ¬ K.Equivalent L := by
    rw [Network.diff_iff s K L same]
    unfold Network.parts
    rw [ka,kv,kd,lu,lb,ld]
    exact e.unequal
  obtain ⟨N,Q,o⟩ := Octic.reduced_degree e 1
  have obs : Network.FitsTrace 8 N Q (K.output s pulse) := by
    rw [Network.record_iff,k,ka,kv,kd]
    exact ⟨o.1,o.2.1,o.2.2.1,o.2.2.2⟩
  obtain ⟨hq,qp,pr⟩ := e.positives
  have ord : K.Labelled s := by
    unfold Network.Labelled
    rw [ka,kv,kd]
    exact ⟨⟨e.p,e.q,e.s,hq.trans qp,hq,(hq.trans qp).trans pr,qp.ne',pr.ne,(qp.trans pr).ne,
      by rw [e.splitA]; ring,by rw [e.splitV]; ring,e.pureRoot⟩,qp⟩
  exact ⟨K,L,N,Q,k,l,ka,kv,lu,lb,kd,ld,obs,same,ne,
    K.exhaustive_three s L obs (K.visible_three s obs ord) same ne,table h⟩

end
end ChemProofs.CPERecovery.Nyquist
