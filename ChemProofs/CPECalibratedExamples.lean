module

public import ChemProofs.CPEFigureFour
public import ChemProofs.CPEFigureFive

/-! One exact calibration connects the half-order section, the two
    Nyquist curves, the shared-pole example and the change of weight. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Calibration
open Model Model.Signal Nyquist Cert Polynomial
open scoped Polynomial
noncomputable section

theorem separation {e : Octic.CircuitPair} (h : Octic.Calibrated e) :
    e.A.val (1/2)=e.A.h/4-1/8 ∧ 0<e.A.val (1/2) ∧
    nominalD.v=1/9 ∧ nominalD.w=5/81 ∧ nominalD.val (1/2)= -(49/648) ∧
    e.q<e.p ∧ e.p<1/2 ∧ 1/2<e.s := by
  have lo := (inSegment.mp (parameters h).hA).1
  have p := (inSegment.mp (enclose h).p).2
  have d := (original e).1
  norm_num [coord,scale,grid] at lo p d
  have a : e.A.val (1/2)=e.A.h/4-1/8 := by
    unfold Branch.val Branch.e Branch.w Branch.v
    rw [h.half]; ring
  refine ⟨a,by linarith,?_,?_,?_,e.positives.2.1,by linarith,by linarith⟩
  all_goals norm_num [nominalD,Branch.val,Branch.e,Branch.w,Branch.v]

def TwoFits (n : ℕ) (e : Octic.CircuitPair) (D : Branch) : Prop :=
  ∃ (K L : Network) (N Q : ℝ[X]), K.d=1 ∧ L.d=1 ∧
    K.A unitStep=e.A ∧ K.B unitStep=e.V ∧ L.A unitStep=e.U ∧ L.B unitStep=e.B ∧
    K.D unitStep=D ∧ L.D unitStep=D ∧
    (n=8 ∨ (K.Distinct unitStep ∧ L.Distinct unitStep)) ∧
    Network.FitsTrace n N Q (K.output unitStep pulse) ∧
    K.output unitStep pulse=L.output unitStep pulse ∧ ¬K.Equivalent L ∧
    (∀ J : Network, (n=8 ∨ J.Distinct unitStep) → K.output unitStep pulse=J.output unitStep pulse →
      K.Equivalent J ∨ L.Equivalent J)

theorem common_witness :
    ∃ (e : Octic.CircuitPair) (D : Branch), Octic.Calibrated e ∧ Table e ∧
      TwoFits 8 e nominalD ∧
      (∀ Ω, response 1 e.A e.V nominalD (point Ω)=response 1 e.U e.B nominalD (point Ω)) ∧
      D.h=0 ∧ D.b=1 ∧ D.val e.p=0 ∧ Rounds D.a 7728776 100000000 ∧
      TwoFits 7 e D ∧
      ∃ (K M : Network) (N N' Q : ℝ[X]), K.d=1 ∧ M.d=1 ∧
        K.A unitStep=e.A ∧ K.B unitStep=e.V ∧ K.D unitStep=nominalD ∧
        M.A unitStep={e.A with b:=2*e.A.b} ∧ M.B unitStep=e.V ∧ M.D unitStep=nominalD ∧
        Network.FitsTrace 8 N Q (K.output unitStep pulse) ∧
        Network.FitsTrace 8 N' Q (M.output unitStep pulse) ∧
        (∀ J : Network, M.output unitStep pulse=J.output unitStep pulse → M.Equivalent J) := by
  obtain ⟨e,h⟩ := Octic.table_data
  obtain ⟨K,L,N,Q,k,l,ka,kv,lu,lb,kd,ld,obs,eq,ne,all,tab⟩ := table_trace h
  have first : TwoFits 8 e nominalD :=
    ⟨K,L,N,Q,k,l,ka,kv,lu,lb,kd,ld,Or.inl rfl,obs,eq,ne,fun J _ => all J⟩
  obtain ⟨D,U,V,P,key,_,_,_,ad,hd,wd,zd,_,_,u,v,ua,uv,vu,vb,ud,vd,du,dv,same,diff,fit,exh,_⟩ :=
    figure5 h
  refine ⟨e,D,h,tab,first,fun Ω => (all_frequencies h Ω).2.2.2.2.2.1,hd,wd,zd,ad,
      ⟨U,V,P,SharedSeven.bottom e key,u,v,ua,uv,vu,vb,ud,vd,Or.inr ⟨du,dv⟩,fit,same,diff,?_⟩,?_⟩
  · intro J hj
    exact exh J (hj.resolve_left (by decide))
  · obtain ⟨I,_,M,Y,Y',R,i,m,ia,iv,id',_,_,ma,mv,md,o,o',_,_,uniq⟩ :=
      Network.doubled unitStep one_pos e
    exact ⟨I,M,Y,Y',R,i,m,ia,iv,id',ma,mv,md,o,o',uniq⟩

end
end ChemProofs.CPERecovery.Calibration
