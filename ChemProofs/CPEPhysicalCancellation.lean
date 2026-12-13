module

public import ChemProofs.CPEEndToEnd
public import ChemProofs.CPECanonical
public import ChemProofs.CPEObservedCancellation

/-! Section 6. The two assignments in the cancellation example share an
    actual reduced observation. One cancelled root is absent from that
    observation and is regular in every branch of the other assignment. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Polynomial Collision
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1000000
variable (s : Step) (I : Network)

theorem three_of_labels {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse))
    (P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s)) : Three Q := by
  have h := I.physical s P
  obtain ⟨M,_,_,rep⟩ := I.strip s ((I.trace_iff s).mp o)
  have zero (x : ℝ) (z : (I.bottom s).eval x=0) (u : (I.properNum s).eval x ≠ 0) : Q.eval x=0 := by
    have e := congrArg (fun f : ℝ[X] => f.eval x) rep
    simp only [eval_mul,z,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left u
  have ap : (I.A s).val P.q ≠ 0 := fun e => P.pq ((I.A s).positive_unique P.hp P.hq P.za e)
  have ar : (I.A s).val P.r ≠ 0 := fun e => P.pr ((I.A s).positive_unique P.hp P.hr P.za e)
  have bp : (I.B s).val P.p ≠ 0 := fun e => P.pq ((I.B s).positive_unique P.hp P.hq e P.zb)
  have br : (I.B s).val P.r ≠ 0 := fun e => P.qr ((I.B s).positive_unique P.hq P.hr P.zb e)
  have dp : (I.D s).val P.p ≠ 0 := fun e => P.pr ((I.D s).positive_unique P.hp P.hr e P.zd)
  have dq : (I.D s).val P.q ≠ 0 := fun e => P.qr ((I.D s).positive_unique P.hq P.hr e P.zd)
  refine ⟨P.p,P.q,P.r,P.hp,P.hq,P.hr,P.pq,P.pr,P.qr,zero _ ?_ ?_,zero _ ?_ ?_,zero _ ?_ ?_⟩
  · simp [bottom,den,Branch.eval_P,P.za]
  · simp [properNum,num,Branch.eval_P,P.za,bp,dp,h.wa.ne']
  · simp [bottom,den,Branch.eval_P,P.zb]
  · simp [properNum,num,Branch.eval_P,P.zb,ap,dq,h.wb.ne']
  · simp [bottom,den,Branch.eval_P,P.zd]
  · simp [properNum,num,Branch.eval_P,P.zd,ar,br,h.wd.ne']

theorem cancellation_witness {d : ℝ} (hd : 0<d) :
    ∃ (K J : Network) (N Q : ℝ[X]) (t : ℝ),
      K.d=d ∧ J.d=d ∧ 0<t ∧ Three Q ∧
      FitsTrace Q.natDegree N Q (K.output s pulse) ∧
      FitsTrace Q.natDegree N Q (J.output s pulse) ∧ Q.eval (-t)≠0 ∧
      (K.A s).val (-t)=0 ∧ (K.B s).val (-t)=0 ∧
      (K.A s).slope (-t)≠0 ∧ (K.B s).slope (-t)≠0 ∧
      (J.A s).val (-t)≠0 ∧ (J.B s).val (-t)≠0 ∧ (J.D s).val (-t)≠0 ∧
      (∀ i, Causal i → K.output s i=J.output s i) ∧ ¬ K.Equivalent J ∧
      (∀ L : Network, K.output s pulse=L.output s pulse → K.Equivalent L ∨ J.Equivalent L) := by
  obtain ⟨e⟩ := ambiguity_on_cancellation_locus
  obtain ⟨ha,hb,hu,hv⟩ := e.conductances
  obtain ⟨wa,wb,wu,wv⟩ := e.weights
  have wd : 0<nominalD.b := by norm_num [nominalD]
  obtain ⟨K,dk,a,b,c⟩ := realize s hd ha hb (show nominalD.h=0 from rfl) wa wb wd
  obtain ⟨J,dj,u,v,w⟩ := realize s hd hu hv (show nominalD.h=0 from rfl) wu wv wd
  have eq : K.H s=J.H s := by
    rw [same_iff,dk,dj,a,b,c,u,v,w]
    exact e.sameImpedance d
  have same := (K.impulse_iff s J).mpr eq
  have ne : ¬K.Equivalent J := by
    rw [K.diff_iff s J same,parts,parts,a,b,c,u,v,w]
    exact e.unequal
  obtain ⟨⟨N,Q⟩,o,_⟩ := K.canonical s
  change FitsTrace Q.natDegree N Q (K.output s pulse) at o
  have j : FitsTrace Q.natDegree N Q (J.output s pulse) := same ▸ o
  have p : TwoRate.PositivePoles (K.A s) (K.B s) (K.D s) := by
    rw [a,b,c]
    obtain ⟨hq,qp,ps⟩ := e.positives
    refine ⟨e.p,e.q,e.s,hq.trans qp,hq,(hq.trans qp).trans ps,qp.ne',ps.ne,(qp.trans ps).ne,
      ?_,?_,e.pureRoot⟩
    · rw [e.splitA]; ring
    · rw [e.splitB]; ring
  have three := K.three_of_labels s o p
  have z := (J.trace_iff s).mp j
  have rep := (J.cross s z.1).mp z.2.2.2
  obtain ⟨m,hm⟩ := z.2.2.1.symm.dvd_of_dvd_mul_left
    (show Q ∣ N * J.bottom s from ⟨J.top s,rep.symm.trans (mul_comm _ _)⟩)
  have reg : (J.bottom s).eval (-e.t) ≠ 0 := by
    rw [bottom,u,v,w,den,eval_mul,eval_mul,Branch.eval_P,Branch.eval_P,Branch.eval_P]
    exact mul_ne_zero e.competingRegular.1 (mul_ne_zero e.competingRegular.2 e.cancelled.2.2.2.2.1)
  have missing : Q.eval (-e.t)≠0 := fun h => reg (by rw [hm,eval_mul,h,zero_mul])
  refine ⟨K,J,N,Q,e.t,dk,dj,e.negatives.1.trans e.negatives.2.1,three,o,j,missing,?_,?_,?_,?_,
    ?_,?_,?_,(K.all_inputs_iff s J).mpr eq,ne,K.exhaustive_three s J o three same ne⟩
  · rw [a]; exact e.cancelled.1
  · rw [b]; exact e.cancelled.2.1
  · rw [a]; exact e.cancelled.2.2.1
  · rw [b]; exact e.cancelled.2.2.2.1
  · rw [u]; exact e.competingRegular.1
  · rw [v]; exact e.competingRegular.2
  · rw [w]; exact e.cancelled.2.2.2.2.1

end
end ChemProofs.CPERecovery.Model.Network
