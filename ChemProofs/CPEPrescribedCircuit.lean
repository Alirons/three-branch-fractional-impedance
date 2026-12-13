module

public import ChemProofs.CPEExchangeDetails
public import ChemProofs.CPEEndToEnd

/-! Sections 3, 4 and 6. A criterion on one given circuit.
    Neither a second physical realization nor any of its parameters
    need to be supplied to the right-hand side. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Polynomial Octic Octic.Observation Collision.DoubleCancellation
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def RatioTest (A V : Branch) (p q : ℝ) : Prop :=
  ∃ n m t : ℝ, 0<t ∧ t<m ∧ m<n ∧
   ((Factors A p n t ∧ Factors V q n m ∧
     PhysicalPoleTest p n m ∧ PhysicalPoleTest q m t ∧
     A.b/V.b=((p+t)*(n-t))/((q+n)*(m-t))) ∨
    (Factors A p n m ∧ Factors V q m t ∧
     PhysicalPoleTest p n t ∧ PhysicalPoleTest q n m ∧
     A.b/V.b=((p+m)*(n-t))/((q+t)*(m-t))))

private theorem test_of_generated {A V U B : Branch} {p q : ℝ}
    (ha : 0<A.h) (hv : 0<V.h) (hu : 0<U.h) (hb : 0<B.h)
    (h : Generated A V U B p q) : RatioTest A V p q ∧ RatioTest U B p q := by
  let n := Collision.Pencil.n A.a U.a
  let m := Collision.Pencil.m A.a U.a
  let t := Collision.Pencil.t A.a U.a
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,tm,mn,fa,fv,fu,fb,k,hk,wa,wv,wu,wb⟩ := h
  change 0<t at ht
  change t<m at tm
  change m<n at mn
  have ap := (physical_pole_test_iff p n t A.b).mpr ⟨A,ha,rfl,fa⟩
  have vp := (physical_pole_test_iff q n m V.b).mpr ⟨V,hv,rfl,fv⟩
  have up := (physical_pole_test_iff p n m U.b).mpr ⟨U,hu,rfl,fu⟩
  have bp := (physical_pole_test_iff q m t B.b).mpr ⟨B,hb,rfl,fb⟩
  refine ⟨⟨n,m,t,ht,tm,mn,Or.inl ⟨fa,fv,up,bp,?_⟩⟩,
          ⟨n,m,t,ht,tm,mn,Or.inr ⟨fu,fb,ap,vp,?_⟩⟩⟩
  · rw [wa,wv]; exact mul_div_mul_left _ _ hk.ne'
  · rw [wu,wb]; exact mul_div_mul_left _ _ hk.ne'

variable (s : Step) (I : Network)

private theorem make_other {U B : Branch} (hu : 0<U.h) (hb : 0<B.h)
    (wu : 0<U.b) (wb : 0<B.b)
    (h : Same I.d (I.A s) (I.B s) (I.D s) I.d U B (I.D s))
    (ne : I.parts s ≠ bag U B (I.D s)) :
    ∃ J : Network, I.output s pulse=J.output s pulse ∧ ¬ I.Equivalent J := by
  obtain ⟨J,d,a,b,c⟩ := realize s I.pos hu hb (show (I.D s).h=0 from rfl)
    wu wb (I.pureCPE.weight_pos s)
  have eq : I.output s pulse=J.output s pulse := by
    rw [impulse_iff,same_iff,d,a,b,c]
    exact h
  refine ⟨J,eq,(I.diff_iff s J eq).mpr ?_⟩
  simpa only [parts,a,b,c] using ne

/-- The original components, their pole labels, and a reduced octic
    observation suffice. The two arms use exactly the ratios for I and II. -/
theorem prescribed_circuit_iff {N Q : ℝ[X]} (o : FitsTrace 8 N Q (I.output s pulse))
    (P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s)) (qp : P.q<P.p) :
    (∃ J : Network, I.output s pulse=J.output s pulse ∧ ¬ I.Equivalent J) ↔
      RatioTest (I.A s) (I.B s) P.p P.q := by
  have hi := I.physical s P
  constructor
  · rintro ⟨J,same,ne⟩
    obtain ⟨K,⟨T,hk⟩,kj,pk,dk⟩ := J.sort s (k:=8) (N:=N) (same ▸ o)
      (I.visible_three s o ⟨P,qp⟩)
    have diff : ¬I.Equivalent K := by
      rwa [equivalent_iff s I K,dk,pk,← equivalent_iff]
    have other := K.physical s T
    obtain ⟨_,_,g⟩ := (I.exchange_iff s K o P qp T hk).mp ⟨same.trans kj.symm,diff⟩
    rcases g with g|g
    · exact (test_of_generated hi.ha hi.hb other.ha other.hb g).1
    · exact (test_of_generated other.ha other.hb hi.ha hi.hb g).2
  · rintro ⟨n,m,t,ht,tm,mn,test⟩
    rcases test with ⟨fa,fv,up,bp,ratio⟩|⟨fu,fb,ap,vp,ratio⟩
    · obtain ⟨U,hu,_,fu⟩ := (physical_pole_test_iff _ _ _ 1).mp up
      obtain ⟨B,hb,_,fb⟩ := (physical_pole_test_iff _ _ _ 1).mp bp
      obtain ⟨u,b,wu,wb,same⟩ := (prescribed_I P.hq qp ht tm mn fa fv fu fb
        (I.D s) I.d hi.wa hi.wb).mp ratio
      apply make_other s I (U:={U with b:=u}) (B:={B with b:=b}) hu hb wu wb same
      exact different_of_factors (U:={U with b:=u}) (B:={B with b:=b}) P.hq qp ht tm mn hi.ha hi.hd fa fu fb
    · obtain ⟨A,ha,_,fa⟩ := (physical_pole_test_iff _ _ _ 1).mp ap
      obtain ⟨V,hv,_,fv⟩ := (physical_pole_test_iff _ _ _ 1).mp vp
      obtain ⟨a,v,wa,wv,same⟩ := (prescribed_II P.hq qp ht tm mn fa fv fu fb
        (I.D s) I.d hi.wa hi.wb).mp ratio
      apply make_other s I (U:={A with b:=a}) (B:={V with b:=v}) ha hv wa wv (Eq.symm same)
      apply Ne.symm
      exact different_of_factors (A:={A with b:=a}) (V:={V with b:=v}) P.hq qp ht tm mn ha hi.hd fa fu fb

end
end ChemProofs.CPERecovery.Model.Network
