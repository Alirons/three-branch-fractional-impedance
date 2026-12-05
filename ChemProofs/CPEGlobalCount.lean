module

public import ChemProofs.CPESharedRealCount
public import ChemProofs.CPEOcticDegree
import Mathlib.Tactic.LinearCombination

/-! Sharp multiplicity of a full three-branch, single-interval record, at any degree. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
noncomputable section

private theorem fin_cases₃ : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel

private def splitAt (R : Row) (p : ℝ) (e : R.root=p)
    (w : 0<R.branch.b) (real : ¬ TwoRate.nonreal R.key) : Split p := by
  let k := R.key.1
  let l := R.key.2
  let d := Real.sqrt (k^2-4*l)
  let n := (k+d)/2
  let m := (k-d)/2
  have disc : 0≤k^2-4*l := by
    change ¬ k^2<4*l at real
    linarith
  have sq : d^2=k^2-4*l := Real.sq_sqrt disc
  have nn : 0<n := by dsimp only [n]; linarith [R.key_pos.1,Real.sqrt_nonneg (k^2-4*l)]
  have nm : n*m=l := by dsimp only [n,m]; linear_combination -sq/4
  have km : n+m=k := by dsimp only [n,m]; ring
  refine ⟨R.branch,n,m,nn,pos_of_mul_pos_right (nm.symm ▸ R.key_pos.2) nn.le,w,?_⟩
  intro z
  rw [R.branch.at_root_factor R.zero]
  change (z-R.root)*(z^2+k*z+l)=_
  rw [e]
  linear_combination -(z-p)*z*km-(z-p)*nm

/-- Internally the two resistive branches are ordered by their positive poles. -/
private structure Circuit where
  A : Row
  B : Row
  D : Row
  high : B.root≤A.root
  ab : A.branch.P≠B.branch.P
  apure : A.branch.P≠D.branch.P
  bpure : B.branch.P≠D.branch.P
  ha : 0<A.branch.h
  hb : 0<B.branch.h
  hd : D.branch.h=0
  wa : 0<A.branch.b
  wb : 0<B.branch.b
  wd : 0<D.branch.b

private def Circuit.rows (I : Circuit) : Rows :=
  Fin.cases I.A (Fin.cases I.B (fun _ => I.D))
private def Circuit.parts (I : Circuit) := bag I.A.branch I.B.branch I.D.branch
private theorem Circuit.injective (I : Circuit) : DistinctDenominators I.rows := by
  intro i j e
  rcases fin_cases₃ i with rfl|rfl|rfl <;> rcases fin_cases₃ j with rfl|rfl|rfl
  · rfl
  · exact (I.ab e).elim
  · exact (I.apure e).elim
  · exact (I.ab e.symm).elim
  · rfl
  · exact (I.bpure e).elim
  · exact (I.apure e.symm).elim
  · exact (I.bpure e.symm).elim
  · rfl

private theorem pure_eq (I J : Circuit) (h : flow I.rows=flow J.rows) : I.D.branch=J.D.branch := by
  obtain ⟨j,eqn⟩ := nonreal_match_of_distinct_denominators I.injective J.injective h 2 I.wd.ne'
    (TwoRate.pure_key _ I.hd I.D.positive I.D.zero)
  rcases fin_cases₃ j with rfl|rfl|rfl
  · exact (J.ha.ne' ((congrArg Branch.h eqn).symm.trans I.hd)).elim
  · exact (J.hb.ne' ((congrArg Branch.h eqn).symm.trans I.hd)).elim
  · exact eqn

private theorem resistive_eq (I J : Circuit) (h : flow I.rows=flow J.rows) :
    pair I.A.branch I.B.branch=pair J.A.branch J.B.branch := by
  change pair I.A.branch I.B.branch+term I.D.branch=pair J.A.branch J.B.branch+term J.D.branch at h
  have pure := pure_eq I J (show flow I.rows=flow J.rows from h)
  rw [pure] at h
  exact add_right_cancel h

private theorem complex_unique (I J : Circuit) (h : flow I.rows=flow J.rows)
    (complex : TwoRate.nonreal I.A.key ∨ TwoRate.nonreal I.B.key) : I.parts=J.parts := by
  have pd := pure_eq I J h
  have ab := resistive_eq I J h
  have ba : pair I.B.branch I.A.branch=pair J.A.branch J.B.branch := (pair_flip _ _).trans ab
  have flip := ab.trans (pair_flip _ _)
  have rev := ba.trans (pair_flip _ _)
  unfold Circuit.parts bag
  rcases complex with a|b
  · obtain ⟨j,eqn⟩ := nonreal_match_of_distinct_denominators I.injective J.injective h 0 I.wa.ne' a
    rcases fin_cases₃ j with rfl|rfl|rfl
    · have aa : I.A.branch=J.A.branch := eqn
      rw [other_eq ab aa I.wb.ne',aa,pd]
    · have aa : I.A.branch=J.B.branch := eqn
      rw [other_eq flip aa I.wb.ne',aa,pd]; ac_rfl
    · exact (I.ha.ne' ((congrArg Branch.h eqn).trans J.hd)).elim
  · obtain ⟨j,eqn⟩ := nonreal_match_of_distinct_denominators I.injective J.injective h 1 I.wb.ne' b
    rcases fin_cases₃ j with rfl|rfl|rfl
    · have bb : I.B.branch=J.A.branch := eqn
      rw [other_eq ba bb I.wa.ne',bb,pd]; ac_rfl
    · have bb : I.B.branch=J.B.branch := eqn
      rw [other_eq rev bb I.wa.ne',bb,pd]
    · exact (I.hb.ne' ((congrArg Branch.h eqn).trans J.hd)).elim

private theorem ordered_roots (I J : Circuit) (h : flow I.rows=flow J.rows) :
    I.A.root=J.A.root ∧ I.B.root=J.B.root := by
  have bounds (K L : Circuit) (fit : flow K.rows=flow L.rows) :
      K.A.root≤L.A.root ∧ L.B.root≤K.B.root := by
    have eqn := resistive_eq K L fit
    have a := pair_positive_cover (A:=K.A) (B:=K.B) (U:=L.A) (V:=L.B) eqn K.wa K.wb
    have b := pair_positive_cover (A:=K.B) (B:=K.A) (U:=L.A) (V:=L.B) ((pair_flip _ _).trans eqn) K.wb K.wa
    exact ⟨a.elim (fun e => e.le) (fun e => e.trans_le L.high),
      b.elim (fun e => L.high.trans e.symm.le) (fun e => e.symm.le)⟩
  have f := bounds I J h
  have g := bounds J I h.symm
  exact ⟨le_antisymm f.1 g.1,le_antisymm g.2 f.2⟩

private theorem circuits_repeat (T : Fin 3 → Circuit) (agree : ∀ i j, flow (T i).rows=flow (T j).rows) :
    ∃ i j, i≠j ∧ (T i).parts=(T j).parts := by
  classical
  by_cases complex : ∃ i, TwoRate.nonreal (T i).A.key ∨ TwoRate.nonreal (T i).B.key
  · obtain ⟨i,hi⟩ := complex
    have e (j) := complex_unique (T i) (T j) (agree i j) hi
    exact ⟨0,1,by decide,(e 0).symm.trans (e 1)⟩
  · let R (i : Fin 3) : RealPair (T 0).A.root (T 0).B.root :=
      ⟨splitAt (T i).A _ (ordered_roots (T i) (T 0) (agree i 0)).1 (T i).wa (fun h => complex ⟨i,Or.inl h⟩),
       splitAt (T i).B _ (ordered_roots (T i) (T 0) (agree i 0)).2 (T i).wb (fun h => complex ⟨i,Or.inr h⟩)⟩
    have fits (i j) : (R i).obs=(R j).obs := resistive_eq (T i) (T j) (agree i j)
    obtain ⟨i,j,ne,parts⟩ := real_pairs_repeat_weak (T 0).B.positive (T 0).high R fits (fun k => (T k).ab)
    change ({(T i).A.branch} : Multiset Branch)+{(T i).B.branch}=
      {(T j).A.branch}+{(T j).B.branch} at parts
    exact ⟨i,j,ne,by unfold Circuit.parts bag; rw [parts,pure_eq _ _ (agree i j)]⟩

/-- Only the topology, positivity and the three distinct positive poles are supplied. -/
structure Physical (A B D : Branch) where
  poles : TwoRate.PositivePoles A B D
  ha : 0<A.h
  hb : 0<B.h
  hd : D.h=0
  wa : 0<A.b
  wb : 0<B.b
  wd : 0<D.b

/-- The three cubics within each circuit are pairwise different. Any positive or negative
    pole may be shared, including the positive pole of the pure CPE. -/
structure DistinctPhysical (A B D : Branch) : Prop where
  ab : A.P≠B.P
  ad : A.P≠D.P
  bd : B.P≠D.P
  ha : 0<A.h
  hb : 0<B.h
  hd : D.h=0
  wa : 0<A.b
  wb : 0<B.b
  wd : 0<D.b

private theorem den_ne {R S : Row} (h : R.root≠S.root) : R.branch.P≠S.branch.P :=
  fun e => h (Row.root_eq_of_denominator e)

theorem Physical.distinct {A B D : Branch} (I : Physical A B D) : DistinctPhysical A B D := by
  let p := I.poles
  let a : Row := ⟨A,p.p,p.hp,p.za⟩
  let b : Row := ⟨B,p.q,p.hq,p.zb⟩
  let d : Row := ⟨D,p.r,p.hr,p.zd⟩
  exact ⟨den_ne (R:=a) (S:=b) p.pq,den_ne (R:=a) (S:=d) p.pr,den_ne (R:=b) (S:=d) p.qr,
    I.ha,I.hb,I.hd,I.wa,I.wb,I.wd⟩

private def orderRows (a b d : Row) (I : DistinctPhysical a.branch b.branch d.branch) : Circuit :=
  if h : b.root≤a.root then
    ⟨a,b,d,h,I.ab,I.ad,I.bd,I.ha,I.hb,I.hd,I.wa,I.wb,I.wd⟩
  else ⟨b,a,d,(lt_of_not_ge h).le,Ne.symm I.ab,I.bd,I.ad,I.hb,I.ha,I.hd,I.wb,I.wa,I.wd⟩

private theorem orderRows_obs (a b d : Row) (I : DistinctPhysical a.branch b.branch d.branch) :
    flow (orderRows a b d I).rows=response a.branch b.branch d.branch ∧
    (orderRows a b d I).parts=bag a.branch b.branch d.branch := by
  by_cases high : b.root≤a.root
  · simp only [orderRows,dif_pos high]; exact ⟨rfl,rfl⟩
  · simp only [orderRows,dif_neg high]
    constructor
    · change term b.branch+term a.branch+term d.branch=term a.branch+term b.branch+term d.branch
      ac_rfl
    · unfold Circuit.parts bag; dsimp only; ac_rfl

private def ordered {A B D : Branch} (I : Physical A B D) : Circuit :=
  let p := I.poles
  orderRows ⟨A,p.p,p.hp,p.za⟩ ⟨B,p.q,p.hq,p.zb⟩ ⟨D,p.r,p.hr,p.zd⟩ I.distinct

private theorem ordered_obs {A B D : Branch} (I : Physical A B D) :
    flow (ordered I).rows=response A B D ∧ (ordered I).parts=bag A B D :=
  orderRows_obs _ _ _ I.distinct

private def rootRow (A : Branch) (h : 0≤A.h) : Row :=
  let e := TwoRate.positive_root A h
  ⟨A,e.choose,e.choose_spec.1,e.choose_spec.2⟩

private def weakOrdered {A B D : Branch} (I : DistinctPhysical A B D) : Circuit :=
  orderRows (rootRow A I.ha.le) (rootRow B I.hb.le) (rootRow D I.hd.ge) I

private theorem weakOrdered_obs {A B D : Branch} (I : DistinctPhysical A B D) :
    flow (weakOrdered I).rows=response A B D ∧ (weakOrdered I).parts=bag A B D :=
  orderRows_obs _ _ _ I

/-- Any two physical realizations with pairwise distinct denominators have the
    same baseline and pure CPE, including its weight, even at a shared positive pole. -/
theorem baseline_and_pure_unique_distinct_denominators {A B D U V W : Branch} {d e : ℝ}
    (I : DistinctPhysical A B D) (J : DistinctPhysical U V W)
    (same : Same d A B D e U V W) : d = e ∧ D = W := by
  have obs := same_response same
  have eqn := pure_eq _ _ ((weakOrdered_obs I).1.trans (obs.2.trans (weakOrdered_obs J).1.symm))
  have pure (a b d : Row) (h : DistinctPhysical a.branch b.branch d.branch) :
      (orderRows a b d h).D.branch = d.branch := by
    unfold orderRows
    split <;> rfl
  have left : (weakOrdered I).D.branch = D :=
    pure (rootRow A I.ha.le) (rootRow B I.hb.le) (rootRow D I.hd.ge) I
  have right : (weakOrdered J).D.branch = W :=
    pure (rootRow U J.ha.le) (rootRow V J.hb.le) (rootRow W J.hd.ge) J
  exact ⟨obs.1,left.symm.trans (eqn.trans right)⟩

/-- For two circuits labelled by decreasing resistive positive pole, the full record
    identifies the baseline, the entire pure branch and both labelled positive poles. -/
theorem ordered_alignment {A B D U V W : Branch} {d e : ℝ}
    (I : Physical A B D) (J : Physical U V W) (hi : I.poles.q<I.poles.p)
    (hj : J.poles.q<J.poles.p) (same : Same d A B D e U V W) :
    d=e ∧ D=W ∧ I.poles.p=J.poles.p ∧ I.poles.q=J.poles.q := by
  have h := (ordered_obs I).1.trans ((same_response same).2.trans (ordered_obs J).1.symm)
  have pure := pure_eq _ _ h
  have roots := ordered_roots _ _ h
  exact ⟨(same_response same).1,by simpa [ordered,orderRows,hi.le,hj.le] using pure,
    by simpa [ordered,orderRows,hi.le,hj.le] using roots⟩

/-- Sharp global upper bound with shared positive poles. Only positivity, topology,
    distinct monic denominators and equality of full records are required. -/
theorem at_most_two_distinct_denominators (A B D : Fin 3 → Branch) (d : Fin 3 → ℝ)
    (phys : ∀ i, DistinctPhysical (A i) (B i) (D i))
    (same : ∀ i, Same (d 0) (A 0) (B 0) (D 0) (d i) (A i) (B i) (D i)) :
    ∃ i j : Fin 3, i≠j ∧ d i=d j ∧ bag (A i) (B i) (D i)=bag (A j) (B j) (D j) := by
  have agree (i j) : flow (weakOrdered (phys i)).rows=flow (weakOrdered (phys j)).rows :=
    (weakOrdered_obs (phys i)).1.trans (((same_response (same i)).2.symm.trans
      (same_response (same j)).2).trans (weakOrdered_obs (phys j)).1.symm)
  obtain ⟨i,j,ne,h⟩ := circuits_repeat (fun i => weakOrdered (phys i)) agree
  exact ⟨i,j,ne,(same_response (same i)).1.symm.trans (same_response (same j)).1,
    (weakOrdered_obs (phys i)).2.symm.trans (h.trans (weakOrdered_obs (phys j)).2)⟩

/-- Any three same-record, positive physical circuits contain two identical parameter multisets.
    Baselines, both resistor labels, all finite pole multiplicities and the reduced degree are free. -/
theorem at_most_two (A B D : Fin 3 → Branch) (d : Fin 3 → ℝ)
    (phys : ∀ i, Physical (A i) (B i) (D i))
    (same : ∀ i, Same (d 0) (A 0) (B 0) (D 0) (d i) (A i) (B i) (D i)) :
    ∃ i j : Fin 3, i≠j ∧ d i=d j ∧ bag (A i) (B i) (D i)=bag (A j) (B j) (D j) :=
  at_most_two_distinct_denominators A B D d (fun i => (phys i).distinct) same

/-- The upper bound is achieved at every chosen positive baseline. -/
theorem two_attained (d : ℝ) : ∃ A B D U V : Branch, Nonempty (Physical A B D) ∧
    Nonempty (Physical U V D) ∧ Same d A B D d U V D ∧ bag A B D≠bag U V D := by
  obtain ⟨e⟩ := Octic.circuit_pair_exists
  obtain ⟨hq,qp,ps⟩ := e.positives
  have hp := hq.trans qp
  have rootsA : e.A.val e.p=0 := by rw [e.splitA]; ring
  have rootsV : e.V.val e.q=0 := by rw [e.splitV]; ring
  have rootsU : e.U.val e.p=0 := by rw [e.splitU]; ring
  have rootsB : e.B.val e.q=0 := by rw [e.splitB]; ring
  obtain ⟨ha,hv,hu,hb⟩ := e.conductances
  obtain ⟨wa,wv,wu,wb⟩ := e.weights
  have wd : 0<nominalD.b := by norm_num [nominalD]
  exact ⟨e.A,e.V,nominalD,e.U,e.B,
    ⟨⟨⟨e.p,e.q,e.s,hp,hq,hp.trans ps,qp.ne',ps.ne,(qp.trans ps).ne,rootsA,rootsV,e.pureRoot⟩,
      ha,hv,rfl,wa,wv,wd⟩⟩,
    ⟨⟨⟨e.p,e.q,e.s,hp,hq,hp.trans ps,qp.ne',ps.ne,(qp.trans ps).ne,rootsU,rootsB,e.pureRoot⟩,
      hu,hb,rfl,wu,wb,wd⟩⟩,e.sameImpedance d,e.unequal⟩

end
end ChemProofs.CPERecovery.Global

#print axioms ChemProofs.CPERecovery.Global.baseline_and_pure_unique_distinct_denominators
