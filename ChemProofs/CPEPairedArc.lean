module

public import ChemProofs.CPEPhysicalArcs
import Mathlib.Tactic.LinearCombination

/-! The decreasing arc for the two higher-pole exponents of a *single
    ambiguous record*, without assuming the algebraic parameterization. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Octic.Observation Collision Cert
noncomputable section

variable (s : Step)

def Paired (d c x : ℝ) : Prop :=
  x<c ∧ ∃ (K L : Network) (N Q : Polynomial ℝ),
    K.d=d ∧ K.first.cpe.a=c ∧ L.first.cpe.a=x ∧ K.Labelled s ∧ L.Labelled s ∧
    FitsTrace 8 N Q (K.output s pulse) ∧
    K.output s pulse=L.output s pulse ∧ ¬ K.Equivalent L

private theorem positive_shift {A : Branch} {p j k : ℝ} (h : 0<A.h) (f : Factors A p j k) :
    0<A.a+j+k-p := by
  have eq : A.h=A.a+j+k-p := by
    have u := f 1
    have v := f (-1)
    have w := f 0
    unfold Branch.val Branch.e at u v w
    linear_combination u/2+v/2-w
  exact eq ▸ h

private theorem order_in_domain {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) :
    x<c := by
  have sm : 0<Pencil.S c x := add_pos ((h.low.trans h.middle).trans h.high) (h.low.trans h.middle)
  obtain ⟨a,u,v,b⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 sm h.discPos.le h.vPos zero
  exact (Octic.exponent_order h.positive.1 h.positive.2 h.low h.middle h.high h.cRange
    h.xRange h.gRange h.yRange a u v b).2.2.1

private theorem generated_domain {A V U B : Branch} {p q : ℝ}
    (hq : 0<q) (qp : q<p) (a : 0<A.h) (v : 0<V.h) (u : 0<U.h) (b : 0<B.h)
    (g : Generated A V U B p q) :
    PencilDomain A.a U.a ∧ Pencil.residual A.a U.a=0 := by
  obtain ⟨dn,kp,dp,vp,pp,qq,gg,yy,z,ht,tm,mn,fa,fv,fu,fb,_⟩ := g
  refine ⟨⟨⟨A.ha,A.ha'⟩,⟨U.ha,U.ha'⟩,dn,kp,dp,vp,ht,tm,mn,?_,?_,?_,?_⟩,z⟩
  · rw [pp,qq]; exact ⟨hq,qp⟩
  · rw [gg]; exact ⟨V.ha,V.ha'⟩
  · rw [yy]; exact ⟨B.ha,B.ha'⟩
  · rw [pp,qq,gg,yy]
    exact ⟨positive_shift a fa,positive_shift v fv,positive_shift u fu,positive_shift b fb⟩

set_option maxHeartbeats 800000 in
theorem paired_iff {d : ℝ} (hd : 0<d) (c x : ℝ) :
    Paired s d c x ↔ PencilDomain c x ∧ Pencil.residual c x=0 := by
  constructor
  · rintro ⟨lt,K,L,N,Q,_,rfl,rfl,⟨P,hp⟩,⟨T,ht⟩,o,h,ne⟩
    obtain ⟨_,_,g|g⟩ := (K.exchange_iff s L o P hp T ht).mp ⟨h,ne⟩
    · exact generated_domain P.hq hp (K.first.shift_pos s) (K.second.shift_pos s)
        (L.first.shift_pos s) (L.second.shift_pos s) g
    · obtain ⟨dom,z⟩ := generated_domain (A:=L.A s) (V:=L.B s) (U:=K.A s) (B:=K.B s)
        P.hq hp (L.first.shift_pos s) (L.second.shift_pos s)
        (K.first.shift_pos s) (K.second.shift_pos s) g
      exact (lt.asymm (order_in_domain dom z)).elim
  rintro ⟨h,z⟩
  let p := Pencil.p c x
  let q := Pencil.q c x
  let n := Pencil.n c x
  let m := Pencil.m c x
  let t := Pencil.t c x
  have sm : 0<Pencil.S c x := add_pos ((h.low.trans h.middle).trans h.high) (h.low.trans h.middle)
  obtain ⟨a,u,v,b⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 sm h.discPos.le h.vPos z
  let A := mkBranch c p n t ((p+t)*(n-t)) h.cRange.1 h.cRange.2
  let U := mkBranch x p n m ((p+m)*(n-t)) h.xRange.1 h.xRange.2
  let V := mkBranch (Pencil.g c x) q n m ((q+n)*(m-t)) h.gRange.1 h.gRange.2
  let B := mkBranch (Pencil.y c x) q m t ((q+t)*(m-t)) h.yRange.1 h.yRange.2
  have fa : Factors A p n t := mk_val h.cRange.1 h.cRange.2 a
  have fu : Factors U p n m := mk_val h.xRange.1 h.xRange.2 u
  have fv : Factors V q n m := mk_val h.gRange.1 h.gRange.2 v
  have fb : Factors B q m t := mk_val h.yRange.1 h.yRange.2 b
  obtain ⟨ha,hv,hu,hb⟩ := h.shifts
  obtain ⟨hq,qp⟩ := h.positive
  have hp := hq.trans qp
  have hm := h.low.trans h.middle
  have nt := sub_pos.mpr (h.middle.trans h.high)
  have mt := sub_pos.mpr h.middle
  have wa : 0<A.b := mul_pos (add_pos hp h.low) nt
  have wv : 0<V.b := mul_pos (add_pos hq (hm.trans h.high)) mt
  have wu : 0<U.b := mul_pos (add_pos hp hm) nt
  have wb : 0<B.b := mul_pos (add_pos hq h.low) mt
  obtain ⟨D,r,dd,db,⟨hr,rq⟩,dr⟩ := Own.pure_below hq
  have wd : 0<D.b := by rw [db]; norm_num
  obtain ⟨K,k,ka,kv,kd⟩ := realize s hd (a:=A) (b:=V) ha hv dd wa wv wd
  obtain ⟨L,l,lu,lb,ld⟩ := realize s hd (a:=U) (b:=B) hu hb dd wu wb wd
  have pr := (rq.trans qp).ne'
  have qr := rq.ne'
  obtain ⟨N,Q,o⟩ := full_degree d hq qp h.low h.middle h.high hr pr qr dr dd wd wa wv fa fv
  have eq : K.output s pulse=L.output s pulse := by
    rw [impulse_iff,same_iff,k,l,ka,kv,kd,lu,lb,ld]
    exact (Octic.full_exchange_iff d hq qp h.low h.middle h.high wa fa fv fu fb).mpr
      ⟨1,one_pos,(one_mul _).symm,(one_mul _).symm,(one_mul _).symm,(one_mul _).symm⟩
  refine ⟨order_in_domain h z,K,L,N,Q,k,congrArg Branch.a ka,congrArg Branch.a lu,?_,?_,?_,eq,?_⟩
  · unfold Labelled
    rw [ka,kv,kd]
    exact ⟨⟨p,q,r,hp,hq,hr,qp.ne',pr,qr,by rw [fa]; ring,by rw [fv]; ring,dr⟩,qp⟩
  · unfold Labelled
    rw [lu,lb,ld]
    exact ⟨⟨p,q,r,hp,hq,hr,qp.ne',pr,qr,by rw [fu]; ring,by rw [fb]; ring,dr⟩,qp⟩
  · rw [record_iff,k,ka,kv,kd]; exact o
  · rw [diff_iff s K L eq]
    unfold parts
    rw [ka,kv,kd,lu,lb,ld]
    exact different_of_factors hq qp h.low h.middle h.high ha dd fa fu fb

theorem paired_arc {d : ℝ} (hd : 0<d) :
    ∃ l r xr, Endpoints certifiedEnclosure l r xr ∧
      (∀ c x, Paired s d c x ↔ c ∈ Set.Ioo l r ∧ x=certifiedEnclosure.X c) ∧
      (∀ c ∈ Set.Ioo l r, AnalyticAt ℝ certifiedEnclosure.X c) ∧
      StrictAntiOn certifiedEnclosure.X parameterInterval := by
  obtain ⟨l,r,xr,e,graph,analytic,_⟩ := physical_distribution
  exact ⟨l,r,xr,e,fun c x => (paired_iff s hd c x).trans (graph c x),analytic,branch_directions.1⟩

end
end ChemProofs.CPERecovery.Model.Network
