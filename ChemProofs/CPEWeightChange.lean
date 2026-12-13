module

public import ChemProofs.CPERepeatedPole
public import ChemProofs.CPEOcticDegree
import Mathlib.Tactic.LinearCombination

/-! The Section 6 weight change keeps the same monic reduced denominator
    and destroys all ambiguity. The proof works for every outer layout. -/
@[expose] public section
set_option maxHeartbeats 800000
namespace ChemProofs.CPERecovery.Octic
open Collision (mkBranch mk_val)
noncomputable section

structure Calibrated (e : CircuitPair) : Prop where
  half : e.A.a=1/2
  band : e.U.a ∈ Set.Icc left right
  zero : residual e.U.a=0
  cp : e.p=p e.U.a
  cq : e.q=q e.U.a
  cn : e.n=n e.U.a
  cm : e.m=m e.U.a
  ct : e.t=t e.U.a
  cg : e.V.a=g e.U.a
  cy : e.B.a=y e.U.a
  ha : e.A.h=e.A.a+e.n+e.t-e.p
  hv : e.V.h=e.V.a+e.n+e.m-e.q
  hu : e.U.h=e.U.a+e.n+e.m-e.p
  hb : e.B.h=e.B.a+e.m+e.t-e.q
  wa : e.A.b=(e.p+e.t)*(e.n-e.t)
  wv : e.V.b=(e.q+e.n)*(e.m-e.t)
  wu : e.U.b=(e.p+e.m)*(e.n-e.t)
  wb : e.B.b=(e.q+e.t)*(e.m-e.t)

theorem table_data : ∃ e : CircuitPair, Calibrated e := by
  obtain ⟨x,hx,hz⟩ := root_exists
  have C := controls hx
  obtain ⟨a,u,v,b⟩ := Collision.Pencil.forward C.deltaNeg.ne C.kPos
    (show 0<x by linarith [C.xBand.1]) C.sPos C.discPos.le C.vPos hz
  obtain ⟨r,rr,zr⟩ := Collision.pure_pos_root
  obtain ⟨p1,p2⟩ := C.pBand
  obtain ⟨q1,q2⟩ := C.qBand
  obtain ⟨t1,t2⟩ := C.tBand
  obtain ⟨n1,n2⟩ := C.nBand
  obtain ⟨m1,m2⟩ := C.mBand
  have c0 : 0<firstOrder := by norm_num [firstOrder]
  have c1 : firstOrder<1 := by norm_num [firstOrder]
  have x0 : 0<x := by linarith [C.xBand.1]
  have x1 : x<1 := by linarith [C.xBand.2]
  have g0 : 0<g x := by linarith [C.gBand.1]
  have g1 : g x<1 := by linarith [C.gBand.2]
  have y0 : 0<y x := by linarith [C.yBand.1]
  have y1 : y x<1 := by linarith [C.yBand.2]
  let A := mkBranch firstOrder (p x) (n x) (t x) ((p x+t x)*(n x-t x)) c0 c1
  let V := mkBranch (g x) (q x) (n x) (m x) ((q x+n x)*(m x-t x)) g0 g1
  let U := mkBranch x (p x) (n x) (m x) ((p x+m x)*(n x-t x)) x0 x1
  let B := mkBranch (y x) (q x) (m x) (t x) ((q x+t x)*(m x-t x)) y0 y1
  have fa : Observation.Factors A (p x) (n x) (t x) := mk_val c0 c1 a
  have fv : Observation.Factors V (q x) (n x) (m x) := mk_val g0 g1 v
  have fu : Observation.Factors U (p x) (n x) (m x) := mk_val x0 x1 u
  have fb : Observation.Factors B (q x) (m x) (t x) := mk_val y0 y1 b
  have cond : 0<A.h ∧ 0<V.h ∧ 0<U.h ∧ 0<B.h := by
    dsimp [A,V,U,B,mkBranch]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have weights : 0<A.b ∧ 0<V.b ∧ 0<U.b ∧ 0<B.b := by
    dsimp [A,V,U,B,mkBranch]
    refine ⟨mul_pos ?_ ?_,mul_pos ?_ ?_,mul_pos ?_ ?_,mul_pos ?_ ?_⟩ <;> linarith
  have hq : 0<q x := by linarith
  have qp : q x<p x := by linarith
  have ht : 0<t x := by linarith
  have tm : t x<m x := by linarith
  have mn : m x<n x := by linarith
  exact ⟨⟨A,V,U,B,p x,q x,r,n x,m x,t x,⟨hq,qp,by linarith [rr.1]⟩,
    ⟨ht,tm,mn⟩,zr,cond,weights,fa,fv,fu,fb,
    Observation.different_of_factors hq qp ht tm mn cond.1 rfl fa fu fb,
    fun d => exchange fa fv fu fb rfl rfl rfl rfl d⟩,rfl,hx,hz,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Retain the exact half-order, the isolating interval for the second
    exponent and the unit weight scale when packaging the Table 2 witness. -/
theorem table_pair : ∃ e : CircuitPair, e.A.a=1/2 ∧ e.U.a ∈ Set.Icc left right ∧
    e.A.b=(e.p+e.t)*(e.n-e.t) ∧ e.V.b=(e.q+e.n)*(e.m-e.t) ∧
    e.U.b=(e.p+e.m)*(e.n-e.t) ∧ e.B.b=(e.q+e.t)*(e.m-e.t) := by
  obtain ⟨e,h⟩ := table_data
  exact ⟨e,h.half,h.band,h.wa,h.wv,h.wu,h.wb⟩

end
end ChemProofs.CPERecovery.Octic

namespace ChemProofs.CPERecovery.Model.Network
open Signal Octic.Observation Polynomial
open scoped Polynomial
noncomputable section

private theorem hit {A : Branch} {p n t x : ℝ} (hp : 0<p) (hx : 0<x)
    (f : Factors A p n t) (z : A.val (-x)=0) : x=n ∨ x=t := by
  rw [f] at z
  rcases mul_eq_zero.mp z with a|a
  · exact Or.inl (by rcases mul_eq_zero.mp a with b|b <;> linarith)
  · exact Or.inr (by linarith)

private theorem outer_ratio {A V U B : Branch} {p q n m t : ℝ}
    (hq : 0<q) (qp : q<p) (_ht : 0<t) (tm : t<m) (mn : m<n)
    (fa : Factors A p n t) (fv : Factors V q n m)
    (g : Generated A V U B p q ∨ Generated U B A V p q) :
    A.b*((q+n)*(m-t)) = V.b*((p+t)*(n-t)) := by
  have hp := hq.trans qp
  have shared (x : ℝ) (hx : 0<x) (a : A.val (-x)=0) (v : V.val (-x)=0) : x=n := by
    rcases hit hp hx fa a with e|e
    · exact e
    rcases hit hq hx fv v with k|k
    · exact k
    · linarith only [tm,e,k]
  rcases g with g|g
  · obtain ⟨_,_,_,_,_,_,_,_,_,zt,ztm,zmn,aa,vv,_,_,k,_,wa,wv,_,_⟩ := g
    have kn := shared _ ((zt.trans ztm).trans zmn) (by rw [aa]; ring) (by rw [vv]; ring)
    have kt := (hit hp zt fa (by rw [aa]; ring)).resolve_left
      (fun e => (ztm.trans zmn).ne (e.trans kn.symm))
    have km := (hit hq (zt.trans ztm) fv (by rw [vv]; ring)).resolve_left
      (fun e => zmn.ne (e.trans kn.symm))
    rw [wa,wv,kn,km,kt]
    ring
  · obtain ⟨_,_,_,_,_,_,_,_,_,zt,ztm,zmn,_,_,aa,vv,_⟩ := g
    have km := shared _ (zt.trans ztm) (by rw [aa]; ring) (by rw [vv]; ring)
    rcases hit hp ((zt.trans ztm).trans zmn) fa (by rw [aa]; ring) with e|e <;>
      linarith only [e,km,zmn,tm,mn]

variable (s : Step) (I : Network)

theorem wrong_ratio_unique {p q r n m t : ℝ}
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (hr : 0<r) (pr : p≠r) (qr : q≠r) (dr : (I.D s).val r=0)
    (fa : Factors (I.A s) p n t) (fv : Factors (I.B s) q n m)
    (bad : (I.A s).b*((q+n)*(m-t)) ≠ (I.B s).b*((p+t)*(n-t))) :
    ∃ N, FitsTrace 8 N (product8 (I.D s) p q n m t) (I.output s pulse) ∧
      ∀ J : Network, I.output s pulse = J.output s pulse → I.Equivalent J := by
  obtain ⟨N,Q,o⟩ := full_degree I.d hq qp ht tm mn hr pr qr dr rfl
    (I.pureCPE.weight_pos s) (I.first.cpe.weight_pos s) (I.second.cpe.weight_pos s) fa fv
  have obs := (I.record_iff s).mpr o
  refine ⟨N,by rw [← product_eq o fa fv]; exact obs,?_⟩
  intro J same
  let P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s) :=
    ⟨p,q,r,hq.trans qp,hq,hr,qp.ne',pr,qr,by rw [fa]; ring,by rw [fv]; ring,dr⟩
  have pos := I.visible_three s obs ⟨P,qp⟩
  obtain ⟨K,⟨T,kt⟩,eq,partsK,_⟩ := J.sort s (N:=N) (k:=8) (same ▸ obs) pos
  have sameK := same.trans eq.symm
  by_contra h
  have diff : ¬ I.Equivalent K := (I.diff_iff s K sameK).mpr
    (fun e => (I.diff_iff s J same).mp h (e.trans partsK))
  have g := ((I.exchange_iff s K obs P qp T kt).mp ⟨sameK,diff⟩).2.2
  exact bad (outer_ratio hq qp ht tm mn fa fv g)

/-- The first two circuits are distinct fits. In the third, only the high
    branch weight changes in normalized coordinates. Q is exactly the same. -/
theorem doubled {d : ℝ} (hd : 0<d) (e : Octic.CircuitPair) :
    ∃ (K L M : Network) (N N' Q : ℝ[X]),
      K.d=d ∧ M.d=d ∧ K.A s=e.A ∧ K.B s=e.V ∧ K.D s=nominalD ∧
      L.A s=e.U ∧ L.B s=e.B ∧
      M.A s={e.A with b := 2*e.A.b} ∧ M.B s=e.V ∧ M.D s=nominalD ∧
      FitsTrace 8 N Q (K.output s pulse) ∧ FitsTrace 8 N' Q (M.output s pulse) ∧
      K.output s pulse = L.output s pulse ∧ ¬ K.Equivalent L ∧
      ∀ J : Network, M.output s pulse = J.output s pulse → M.Equivalent J := by
  obtain ⟨hq,qp,pr⟩ := e.positives
  obtain ⟨ht,tm,mn⟩ := e.negatives
  obtain ⟨ha,hv,hu,hb⟩ := e.conductances
  obtain ⟨wa,wv,wu,wb⟩ := e.weights
  have wd : 0<nominalD.b := by norm_num [nominalD]
  let a : Branch := {e.A with b := 2*e.A.b}
  obtain ⟨K,k,ka,kv,kd⟩ := realize s hd ha hv (a:=e.A) (c:=nominalD) rfl wa wv wd
  obtain ⟨L,l,lu,lb,ld⟩ := realize s hd hu hb (c:=nominalD) rfl wu wb wd
  obtain ⟨M,m,ma,mv,md⟩ := realize s hd (a:=a) ha hv (c:=nominalD) rfl (mul_pos two_pos wa) wv wd
  have same : K.output s pulse = L.output s pulse := by
    rw [impulse_iff,same_iff,k,l,ka,kv,kd,lu,lb,ld]
    exact e.sameImpedance d
  have ne : ¬ K.Equivalent L := by
    rw [diff_iff s K L same]
    unfold parts
    rw [ka,kv,kd,lu,lb,ld]
    exact e.unequal
  obtain ⟨k₀,_,x,y,_,_⟩ :=
    (Octic.full_exchange_iff d hq qp ht tm mn wa e.splitA e.splitV e.splitU e.splitB
      (D:=nominalD)).mp (e.sameImpedance d)
  have bad : (M.A s).b*((e.q+e.n)*(e.m-e.t)) ≠ (M.B s).b*((e.p+e.t)*(e.n-e.t)) := by
    rw [ma,mv]
    change 2*e.A.b*_ ≠ _
    have ratio : e.A.b*((e.q+e.n)*(e.m-e.t))=e.V.b*((e.p+e.t)*(e.n-e.t)) := by
      rw [x,y]; ring
    have pos := mul_pos wa (mul_pos (add_pos hq ((ht.trans tm).trans mn)) (sub_pos.mpr tm))
    intro eq
    linarith only [ratio,pos,eq]
  obtain ⟨N',obs',uniq⟩ := M.wrong_ratio_unique s hq qp ht tm mn ((hq.trans qp).trans pr)
    pr.ne (qp.trans pr).ne (by rw [md]; exact e.pureRoot)
    (by rw [ma]; exact e.splitA) (by rw [mv]; exact e.splitV) bad
  obtain ⟨N,Q,o⟩ := Octic.reduced_degree e d
  have recordK : Record d e.A e.V nominalD N Q := ⟨o.1,o.2.1,o.2.2.1,o.2.2.2⟩
  refine ⟨K,L,M,N,N',Q,k,m,ka,kv,kd,lu,lb,ma,mv,md,?_,?_,same,ne,uniq⟩
  · rw [record_iff,k,ka,kv,kd]; exact recordK
  · rw [product_eq recordK e.splitA e.splitV,← md]
    exact obs'

end
end ChemProofs.CPERecovery.Model.Network
