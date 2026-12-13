module

public import ChemProofs.CPEOcticCriterion
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! The converse construction from the proposed denominators alone. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation
open Polynomial
open scoped Polynomial
open Collision
open Collision.DoubleCancellation (PhysicalPoleTest physical_pole_test_iff)
noncomputable section

private theorem regular {A V : Branch} {p q : ℝ} (l : Layout A V p q) {F : ℝ[X]}
    (hp : F.eval p≠0) (hq : F.eval q≠0) (hs : F.eval (-l.shared)≠0)
    (ha : F.eval (-l.extraA)≠0) (hb : F.eval (-l.extraB)≠0) : IsCoprime F l.quintic :=
  ((coprime_linear_of_eval hp).mul_right (coprime_linear_of_eval hq)).mul_right
    (((coprime_linear_of_eval hs).mul_right (coprime_linear_of_eval ha)).mul_right (coprime_linear_of_eval hb))

/-- Every positive choice of the two weights keeps this outer shared root
    visible. No tuning of their ratio is needed to obtain degree eight. -/
theorem full_degree {A V D : Branch} {p q n m t s : ℝ} (d : ℝ)
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (hs : 0<s) (ps : p≠s) (qs : q≠s) (ds : D.val s=0)
    (hd : D.h=0) (wd : 0<D.b) (wa : 0<A.b) (wv : 0<V.b)
    (fa : Factors A p n t) (fv : Factors V q n m) :
    ∃ N Q, Record d A V D N Q := by
  let l : Layout A V p q := ⟨n,t,m,(ht.trans tm).trans mn,ht,ht.trans tm,fa,fv⟩
  let Q := D.P*l.quintic
  let proper := l.quadratic*D.P+C D.b*l.quintic
  have atZ (z : ℝ) : l.quadratic.eval z=A.b*(z-q)*(z+m)+V.b*(z-p)*(z+t) := l.eval_quadratic z
  have kl : IsCoprime l.quadratic l.quintic := by
    apply regular
    · rw [atZ]; simp only [sub_self,mul_zero,zero_mul,add_zero]
      exact (mul_pos (mul_pos wa (sub_pos.mpr qp)) (by linarith)).ne'
    · rw [atZ]; simp only [sub_self,mul_zero,zero_mul,zero_add]
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg wv (sub_neg.mpr qp)) (by linarith)).ne
    · change l.quadratic.eval (-n)≠0
      rw [atZ]
      exact (add_pos
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wa (by linarith)) (by linarith))
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wv (by linarith)) (by linarith))).ne'
    · change l.quadratic.eval (-t)≠0
      rw [atZ]; simp only [neg_add_cancel,mul_zero,add_zero]
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg wa (by linarith)) (by linarith)).ne
    · change l.quadratic.eval (-m)≠0
      rw [atZ]; simp only [neg_add_cancel,mul_zero,zero_add]
      exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wv (by linarith)) (by linarith)).ne'
  have dn {r : ℝ} (rpos : 0<r) : D.P.eval (-r)≠0 := by
    rw [Branch.eval_P]; exact (pure_negative D hd rpos).ne
  have dp {r : ℝ} (rpos : 0<r) (ne : r≠s) : D.P.eval r≠0 := by
    rw [Branch.eval_P]; exact fun h => ne (D.positive_unique rpos hs h ds)
  have dl := regular l (dp (hq.trans qp) ps) (dp hq qs) (dn l.hs) (dn l.ha) (dn l.hb)
  have monL : l.quintic.Monic := by unfold Layout.quintic Global.lin; monicity!
  have cm := CoprimeCubics.cubic_monic D
  refine ⟨C d*Q+X^2*proper,Q,cm.mul monL,?_,?_,?_⟩
  · change (D.P*l.quintic).natDegree=8
    rw [cm.natDegree_mul monL,CoprimeCubics.cubic_degree,l.quintic_degree]
  · have unit : IsCoprime (C D.b) D.P :=
      ⟨C D.b⁻¹,0,by simp [← C_mul,wd.ne']⟩
    have pd : IsCoprime proper D.P := by
      simpa only [proper,add_comm] using (unit.mul_left dl.symm).add_mul_right_left l.quadratic
    have pl : IsCoprime proper l.quintic := (kl.mul_left dl).add_mul_right_left (C D.b)
    have dz : D.P.eval 0≠0 := by simpa [Branch.eval_P,Branch.val] using (neg_ne_zero.mpr D.w_pos.ne')
    have nz : Q.eval 0≠0 := by
      simp only [Q,Layout.quintic,Global.lin,eval_mul,eval_sub,eval_X,eval_C,zero_sub,neg_neg]
      exact mul_ne_zero dz (mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (hq.trans qp).ne') (neg_ne_zero.mpr hq.ne'))
        (mul_ne_zero (mul_ne_zero l.hs.ne' l.ha.ne') l.hb.ne'))
    have xc : IsCoprime X Q := by simpa using (coprime_linear_of_eval nz).symm
    have good : IsCoprime (X^2*proper) Q := by
      simpa only [pow_two] using (xc.mul_left xc).mul_left (pd.mul_right pl)
    simpa only [add_comm] using good.add_mul_right_left (C d)
  · unfold den num
    rw [Global.RealPair.as_poly _ fa,Global.RealPair.as_poly _ fv]
    simp only [Q,proper,Layout.quintic,Layout.quadratic,l]
    ring

/-- Finite tests on the four monic cubics only. They recover the exponent and test the shift. -/
def PoleTests (p q n m t : ℝ) : Prop :=
  PhysicalPoleTest p n t ∧ PhysicalPoleTest q n m ∧ PhysicalPoleTest p n m ∧ PhysicalPoleTest q m t

/-- With the first circuit fixed, only the two proposed cubics and the measured
    weight ratio need testing. The equation is cross-multiplied with positive factors. -/
theorem competitor_iff {p q n m t : ℝ} {A V D : Branch} (d : ℝ)
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (wa : 0<A.b) (ha : 0<A.h) (hd : D.h=0) (fa : Factors A p n t) (fv : Factors V q n m) :
    (PhysicalPoleTest p n m ∧ PhysicalPoleTest q m t ∧
      A.b*((q+n)*(m-t))=V.b*((p+t)*(n-t))) ↔
    ∃ U B : Branch, 0<U.h ∧ 0<B.h ∧ 0<U.b ∧ 0<B.b ∧ Factors U p n m ∧ Factors B q m t ∧
      Same d A V D d U B D ∧ bag A V D≠bag U B D := by
  have pos := mul_pos (add_pos (hq.trans qp) ht) (sub_pos.mpr (tm.trans mn))
  constructor
  · rintro ⟨ut,bt,ratio⟩
    let k := A.b/((p+t)*(n-t))
    have kp : 0<k := div_pos wa pos
    have aa : A.b=k*((p+t)*(n-t)) := (div_mul_cancel₀ _ pos.ne').symm
    have vv : V.b=k*((q+n)*(m-t)) := by
      apply mul_right_cancel₀ pos.ne'
      rw [aa] at ratio
      linear_combination -ratio
    obtain ⟨U,hu,uu,fu⟩ := (physical_pole_test_iff _ _ _ (k*((p+m)*(n-t)))).mp ut
    obtain ⟨B,hb,bb,fb⟩ := (physical_pole_test_iff _ _ _ (k*((q+t)*(m-t)))).mp bt
    refine ⟨U,B,hu,hb,?_,?_,fu,fb,
      (full_exchange_iff d hq qp ht tm mn wa fa fv fu fb).mpr ⟨k,kp,aa,vv,uu,bb⟩,
      different_of_factors hq qp ht tm mn ha hd fa fu fb⟩
    · rw [uu]; exact mul_pos kp (mul_pos (add_pos (hq.trans qp) (ht.trans tm)) (sub_pos.mpr (tm.trans mn)))
    · rw [bb]; exact mul_pos kp (mul_pos (add_pos hq ht) (sub_pos.mpr tm))
  · rintro ⟨U,B,hu,hb,_,_,fu,fb,h,_⟩
    obtain ⟨k,_,aa,vv,_,_⟩ := (full_exchange_iff d hq qp ht tm mn wa fa fv fu fb).mp h
    exact ⟨(physical_pole_test_iff _ _ _ U.b).mpr ⟨U,hu,rfl,fu⟩,
      (physical_pole_test_iff _ _ _ B.b).mpr ⟨B,hb,rfl,fb⟩,by rw [aa,vv]; ring⟩

/-- At every prescribed positive weight scale, these tests are equivalent to the
    existence of two distinct positive circuits, an identical complete impedance,
    and a reduced monic octic. The common pure branch and baseline are arbitrary. -/
theorem denominators_iff {p q n m t s k : ℝ} (D : Branch) (d : ℝ)
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n) (scale : 0<k)
    (hd : D.h=0) (wd : 0<D.b) (hs : 0<s) (ds : D.val s=0) (ps : p≠s) (qs : q≠s) :
    PoleTests p q n m t ↔ ∃ (A V U B : Branch) (N Q : ℝ[X]),
      0<A.h ∧ 0<V.h ∧ 0<U.h ∧ 0<B.h ∧
      Factors A p n t ∧ Factors V q n m ∧ Factors U p n m ∧ Factors B q m t ∧
      A.b=k*((p+t)*(n-t)) ∧ V.b=k*((q+n)*(m-t)) ∧
      U.b=k*((p+m)*(n-t)) ∧ B.b=k*((q+t)*(m-t)) ∧
      Same d A V D d U B D ∧ bag A V D≠bag U B D ∧ Record d A V D N Q := by
  constructor
  · rintro ⟨a,v,u,b⟩
    obtain ⟨A,ha,aa,fa⟩ := (physical_pole_test_iff _ _ _ (k*((p+t)*(n-t)))).mp a
    obtain ⟨V,hv,vv,fv⟩ := (physical_pole_test_iff _ _ _ (k*((q+n)*(m-t)))).mp v
    obtain ⟨U,hu,uu,fu⟩ := (physical_pole_test_iff _ _ _ (k*((p+m)*(n-t)))).mp u
    obtain ⟨B,hb,bb,fb⟩ := (physical_pole_test_iff _ _ _ (k*((q+t)*(m-t)))).mp b
    have wa : 0<A.b := by
      rw [aa]; exact mul_pos scale (mul_pos (add_pos (hq.trans qp) ht) (sub_pos.mpr (tm.trans mn)))
    have wv : 0<V.b := by
      rw [vv]; exact mul_pos scale (mul_pos (add_pos hq ((ht.trans tm).trans mn)) (sub_pos.mpr tm))
    obtain ⟨N,Q,obs⟩ := full_degree d hq qp ht tm mn hs ps qs ds hd wd wa wv fa fv
    exact ⟨A,V,U,B,N,Q,ha,hv,hu,hb,fa,fv,fu,fb,aa,vv,uu,bb,
      (full_exchange_iff d hq qp ht tm mn wa fa fv fu fb).mpr ⟨k,scale,aa,vv,uu,bb⟩,
      different_of_factors hq qp ht tm mn ha hd fa fu fb,obs⟩
  · rintro ⟨A,V,U,B,N,Q,ha,hv,hu,hb,fa,fv,fu,fb,_⟩
    exact ⟨(physical_pole_test_iff _ _ _ A.b).mpr ⟨A,ha,rfl,fa⟩,
      (physical_pole_test_iff _ _ _ V.b).mpr ⟨V,hv,rfl,fv⟩,
      (physical_pole_test_iff _ _ _ U.b).mpr ⟨U,hu,rfl,fu⟩,
      (physical_pole_test_iff _ _ _ B.b).mpr ⟨B,hb,rfl,fb⟩⟩

/-- Strict physical-domain conditions of the two-exponent construction. -/
structure PencilDomain (c x : ℝ) : Prop where
  cRange : 0<c ∧ c<1
  xRange : 0<x ∧ x<1
  deltaNeg : Pencil.delta c x<0
  kPos : 0<Pencil.K c x
  discPos : 0<Pencil.disc c x
  vPos : 0<Pencil.V c x
  low : 0<Pencil.t c x
  middle : Pencil.t c x<Pencil.m c x
  high : Pencil.m c x<Pencil.n c x
  positive : 0<Pencil.q c x ∧ Pencil.q c x<Pencil.p c x
  gRange : 0<Pencil.g c x ∧ Pencil.g c x<1
  yRange : 0<Pencil.y c x ∧ Pencil.y c x<1
  shifts : 0<c+Pencil.n c x+Pencil.t c x-Pencil.p c x ∧
    0<Pencil.g c x+Pencil.n c x+Pencil.m c x-Pencil.q c x ∧
    0<x+Pencil.n c x+Pencil.m c x-Pencil.p c x ∧
    0<Pencil.y c x+Pencil.m c x+Pencil.t c x-Pencil.q c x

private theorem physical_test_of_compatible {a r j k : ℝ} (bounds : 0 < a ∧ a < 1)
    (shift : 0 < a + j + k - r) (fit : Compatible a r j k) : PhysicalPoleTest r j k :=
  (physical_pole_test_iff r j k 1).mpr
    ⟨mkBranch a r j k 1 bounds.1 bounds.2,shift,rfl,mk_val bounds.1 bounds.2 fit⟩

/-- On the explicit physical domain, a single scalar equation is exactly the test
    on all four denominators used by denominators_iff. -/
theorem residual_iff_denominators {c x : ℝ} (h : PencilDomain c x) :
    Pencil.residual c x=0 ↔ PoleTests (Pencil.p c x) (Pencil.q c x)
      (Pencil.n c x) (Pencil.m c x) (Pencil.t c x) := by
  constructor
  · intro zero
    have sm : 0<Pencil.S c x := add_pos ((h.low.trans h.middle).trans h.high) (h.low.trans h.middle)
    obtain ⟨a,u,v,b⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 sm h.discPos.le h.vPos zero
    exact ⟨physical_test_of_compatible h.cRange h.shifts.1 a,
      physical_test_of_compatible h.gRange h.shifts.2.1 v,
      physical_test_of_compatible h.xRange h.shifts.2.2.1 u,
      physical_test_of_compatible h.yRange h.shifts.2.2.2 b⟩
  · rintro ⟨_,_,_,last⟩
    have coeff : 2*Pencil.V c x=Pencil.y c x*(1-Pencil.y c x) := last.2.2.2.1
    unfold Pencil.residual Collision.v
    linear_combination -coeff/2

end
end ChemProofs.CPERecovery.Octic.Observation
