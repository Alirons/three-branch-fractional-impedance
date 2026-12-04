module

public import ChemProofs.CPEGlobalCount
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Removing the pure CPE from an arbitrary reduced degree-eight observation. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation
open Polynomial
open scoped Polynomial
noncomputable section

/-- The measured fraction is the complete impedance, including the baseline and the factor X². -/
structure Record (d : ℝ) (A B D : Branch) (N Q : ℝ[X]) : Prop where
  monic : Q.Monic
  degree : Q.natDegree = 8
  reduced : IsCoprime N Q
  represents : (C d * den A B D + X^2 * num A B D) * Q = N * den A B D

structure Layout (A B : Branch) (p q : ℝ) where
  shared : ℝ
  extraA : ℝ
  extraB : ℝ
  hs : 0 < shared
  ha : 0 < extraA
  hb : 0 < extraB
  left : ∀ z, A.val z = (z-p)*(z+shared)*(z+extraA)
  right : ∀ z, B.val z = (z-q)*(z+shared)*(z+extraB)

namespace Layout
variable {A B : Branch} {p q : ℝ} (l : Layout A B p q)

def quintic : ℝ[X] :=
  Global.lin p * Global.lin q *
    (Global.lin (-l.shared) * Global.lin (-l.extraA) * Global.lin (-l.extraB))

def quadratic : ℝ[X] :=
  C A.b * Global.lin q * Global.lin (-l.extraB) +
    C B.b * Global.lin p * Global.lin (-l.extraA)

theorem quintic_degree : l.quintic.natDegree = 5 := by unfold quintic Global.lin; compute_degree!

theorem eval_quadratic (z : ℝ) : l.quadratic.eval z =
    A.b*(z-q)*(z+l.extraB) + B.b*(z-p)*(z+l.extraA) := by simp [quadratic,Global.lin]

theorem distinct_extras (red : IsCoprime l.quadratic l.quintic) : l.extraA ≠ l.extraB := by
  intro h
  obtain ⟨s,t,eqn⟩ := red
  have atPole := congrArg (fun f : ℝ[X] => f.eval (-l.extraB)) eqn
  simp [l.eval_quadratic,quintic,Global.lin,h] at atPole

end Layout

private theorem linear_loss {d : ℝ} {A B D : Branch} {N Q : ℝ[X]}
    (o : Record d A B D N Q) :
    ∃ z : ℝ, den A B D = Q * Global.lin z ∧
      C d * den A B D + X^2 * num A B D = N * Global.lin z := by
  let F := C d * den A B D + X^2 * num A B D
  have recEq : F * Q = N * den A B D := o.represents
  obtain ⟨j,hj⟩ := o.reduced.symm.dvd_of_dvd_mul_left
    (show Q ∣ N * den A B D from ⟨F,recEq.symm.trans (mul_comm _ _)⟩)
  have mon := (CoprimeCubics.cubic_monic A).mul
    ((CoprimeCubics.cubic_monic B).mul (CoprimeCubics.cubic_monic D))
  have jm : j.Monic := o.monic.of_mul_monic_left (hj ▸ (show (den A B D).Monic from mon))
  have deg : (den A B D).natDegree = 9 := by
    unfold den
    rw [(CoprimeCubics.cubic_monic A).natDegree_mul
      ((CoprimeCubics.cubic_monic B).mul (CoprimeCubics.cubic_monic D)),
      (CoprimeCubics.cubic_monic B).natDegree_mul (CoprimeCubics.cubic_monic D),
      CoprimeCubics.cubic_degree A,CoprimeCubics.cubic_degree B,CoprimeCubics.cubic_degree D]
  rw [hj,o.monic.natDegree_mul jm,o.degree] at deg
  have lin : j = Global.lin (-(j.coeff 0)) := by
    simpa [Global.lin] using jm.eq_X_add_C (by omega)
  refine ⟨-(j.coeff 0),hj.trans (congrArg (fun f => Q*f) lin),?_⟩
  change F = _
  apply mul_right_cancel₀ o.monic.ne_zero
  rw [← lin]
  rw [hj] at recEq
  linear_combination recEq

private theorem shared_zero {a b c u v w : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (denZero : a*(b*c)=0) (numZero : u*(b*c)+a*(v*c+w*b)=0) :
    (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) := by
  rcases mul_eq_zero.mp denZero with az|bc
  · have k : b*c=0 := (mul_eq_zero.mp (by simpa [az] using numZero : u*(b*c)=0)).resolve_left hu
    exact (mul_eq_zero.mp k).elim (fun bz => Or.inl ⟨az,bz⟩) (fun cz => Or.inr (Or.inl ⟨az,cz⟩))
  · rcases mul_eq_zero.mp bc with bz|cz
    · have h : a*(v*c)=0 := by simpa [bz] using numZero
      rcases mul_eq_zero.mp h with az|vc
      · exact Or.inl ⟨az,bz⟩
      · exact Or.inr (Or.inr ⟨bz,(mul_eq_zero.mp vc).resolve_left hv⟩)
    · have h : a*(w*b)=0 := by simpa [cz] using numZero
      rcases mul_eq_zero.mp h with az|wb
      · exact Or.inr (Or.inl ⟨az,cz⟩)
      · exact Or.inr (Or.inr ⟨(mul_eq_zero.mp wb).resolve_left hw,cz⟩)

private theorem lost_root {A B D : Branch} (I : Global.Physical A B D) {z : ℝ}
    (denZero : (den A B D).eval z = 0) (fullZero : z^2*(num A B D).eval z = 0) :
    z < 0 ∧ A.val z = 0 ∧ B.val z = 0 := by
  have dz : A.val z*(B.val z*D.val z)=0 := by simpa [den,Branch.eval_P] using denZero
  have nz (S : Branch) : S.val 0 ≠ 0 := by simpa [Branch.val] using (neg_ne_zero.mpr S.w_pos.ne')
  have zn : z ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (nz A) (mul_ne_zero (nz B) (nz D))) dz
  have numZero := (mul_eq_zero.mp fullZero).resolve_left (pow_ne_zero 2 zn)
  have cases := shared_zero I.wa.ne' I.wb.ne' I.wd.ne' dz
    (by simpa [num,Branch.eval_P] using numZero)
  have neg : z < 0 := by
    by_contra! nonneg
    have pos := lt_of_le_of_ne nonneg zn.symm
    rcases cases with ⟨az,bz⟩|⟨az,cz⟩|⟨bz,cz⟩
    · exact I.poles.pq ((A.positive_unique I.poles.hp pos I.poles.za az).trans
        (B.positive_unique pos I.poles.hq bz I.poles.zb))
    · exact I.poles.pr ((A.positive_unique I.poles.hp pos I.poles.za az).trans
        (D.positive_unique pos I.poles.hr cz I.poles.zd))
    · exact I.poles.qr ((B.positive_unique I.poles.hq pos I.poles.zb bz).trans
        (D.positive_unique pos I.poles.hr cz I.poles.zd))
  have dn : D.val z ≠ 0 := by
    simpa only [neg_neg] using (Collision.pure_negative D I.hd (neg_pos.mpr neg)).ne
  exact ⟨neg,cases.resolve_right (fun h => h.elim (fun k => dn k.2) (fun k => dn k.2))⟩

/-- The two polynomials below are computed after subtracting the recoverable pure branch.
    Coprimality includes a negative pole repeated within one resistive branch. -/
structure Reduced {A B : Branch} {p q : ℝ}
    (l : Layout A B p q) (base : ℝ) (pure : Branch) (observedNum observedDen : ℝ[X]) : Prop where
  denominator : observedDen = pure.P * l.quintic
  numerator : observedNum = C base * observedDen + X^2 * (l.quadratic * pure.P + C pure.b * l.quintic)
  coprime : IsCoprime l.quadratic l.quintic

/-- A monic reduced octic observation and the physical circuit supply all the
    hypotheses: neither a negative root nor its multiplicity or allocation is assumed. -/
theorem octic_to_quintic {d : ℝ} {A B D : Branch} {N Q : ℝ[X]}
    (I : Global.Physical A B D) (o : Record d A B D N Q) :
    ∃ l : Layout A B I.poles.p I.poles.q, Reduced l d D N Q := by
  obtain ⟨z,denEq,numEq⟩ := linear_loss o
  have dz : (den A B D).eval z=0 := by rw [denEq]; simp [Global.lin]
  have nz : z^2*(num A B D).eval z=0 := by
    simpa [dz,Global.lin] using congrArg (fun f : ℝ[X] => f.eval z) numEq
  obtain ⟨neg,az,bz⟩ := lost_root I dz nz
  obtain ⟨a,ha,fa,_⟩ := TwoRate.negative_other I.poles.hp (neg_pos.mpr neg) I.poles.za
    (by simpa only [neg_neg] using az)
  obtain ⟨b,hb,fb,_⟩ := TwoRate.negative_other I.poles.hq (neg_pos.mpr neg) I.poles.zb
    (by simpa only [neg_neg] using bz)
  let l : Layout A B I.poles.p I.poles.q := ⟨-z,a,b,neg_pos.mpr neg,ha,hb,fa,fb⟩
  have ap := Global.RealPair.as_poly A fa
  have bp := Global.RealPair.as_poly B fb
  simp only [neg_neg] at ap bp
  have qid : Q = D.P*l.quintic := by
    apply mul_right_cancel₀ (monic_X_sub_C z (R:=ℝ)).ne_zero
    change Q*Global.lin z = _
    rw [← denEq]
    unfold den Layout.quintic
    simp only [l,neg_neg,ap,bp]
    ring
  have nid : N = C d*Q + X^2*(l.quadratic*D.P+C D.b*l.quintic) := by
    apply mul_right_cancel₀ (monic_X_sub_C z (R:=ℝ)).ne_zero
    change N*Global.lin z = _
    rw [← numEq,qid]
    unfold den num Layout.quintic Layout.quadratic
    simp only [l,neg_neg,ap,bp]
    ring
  refine ⟨l,qid,nid,?_⟩
  obtain ⟨u,v,bez⟩ := o.reduced
  refine ⟨u*X^2*D.P,u*C d*D.P+u*X^2*C D.b+v*D.P,?_⟩
  rw [nid,qid] at bez
  linear_combination bez

end
end ChemProofs.CPERecovery.Octic.Observation
