module

public import ChemProofs.CPECoprimeCubics
public import ChemProofs.CPEPureIdentification
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-! Full-degree three-branch GL impedances identify every nonzero weight. -/

@[expose] public section
namespace ChemProofs.CPERecovery.CoprimeCubics

open Polynomial
open scoped Polynomial
noncomputable section

private theorem den_monic (A B D : Branch) : (den A B D).Monic :=
  (cubic_monic A).mul ((cubic_monic B).mul (cubic_monic D))

private theorem den_degree (A B D : Branch) : (den A B D).natDegree=9 := by
  unfold den
  rw [(cubic_monic A).natDegree_mul ((cubic_monic B).mul (cubic_monic D)),
    (cubic_monic B).natDegree_mul (cubic_monic D),cubic_degree A,cubic_degree B,cubic_degree D]

private theorem cycle_num (A B D : Branch) : num A B D=num B D A := by unfold num; ring
private theorem cycle_den (A B D : Branch) : den A B D=den B D A := by unfold den; ring

private theorem first_reduced (A B D : Branch) (weight : A.b≠0)
    (regular : IsCoprime A.P (B.P*D.P)) : IsCoprime A.P (num A B D) := by
  have unit : IsCoprime (C A.b) A.P :=
    ⟨C A.b⁻¹,0,by simp [← C_mul,weight]⟩
  exact ((unit.mul_left regular.symm).add_mul_left_left (C B.b*D.P+C D.b*B.P)).symm

/-- Pairwise coprimality and nonzero weights prevent all denominator loss. -/
theorem reduced_of_coprime {A B D : Branch} (ab : IsCoprime A.P B.P)
    (ad : IsCoprime A.P D.P) (bd : IsCoprime B.P D.P)
    (wa : A.b≠0) (wb : B.b≠0) (wd : D.b≠0) :
    IsCoprime (den A B D) (num A B D) := by
  have a := first_reduced A B D wa (ab.mul_right ad)
  have b := first_reduced B D A wb (bd.mul_right ab.symm)
  have d := first_reduced D A B wd (ad.symm.mul_right bd.symm)
  rw [← cycle_num A B D] at b
  rw [cycle_num D A B] at d
  exact a.mul_left (b.mul_left d)

private theorem recover_fraction {N Q : ℝ[X]} {U V W : Branch}
    (cop : IsCoprime Q N) (mon : Q.Monic) (deg : Q.natDegree=9)
    (eqn : N*den U V W=num U V W*Q) : den U V W=Q ∧ num U V W=N := by
  have dv : Q ∣ N*den U V W := ⟨num U V W,eqn.trans (mul_comm _ _)⟩
  have de := eq_of_monic_of_dvd_of_natDegree_le mon (den_monic U V W)
    (cop.dvd_of_dvd_mul_left dv) (by rw [den_degree,deg])
  rw [de] at eqn
  exact ⟨de,mul_right_cancel₀ mon.ne_zero eqn.symm⟩

private theorem pair_match {A B U V : Branch} {K : ℝ[X]} (ab : IsCoprime A.P B.P)
    (wa : A.b≠0) (wb : B.b≠0) (ka : K ∣ A.P) (ku : K ∣ U.P) (deg : 2≤K.natDegree)
    (de : A.P*B.P=U.P*V.P)
    (nu : C A.b*B.P+C B.b*A.P=C U.b*V.P+C V.b*U.P) : A=U ∧ B=V := by
  have same : A=U := match_of_common_factor (S:=C B.b) (L:=C V.b) wa ab de
    (by linear_combination nu) ka ku deg
  subst U
  have bP := mul_left_cancel₀ (cubic_monic A).ne_zero de
  rw [bP] at nu
  have bw : C B.b=C V.b := mul_right_cancel₀ (cubic_monic A).ne_zero (add_left_cancel nu)
  exact ⟨rfl,Branch.eq_of_weighted_denominator wb (by rw [bP,bw])⟩

private theorem pair_unique {A B U V : Branch} (ab : IsCoprime A.P B.P)
    (wa : A.b≠0) (wb : B.b≠0) (de : A.P*B.P=U.P*V.P)
    (nu : C A.b*B.P+C B.b*A.P=C U.b*V.P+C V.b*U.P) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  obtain ⟨K,ka,deg,ku|kv⟩ := cubic_overlap (A:=A) (U:=U) (V:=V) ⟨B.P,de.symm⟩
  · exact Or.inl (pair_match ab wa wb ka ku deg de nu)
  · exact Or.inr (pair_match ab wa wb ka kv deg (de.trans (mul_comm _ _)) (nu.trans (add_comm _ _)))

private theorem match_third {A B D U V W : Branch} {K : ℝ[X]}
    (ab : IsCoprime A.P B.P) (ad : IsCoprime A.P D.P) (bd : IsCoprime B.P D.P)
    (wa : A.b≠0) (wb : B.b≠0) (wd : D.b≠0)
    (kd : K ∣ D.P) (kw : K ∣ W.P) (deg : 2≤K.natDegree)
    (de : den A B D=den U V W) (nu : num A B D=num U V W) :
    bag A B D=bag U V W := by
  unfold num at nu
  unfold den at de
  have same : D=W := match_of_common_factor (R:=A.P*B.P) (T:=U.P*V.P)
    (S:=C A.b*B.P+C B.b*A.P) (L:=C U.b*V.P+C V.b*U.P)
    wd (ad.symm.mul_right bd.symm) (by linear_combination de) (by linear_combination nu) kd kw deg
  subst W
  have pd : A.P*B.P=U.P*V.P := by
    apply mul_right_cancel₀ (cubic_monic D).ne_zero
    linear_combination de
  have pn : C A.b*B.P+C B.b*A.P=C U.b*V.P+C V.b*U.P := by
    apply mul_right_cancel₀ (cubic_monic D).ne_zero
    linear_combination nu-C D.b*pd
  rcases pair_unique ab wa wb pd pn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold bag <;> ac_rfl

/-- All nonzero true weights are identifiable for three pairwise coprime cubics
    with one pure CPE. Competing branches may have arbitrary shifts and weights. -/
theorem identifiable {d e : ℝ} {A B D U V W : Branch}
    (pureD : D.h=0) (ab : IsCoprime A.P B.P) (ad : IsCoprime A.P D.P)
    (bd : IsCoprime B.P D.P) (wa : A.b≠0) (wb : B.b≠0) (wd : D.b≠0)
    (same : Same d A B D e U V W) : d=e ∧ bag A B D=bag U V W := by
  obtain ⟨base,fits⟩ := baseline same
  obtain ⟨de,nu⟩ := recover_fraction (reduced_of_coprime ab ad bd wa wb wd)
    (den_monic A B D) (den_degree A B D) fits
  obtain ⟨K,irr,deg,kd⟩ := TwoRate.pure_quadratic_factor D pureD
  have full : K ∣ U.P*(V.P*W.P) := by
    change K ∣ den U V W
    rw [de]
    obtain ⟨q,hq⟩ := kd
    exact ⟨A.P*B.P*q,by unfold den; rw [hq]; ring⟩
  refine ⟨base,?_⟩
  have finish (I J Z : Branch) (kz : K ∣ Z.P) (dd : den U V W=den I J Z)
      (nn : num U V W=num I J Z) (bags : bag I J Z=bag U V W) : bag A B D=bag U V W :=
    (match_third ab ad bd wa wb wd kd kz deg.ge (de.symm.trans dd) (nu.symm.trans nn)).trans bags
  rcases irr.prime.dvd_or_dvd full with ku|kvw
  · exact finish V W U ku (cycle_den U V W) (cycle_num U V W) (by unfold bag; ac_rfl)
  · rcases irr.prime.dvd_or_dvd kvw with kv|kw
    · exact finish W U V kv (cycle_den W U V).symm (cycle_num W U V).symm (by unfold bag; ac_rfl)
    · exact finish U V W kw rfl rfl rfl

private theorem coprime_of_reduced {A B D : Branch} (h : IsCoprime (num A B D) (den A B D)) :
    IsCoprime A.P B.P ∧ IsCoprime A.P D.P ∧ IsCoprime B.P D.P := by
  have first (I J Z : Branch) (cp : IsCoprime (num I J Z) (den I J Z)) : IsCoprime I.P J.P := by
    obtain ⟨s,t,bezout⟩ := cp
    refine ⟨s*(C J.b*Z.P+C Z.b*J.P)+t*(J.P*Z.P),s*C I.b*Z.P,?_⟩
    unfold num den at bezout
    linear_combination bezout
  exact ⟨first A B D h,(first D A B (by rwa [cycle_num D A B,cycle_den D A B])).symm,
    first B D A (by rwa [← cycle_num A B D,← cycle_den A B D])⟩

/-- Observable degree-nine version. The measured N/Q is monic and reduced. -/
theorem identifiable_of_observed_degree {d e : ℝ} {A B D U V W : Branch} {N Q : ℝ[X]}
    (pureD : D.h=0) (wa : A.b≠0) (wb : B.b≠0) (wd : D.b≠0)
    (cop : IsCoprime N Q) (mon : Q.Monic) (deg : Q.natDegree=9)
    (record : N*den A B D=num A B D*Q) (same : Same d A B D e U V W) :
    d=e ∧ bag A B D=bag U V W := by
  obtain ⟨de,nu⟩ := recover_fraction cop.symm mon deg record
  obtain ⟨ab,ad,bd⟩ := coprime_of_reduced (A:=A) (B:=B) (D:=D) (by rwa [de,nu])
  exact identifiable pureD ab ad bd wa wb wd same

end
end ChemProofs.CPERecovery.CoprimeCubics
