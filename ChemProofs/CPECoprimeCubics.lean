module

public import ChemProofs.CPERecovery
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Recovery from a common factor of degree at least two, including repeated factors. -/

@[expose] public section
namespace ChemProofs.CPERecovery.CoprimeCubics

open Polynomial
open scoped Polynomial
noncomputable section

theorem cubic_monic (A : Branch) : A.P.Monic := by
  rw [A.polynomial_form]
  monicity!

theorem cubic_degree (A : Branch) : A.P.natDegree=3 := by
  rw [A.polynomial_form]
  compute_degree!

/-- The other true denominators are regular modulo the common factor. Cross
    multiplication then identifies the two cofactors, whose degrees are at most one. -/
theorem match_of_common_factor {A U : Branch} {R S T L K : ℝ[X]}
    (weight : A.b≠0) (regular : IsCoprime A.P R)
    (denEq : A.P*R=U.P*T)
    (numEq : C A.b*R+A.P*S=C U.b*T+U.P*L)
    (ha : K ∣ A.P) (hu : K ∣ U.P) (degreeK : 2≤K.natDegree) : A=U := by
  obtain ⟨P,hP⟩ := ha
  obtain ⟨Q,hQ⟩ := hu
  have kn : K≠0 := ne_zero_of_natDegree_gt (show 0<K.natDegree by omega)
  have pn : P≠0 := by intro z; exact (cubic_monic A).ne_zero (by rw [hP,z,mul_zero])
  have qn : Q≠0 := by intro z; exact (cubic_monic U).ne_zero (by rw [hQ,z,mul_zero])
  have dp := cubic_degree A
  have dq := cubic_degree U
  rw [hP,natDegree_mul kn pn] at dp
  rw [hQ,natDegree_mul kn qn] at dq
  have cop := regular.of_isCoprime_of_dvd_left (show K ∣ A.P from ⟨P,hP⟩)
  rw [hP,hQ] at denEq numEq
  have eqn : P*R=Q*T := by
    apply mul_left_cancel₀ kn
    linear_combination denEq
  have divides : K ∣ C A.b*Q-C U.b*P := by
    apply cop.dvd_of_dvd_mul_right
    refine ⟨Q^2*L-P*Q*S,?_⟩
    linear_combination Q*numEq-C U.b*eqn
  have small (a : ℝ) (F : ℝ[X]) : (C a*F).natDegree≤F.natDegree := by
    simpa only [natDegree_C,zero_add] using (natDegree_mul_le (p:=C a) (q:=F))
  have low := natDegree_sub_le (C A.b*Q) (C U.b*P)
  have same : C A.b*Q-C U.b*P=0 := by
    by_contra nz
    have high := Polynomial.natDegree_le_of_dvd divides nz
    have mq := small A.b Q
    have mp := small U.b P
    omega
  apply Branch.eq_of_weighted_denominator weight
  rw [hP,hQ]
  linear_combination K*same

/-- A cubic divided between two candidate denominators has at least two
    degrees of factors in one of them. Multiplicities count. -/
theorem cubic_overlap {A U V : Branch} (h : A.P ∣ U.P*V.P) :
    ∃ K : ℝ[X], K ∣ A.P ∧ 2≤K.natDegree ∧ (K ∣ U.P ∨ K ∣ V.P) := by
  obtain ⟨K,L,ku,lv,split⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have kn := ne_zero_of_dvd_ne_zero (cubic_monic U).ne_zero ku
  have ln := ne_zero_of_dvd_ne_zero (cubic_monic V).ne_zero lv
  have deg := cubic_degree A
  rw [split,natDegree_mul kn ln] at deg
  by_cases big : 2≤K.natDegree
  · exact ⟨K,⟨L,split⟩,big,Or.inl ku⟩
  · exact ⟨L,⟨K,split.trans (mul_comm _ _)⟩,by omega,Or.inr lv⟩

end
end ChemProofs.CPERecovery.CoprimeCubics
