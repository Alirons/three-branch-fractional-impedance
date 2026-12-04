module

public import ChemProofs.CPECoprimeCubics
public import ChemProofs.CPEPureIdentification
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the physical response and evaluation after removing a pole factor. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
open scoped Polynomial
noncomputable section

abbrev Field := FractionRing ℝ[X]
abbrev emb := algebraMap ℝ[X] Field
theorem emb_inj : Function.Injective emb := IsFractionRing.injective _ _
theorem emb_nz {P : ℝ[X]} (h : P ≠ 0) : emb P ≠ 0 := fun e => h (emb_inj (e.trans (map_zero emb).symm))
theorem den_nz (A : Branch) : emb A.P ≠ 0 := emb_nz (CoprimeCubics.cubic_monic A).ne_zero
def term (A : Branch) : Field := emb (C A.b)/emb A.P
def response (A B D : Branch) := term A+term B+term D
def pair (A B : Branch) := term A+term B
def pairNum (A B : Branch) := C A.b*B.P+C B.b*A.P

theorem response_num (A B D : Branch) :
    response A B D * emb (den A B D) = emb (num A B D) := by
  simp only [response,term,den,num,map_mul,map_add]
  linear_combination (emb B.P*emb D.P)*(div_mul_cancel₀ (emb (C A.b)) (den_nz A)) +
    (emb A.P*emb D.P)*(div_mul_cancel₀ (emb (C B.b)) (den_nz B)) +
    (emb A.P*emb B.P)*(div_mul_cancel₀ (emb (C D.b)) (den_nz D))

theorem same_response {A B D U V W : Branch} {d e : ℝ} (h : Same d A B D e U V W) :
    d=e ∧ response A B D=response U V W := by
  obtain ⟨de,fits⟩ := baseline h
  refine ⟨de,?_⟩
  apply mul_right_cancel₀ (show emb (den A B D)*emb (den U V W)≠0 by
    simp only [den,map_mul]; exact mul_ne_zero (mul_ne_zero (den_nz _) (mul_ne_zero (den_nz _) (den_nz _)))
      (mul_ne_zero (den_nz _) (mul_ne_zero (den_nz _) (den_nz _))))
  have hh := congrArg emb fits
  change emb (num A B D*den U V W)=emb (num U V W*den A B D) at hh
  simp only [map_mul,← response_num] at hh
  linear_combination hh

theorem pair_num (A B : Branch) : pair A B*(emb A.P*emb B.P)=emb (pairNum A B) := by
  simp only [pair,term,pairNum,map_add,map_mul]
  linear_combination (emb B.P)*(div_mul_cancel₀ (emb (C A.b)) (den_nz A)) +
    (emb A.P)*(div_mul_cancel₀ (emb (C B.b)) (den_nz B))

theorem pair_cross {A B U V : Branch} (h : pair A B=pair U V) :
    pairNum A B*(U.P*V.P)=pairNum U V*(A.P*B.P) := by
  apply emb_inj
  simp only [map_mul,← pair_num,h]
  ring

theorem term_inj {A U : Branch} (h : term A=term U) (ha : A.b≠0) : A=U := by
  apply Branch.eq_of_weighted_denominator ha
  apply emb_inj
  simpa only [map_mul] using (div_eq_div_iff (den_nz A) (den_nz U)).mp h

theorem pair_flip (A B : Branch) : pair A B=pair B A := add_comm _ _

theorem other_eq {A B U V : Branch} (h : pair A B=pair U V) (same : A=U) (wb : B.b≠0) : B=V := by
  subst U
  exact term_inj (add_left_cancel h) wb

theorem positive_residue {A B U V : Branch} {p : ℝ} (h : pair A B=pair U V)
    (a : A.val p=0) (u : U.val p=0) (b : B.val p≠0) (v : V.val p≠0) :
    A.b*U.slope p=U.b*A.slope p := by
  rw [← A.slope_P,← U.slope_P]
  apply residue_core (P:=A.P) (Q:=U.P) (S:=B.P) (T:=V.P) (R:=C B.b) (K:=C V.b)
  · rwa [Branch.eval_P]
  · rwa [Branch.eval_P]
  · rwa [Branch.eval_P]
  · rwa [Branch.eval_P]
  have H := pair_cross h
  unfold pairNum at H
  linear_combination H

theorem exclusive_equal {A B U V : Branch} {p s : ℝ} (h : pair A B=pair U V) (wa : A.b≠0)
    (ps : p≠s) (ap : A.val p=0) (up : U.val p=0) (bp : B.val p≠0) (vp : V.val p≠0)
    (ar : A.val s=0) (ur : U.val s=0) (br : B.val s≠0) (vr : V.val s≠0) : A=U :=
  jets ps wa (by rw [ap,up]; ring) (by rw [ar,ur]; ring)
    (positive_residue h ap up bp vp) (positive_residue h ar ur br vr)

structure Row where
  branch : Branch
  root : ℝ
  positive : 0<root
  zero : branch.val root=0

abbrev Row.key (R : Row) := TwoRate.key R.branch R.root
abbrev quad (k : ℝ × ℝ) : ℝ[X] := X^2+C k.1*X+C k.2
abbrev lin (r : ℝ) : ℝ[X] := X-C r
theorem Row.factor (R : Row) : R.branch.P=lin R.root*quad R.key := TwoRate.factor_poly R.branch R.zero
theorem lin_nz (r : ℝ) : emb (lin r)≠0 := emb_nz (monic_X_sub_C r).ne_zero

/-- A rational function presented by polynomials with denominator nonzero at a chosen evaluation. -/
def At {L : Type*} [_root_.Field L] (ev : ℝ[X] →+* L) (f : Global.Field) (v : L) : Prop :=
  ∃ N D : ℝ[X], ev D≠0 ∧ f=emb N/emb D ∧ v=ev N/ev D

namespace At
variable {L : Type*} [_root_.Field L] {ev : ℝ[X] →+* L}
private theorem nz {D : ℝ[X]} (h : ev D≠0) : emb D≠0 :=
  emb_nz (fun z => h (z ▸ map_zero ev))

theorem add {f g : Global.Field} {x y : L} (a : At ev f x) (b : At ev g y) :
    At ev (f+g) (x+y) := by
  obtain ⟨N,D,hd,rfl,rfl⟩ := a
  obtain ⟨M,E,he,rfl,rfl⟩ := b
  refine ⟨N*E+M*D,D*E,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · simp only [map_add,map_mul]
    field_simp [nz hd,nz he]
  · simp only [map_add,map_mul]
    field_simp [hd,he]

theorem single {f g : Global.Field} {x y : L} (a : At ev f x) (b : At ev g y) (h : f=g) : x=y := by
  obtain ⟨N,D,hd,rfl,rfl⟩ := a
  obtain ⟨M,E,he,rfl,rfl⟩ := b
  have pol : N*E=M*D := emb_inj (by simpa only [map_mul] using (div_eq_div_iff (nz hd) (nz he)).mp h)
  exact (div_eq_div_iff hd he).mpr (by simpa only [map_mul] using congrArg ev pol)
end At

end
end ChemProofs.CPERecovery.Global
