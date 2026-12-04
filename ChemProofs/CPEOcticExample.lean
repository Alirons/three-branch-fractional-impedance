module

public import ChemProofs.CPEOcticBounds
public import ChemProofs.CPECancellationAmbiguity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-! Two different positive circuits with a shared, visible negative pole. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic

open Polynomial
open scoped Polynomial
open Collision (v w mkBranch mk_val)
noncomputable section

local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

private theorem continuous_residual : ContinuousOn residual (Set.Icc left right) := by
  let I := Set.Icc left right
  have hd (x) (hx : x ∈ I) : delta x ≠ 0 := (controls hx).deltaNeg.ne
  have hk (x) (hx : x ∈ I) : K x ≠ 0 := (controls hx).kPos.ne'
  have hs (x) (hx : x ∈ I) : S x ≠ 0 := (controls hx).sPos.ne'
  have hsx (x) (hx : x ∈ I) : S x*x ≠ 0 :=
    mul_ne_zero (hs x hx) (by linarith [(controls hx).xBand.1])
  have hv (x) (hx : x ∈ I) : V x ≠ 0 := (controls hx).vPos.ne'
  have cv : Continuous v := by unfold v; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have cd : Continuous delta := by unfold delta Collision.Pencil.delta; fun_prop
  have ck : ContinuousOn K I := by unfold K Collision.Pencil.K; fun_prop (disch := exact hd)
  have cg : ContinuousOn gap I := by unfold gap Collision.Pencil.gap; fun_prop (disch := exact hd)
  have cn : ContinuousOn n I := by unfold n Collision.Pencil.n; fun_prop
  have ct : ContinuousOn t I := by unfold t Collision.Pencil.t; fun_prop (disch := exact hk)
  have cm : ContinuousOn m I := by unfold m Collision.Pencil.m; fun_prop (disch := exact hk)
  have cP : ContinuousOn P I := by unfold P Collision.Pencil.P; fun_prop
  have cS : ContinuousOn S I := by unfold S Collision.Pencil.S; fun_prop
  have cL : ContinuousOn L I := by unfold L Collision.Pencil.L; fun_prop (disch := exact hs)
  have cE : ContinuousOn E I := by unfold E Collision.Pencil.E; fun_prop (disch := exact hsx)
  have cD : ContinuousOn disc I := by unfold disc Collision.Pencil.disc; fun_prop
  have cG : ContinuousOn g I := by unfold g Collision.Pencil.g; fun_prop
  have cq : ContinuousOn q I := by unfold q Collision.Pencil.q; fun_prop (disch := exact hs)
  have cV : ContinuousOn V I := by unfold V Collision.Pencil.V; fun_prop
  have cW : ContinuousOn W I := by unfold W Collision.Pencil.W; fun_prop
  have cy : ContinuousOn y I := by unfold y Collision.Pencil.y; fun_prop (disch := exact hv)
  change ContinuousOn residual I
  unfold residual Collision.Pencil.residual
  fun_prop

/-- Exact existence, independent of numerical root finding. -/
theorem root_exists : ∃ x ∈ Set.Icc left right, residual x = 0 := by
  have h : left ≤ right := by norm_num [left,right]
  exact intermediate_value_Icc h continuous_residual ⟨end_signs.1.le,end_signs.2.le⟩


private theorem cross (P Q N M T a v u b : ℝ)
    (h : a*(Q*M)+v*(P*T)=u*(Q*T)+b*(P*N)) :
    (a*(Q*N*M)+v*(P*N*T))*((P*N*M)*(Q*M*T)) =
    (u*(Q*M*T)+b*(P*N*M))*((P*N*T)*(Q*N*M)) := by
  linear_combination (P*Q*N^2*M^2*T)*h

/-- The two allocations have common negative poles -n and -m respectively. -/
theorem exchange {A V U B D : Branch} {p q n m t : ℝ}
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t)) (fv : ∀ z, V.val z=(z-q)*(z+n)*(z+m))
    (fu : ∀ z, U.val z=(z-p)*(z+n)*(z+m)) (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t))
    (wa : A.b=(p+t)*(n-t)) (wv : V.b=(q+n)*(m-t))
    (wu : U.b=(p+m)*(n-t)) (wb : B.b=(q+t)*(m-t)) (d : ℝ) :
    Same d A V D d U B D := by
  have h : (C A.b*V.P+C V.b*A.P)*(U.P*B.P)=(C U.b*B.P+C B.b*U.P)*(A.P*V.P) := by
    apply Polynomial.funext
    intro z
    simp only [eval_add,eval_mul,eval_C,Branch.eval_P,fa,fv,fu,fb]
    apply cross
    rw [wa,wv,wu,wb]
    ring
  unfold Same num den
  linear_combination (X^2*D.P^2)*h

structure CircuitPair where
  A : Branch
  V : Branch
  U : Branch
  B : Branch
  p : ℝ
  q : ℝ
  s : ℝ
  n : ℝ
  m : ℝ
  t : ℝ
  positives : 0 < q ∧ q < p ∧ p < s
  negatives : 0 < t ∧ t < m ∧ m < n
  pureRoot : nominalD.val s = 0
  conductances : 0 < A.h ∧ 0 < V.h ∧ 0 < U.h ∧ 0 < B.h
  weights : 0 < A.b ∧ 0 < V.b ∧ 0 < U.b ∧ 0 < B.b
  splitA : ∀ z, A.val z=(z-p)*(z+n)*(z+t)
  splitV : ∀ z, V.val z=(z-q)*(z+n)*(z+m)
  splitU : ∀ z, U.val z=(z-p)*(z+n)*(z+m)
  splitB : ∀ z, B.val z=(z-q)*(z+m)*(z+t)
  unequal : bag A V nominalD ≠ bag U B nominalD
  sameImpedance : ∀ d, Same d A V nominalD d U B nominalD

theorem circuit_pair_exists : Nonempty CircuitPair := by
  obtain ⟨x,hx,zero⟩ := root_exists
  have C := controls hx
  obtain ⟨aF,uF⟩ := Collision.Pencil.first_pair (c := firstOrder) (x := x) C.deltaNeg.ne C.kPos
  have vF := Collision.Pencil.other_exponent (c := firstOrder) (x := x) uF
    (show x ≠ 0 by linarith [C.xBand.1]) C.sPos.ne' C.discPos.le
  have bF := Collision.Pencil.last_original (c := firstOrder) (x := x) C.vPos.ne' zero
  obtain ⟨s,hs,hroot⟩ := Collision.pure_pos_root
  have ap : 0 < firstOrder := by norm_num [firstOrder]
  have az : firstOrder < 1 := by norm_num [firstOrder]
  have xp : 0 < x := by linarith [C.xBand.1]
  have xz : x < 1 := by linarith [C.xBand.2]
  have yp : 0 < y x := by linarith [C.yBand.1]
  have yz : y x < 1 := by linarith [C.yBand.2]
  have gp : 0 < g x := by linarith [C.gBand.1]
  have gz : g x < 1 := by linarith [C.gBand.2]
  let A := mkBranch firstOrder (p x) (n x) (t x) ((p x+t x)*(n x-t x)) ap az
  let V := mkBranch (g x) (q x) (n x) (m x) ((q x+n x)*(m x-t x)) gp gz
  let U := mkBranch x (p x) (n x) (m x) ((p x+m x)*(n x-t x)) xp xz
  let B := mkBranch (y x) (q x) (m x) (t x) ((q x+t x)*(m x-t x)) yp yz
  have fA (z) : A.val z=(z-p x)*(z+n x)*(z+t x) := mk_val ap az aF z
  have fV (z) : V.val z=(z-q x)*(z+n x)*(z+m x) := mk_val gp gz vF z
  have fU (z) : U.val z=(z-p x)*(z+n x)*(z+m x) := mk_val xp xz uF z
  have fB (z) : B.val z=(z-q x)*(z+m x)*(z+t x) := mk_val yp yz bF z
  obtain ⟨q₁,q₂⟩ := C.qBand
  obtain ⟨p₁,p₂⟩ := C.pBand
  obtain ⟨n₁,n₂⟩ := C.nBand
  obtain ⟨m₁,m₂⟩ := C.mBand
  obtain ⟨t₁,t₂⟩ := C.tBand
  have wpos : 0 < A.b ∧ 0 < V.b ∧ 0 < U.b ∧ 0 < B.b := by
    change 0 < (p x+t x)*(n x-t x) ∧ 0 < (q x+n x)*(m x-t x) ∧
      0 < (p x+m x)*(n x-t x) ∧ 0 < (q x+t x)*(m x-t x)
    refine ⟨mul_pos ?_ ?_,mul_pos ?_ ?_,mul_pos ?_ ?_,mul_pos ?_ ?_⟩ <;> linarith
  have inequ : bag A V nominalD ≠ bag U B nominalD := by
    intro he
    have mem : A ∈ bag U B nominalD := he ▸ (show A ∈ bag A V nominalD by simp [bag])
    have choices : A=U ∨ A=B ∨ A=nominalD := by simpa [bag,or_assoc] using mem
    rcases choices with i | i | i
    · have eqn : firstOrder=x := congrArg Branch.a i
      linarith [show firstOrder=1/2 from rfl,C.xBand.2]
    · have eqn : firstOrder=y x := congrArg Branch.a i
      linarith [show firstOrder=1/2 from rfl,C.yBand.1]
    · have eqn : firstOrder=1/3 := congrArg Branch.a i
      norm_num [firstOrder] at eqn
  refine ⟨⟨A,V,U,B,p x,q x,s,n x,m x,t x,⟨by linarith,by linarith,by linarith [hs.1]⟩,
    ⟨by linarith,by linarith,by linarith⟩,hroot,?_,wpos,fA,fV,fU,fB,inequ,
    (fun d => exchange fA fV fU fB rfl rfl rfl rfl d)⟩⟩
  change 0 < firstOrder+n x+t x-p x ∧ 0 < g x+n x+m x-q x ∧
    0 < x+n x+m x-p x ∧ 0 < y x+m x+t x-q x
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end ChemProofs.CPERecovery.Octic
