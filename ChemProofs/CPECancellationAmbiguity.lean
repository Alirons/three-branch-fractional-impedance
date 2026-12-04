module

public import ChemProofs.CPECollisionBounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-! Two positive circuits with the same pure CPE produce identical impedance.
One has a genuinely cancelled shared negative simple pole; the other is regular
in each individual branch at that point. -/

@[expose] public section

namespace ChemProofs.CPERecovery.Collision

open Polynomial
open scoped Polynomial

noncomputable section

local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

private theorem continuous_residual : ContinuousOn residual (Set.Icc left right) := by
  let I := Set.Icc left right
  have hd (x) (hx : x ∈ I) : delta x ≠ 0 := (controls hx).deltaPos.ne'
  have hk (x) (hx : x ∈ I) : K x ≠ 0 := (controls hx).kPos.ne'
  have hs (x) (hx : x ∈ I) : S x ≠ 0 := (controls hx).sPos.ne'
  have hsx (x) (hx : x ∈ I) : S x*x ≠ 0 :=
    mul_ne_zero (hs x hx) (by linarith [(controls hx).xBand.1])
  have hv (x) (hx : x ∈ I) : V x ≠ 0 := (controls hx).vPos.ne'
  have cv : Continuous v := by unfold v; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have cd : Continuous delta := by unfold delta; fun_prop
  have ck : ContinuousOn K I := by unfold K; fun_prop (disch := exact hd)
  have cg : ContinuousOn gap I := by unfold gap; fun_prop (disch := exact hd)
  have cn : ContinuousOn n I := by unfold n; fun_prop
  have ct : ContinuousOn t I := by unfold t; fun_prop (disch := exact hk)
  have cm : ContinuousOn m I := by unfold m; fun_prop (disch := exact hk)
  have cP : ContinuousOn P I := by unfold P; fun_prop
  have cS : ContinuousOn S I := by unfold S; fun_prop
  have cL : ContinuousOn L I := by unfold L; fun_prop (disch := exact hs)
  have cE : ContinuousOn E I := by unfold E; fun_prop (disch := exact hsx)
  have cD : ContinuousOn disc I := by unfold disc; fun_prop
  have cG : ContinuousOn g I := by unfold g; fun_prop
  have cq : ContinuousOn q I := by unfold q; fun_prop (disch := exact hs)
  have cV : ContinuousOn V I := by unfold V; fun_prop
  have cW : ContinuousOn W I := by unfold W; fun_prop
  have cy : ContinuousOn y I := by unfold y; fun_prop (disch := exact hv)
  change ContinuousOn residual I
  unfold residual
  fun_prop

/-- Exact existence, independent of numerical root finding. -/
theorem root_exists : ∃ x ∈ Set.Icc left right, residual x = 0 := by
  have h : left ≤ right := by norm_num [left,right]
  exact intermediate_value_Icc h continuous_residual ⟨end_signs.1.le,end_signs.2.le⟩

def mkBranch (a u j k b : ℝ) (hl : 0 < a) (hu : a < 1) : Branch :=
  ⟨a,a+j+k-u,b,hl,hu⟩

theorem mk_val {a u j k b : ℝ} (hl : 0 < a) (hu : a < 1) (hc : Compatible a u j k)
    (z : ℝ) : (mkBranch a u j k b hl hu).val z = (z-u)*(z+j)*(z+k) := by
  change z^3+(a+j+k-u-a)*z^2-v a*z-((2-a)/3*v a) = _
  rw [show (2-a)/3*v a = w a by unfold w; ring,hc.1,hc.2]
  ring

private theorem mk_slope {a u j k b : ℝ} (hl : 0 < a) (hu : a < 1) (hc : Compatible a u j k) :
    (mkBranch a u j k b hl hu).slope (-k) = (-k-u)*(j-k) := by
  change 3*(-k)^2+2*(a+j+k-u-a)*(-k)-v a = _
  rw [hc.1]
  ring

/-- A pure T=2 CPE is regular on the entire negative real axis. -/
theorem pure_negative (C : Branch) (hh : C.h = 0) {k : ℝ} (hk : 0 < k) : C.val (-k) < 0 := by
  have ident : 4*C.a*C.w-C.v^2 = C.a^2*(1-C.a)*(13-5*C.a)/12 := by
    unfold Branch.w Branch.v
    ring
  have ha := C.ha
  have a₁ := sub_pos.mpr C.ha'
  have a₂ : 0 < 13-5*C.a := by linarith [C.ha']
  have gap' : 0 < 4*C.a*C.w-C.v^2 := by rw [ident]; positivity
  have prod : 0 < 4*C.a*(C.a*k^2-C.v*k+C.w) := by
    nlinarith only [gap',sq_nonneg (2*C.a*k-C.v)]
  have hquad : 0 < C.a*k^2-C.v*k+C.w := pos_of_mul_pos_right prod (by positivity)
  unfold Branch.val Branch.e
  rw [hh]
  nlinarith only [hquad,pow_pos hk 3]

theorem pure_pos_root : ∃ s ∈ Set.Icc (1/2 : ℝ) 1, nominalD.val s = 0 := by
  have h : 0 ∈ Set.Icc (nominalD.P.eval (1/2)) (nominalD.P.eval 1) := by
    constructor <;> norm_num [Branch.eval_P,Branch.val,Branch.e,Branch.v,Branch.w,nominalD]
  obtain ⟨s,hs,hr⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1)
    nominalD.P.continuous.continuousOn h
  exact ⟨s,hs,by simpa [Branch.eval_P] using hr⟩

private theorem four_factors (X Y N M T a b u v k : ℝ)
    (h₁ : a*M-u*T = k*X) (h₂ : b*N-v*T = -k*Y) :
    (a*(Y*M*T)+b*(X*N*T))*((X*N*M)*(Y*N*M)) =
    (u*(Y*N*M)+v*(X*N*M))*((X*N*T)*(Y*M*T)) := by
  linear_combination (X*Y^2*N^2*M^2*T)*h₁+(X^2*Y*N^2*M^2*T)*h₂

/-- The ambiguity occurs in the two resistive branches themselves. -/
theorem two_branch_exchange {A B U V : Branch} {p q n m t : ℝ}
    (a : ∀ z, A.val z = (z-p)*(z+n)*(z+t)) (b : ∀ z, B.val z = (z-q)*(z+m)*(z+t))
    (u : ∀ z, U.val z = (z-p)*(z+n)*(z+m)) (v' : ∀ z, V.val z = (z-q)*(z+n)*(z+m))
    (ab : A.b = (p+t)*(n-t)) (bb : B.b = (q+t)*(t-m))
    (ub : U.b = (p+m)*(n-t)) (vb : V.b = (q+n)*(t-m)) :
    (C A.b*B.P+C B.b*A.P)*(U.P*V.P) = (C U.b*V.P+C V.b*U.P)*(A.P*B.P) := by
  apply Polynomial.funext
  intro z
  simp only [eval_add,eval_mul,eval_C,Branch.eval_P,a,b,u,v']
  apply four_factors (k := (n-t)*(t-m))
  · rw [ab,ub]
    ring
  · rw [bb,vb]
    ring

/-- Adding any common third branch and baseline preserves exact equality. -/
theorem exchange {A B U V D : Branch} {p q n m t : ℝ}
    (a : ∀ z, A.val z = (z-p)*(z+n)*(z+t)) (b : ∀ z, B.val z = (z-q)*(z+m)*(z+t))
    (u : ∀ z, U.val z = (z-p)*(z+n)*(z+m)) (v' : ∀ z, V.val z = (z-q)*(z+n)*(z+m))
    (ab : A.b = (p+t)*(n-t)) (bb : B.b = (q+t)*(t-m))
    (ub : U.b = (p+m)*(n-t)) (vb : V.b = (q+n)*(t-m)) (d : ℝ) :
    Same d A B D d U V D := by
  have eqn := two_branch_exchange a b u v' ab bb ub vb
  unfold Same num den
  linear_combination (X^2*D.P^2)*eqn

structure AmbiguousPair where
  A : Branch
  B : Branch
  U : Branch
  V : Branch
  p : ℝ
  q : ℝ
  s : ℝ
  n : ℝ
  m : ℝ
  t : ℝ
  positives : 0 < q ∧ q < p ∧ p < s
  negatives : 0 < m ∧ m < t ∧ t < n
  pureRoot : nominalD.val s = 0
  conductances : 0 < A.h ∧ 0 < B.h ∧ 0 < U.h ∧ 0 < V.h
  weights : 0 < A.b ∧ 0 < B.b ∧ 0 < U.b ∧ 0 < V.b
  splitA : ∀ z, A.val z = (z-p)*(z+n)*(z+t)
  splitB : ∀ z, B.val z = (z-q)*(z+m)*(z+t)
  splitU : ∀ z, U.val z = (z-p)*(z+n)*(z+m)
  splitV : ∀ z, V.val z = (z-q)*(z+n)*(z+m)
  cancelled : Cancelled A B nominalD (-t)
  competingRegular : U.val (-t) ≠ 0 ∧ V.val (-t) ≠ 0
  unequal : bag A B nominalD ≠ bag U V nominalD
  sameImpedance : ∀ d : ℝ, Same d A B nominalD d U V nominalD
  parameters : ∃ x ∈ Set.Icc left right, residual x = 0 ∧
    A.a = a₀ ∧ B.a = y x ∧ U.a = x ∧ V.a = g x ∧
    A.b = (Collision.p x+Collision.t x)*(Collision.n x-Collision.t x) ∧
    B.b = (Collision.q x+Collision.t x)*(Collision.t x-Collision.m x) ∧
    U.b = (Collision.p x+Collision.m x)*(Collision.n x-Collision.t x) ∧
    V.b = (Collision.q x+Collision.n x)*(Collision.t x-Collision.m x)

/-- Global identifiability fails at a positive, exact-cancellation realization,
even when the competing circuit has exactly the same topology and pure CPE. -/
theorem ambiguity_on_cancellation_locus : Nonempty AmbiguousPair := by
  obtain ⟨x,hx,zero⟩ := root_exists
  have C := controls hx
  obtain ⟨aF,uF⟩ := first_pair C.deltaPos.ne' C.kPos
  have vF := other_exponent uF (show x ≠ 0 by linarith [C.xBand.1]) C.sPos.ne' C.discPos.le
  have bF := last_original C.vPos.ne' zero
  obtain ⟨s,hs,hroot⟩ := pure_pos_root
  have ap : 0 < a₀ := by norm_num [a₀]
  have az : a₀ < 1 := by norm_num [a₀]
  have xp : 0 < x := by linarith [C.xBand.1]
  have xz : x < 1 := by linarith [C.xBand.2]
  have yp : 0 < y x := by linarith [C.yBand.1]
  have yz : y x < 1 := by linarith [C.yBand.2]
  have gp : 0 < g x := by linarith [C.gBand.1]
  have gz : g x < 1 := by linarith [C.gBand.2]
  let a := (p x+t x)*(n x-t x)
  let b := (q x+t x)*(t x-m x)
  let u := (p x+m x)*(n x-t x)
  let v' := (q x+n x)*(t x-m x)
  let A := mkBranch a₀ (p x) (n x) (t x) a ap az
  let B := mkBranch (y x) (q x) (m x) (t x) b yp yz
  let U := mkBranch x (p x) (n x) (m x) u xp xz
  let V := mkBranch (g x) (q x) (n x) (m x) v' gp gz
  have fA (z) : A.val z = (z-p x)*(z+n x)*(z+t x) := mk_val ap az aF z
  have fB (z) : B.val z = (z-q x)*(z+m x)*(z+t x) := mk_val yp yz bF z
  have fU (z) : U.val z = (z-p x)*(z+n x)*(z+m x) := mk_val xp xz uF z
  have fV (z) : V.val z = (z-q x)*(z+n x)*(z+m x) := mk_val gp gz vF z
  obtain ⟨q₁,q₂⟩ := C.qBand
  obtain ⟨p₁,p₂⟩ := C.pBand
  obtain ⟨n₁,n₂⟩ := C.nBand
  obtain ⟨m₁,m₂⟩ := C.mBand
  obtain ⟨t₁,t₂⟩ := C.tBand
  have diff₁ : 0 < n x-t x := by linarith
  have diff₂ : 0 < t x-m x := by linarith
  have wa : 0 < A.b := mul_pos (by linarith : 0 < p x+t x) diff₁
  have wb : 0 < B.b := mul_pos (by linarith : 0 < q x+t x) diff₂
  have wu : 0 < U.b := mul_pos (by linarith : 0 < p x+m x) diff₁
  have wv : 0 < V.b := mul_pos (by linarith : 0 < q x+n x) diff₂
  have sa : A.slope (-t x) = -A.b := by
    rw [show A.slope (-t x) = (-t x-p x)*(n x-t x) from mk_slope ap az aF]
    change _ = -((p x+t x)*(n x-t x))
    ring
  have sb : B.slope (-t x) = B.b := by
    rw [show B.slope (-t x) = (-t x-q x)*(m x-t x) from mk_slope yp yz bF]
    change _ = (q x+t x)*(t x-m x)
    ring
  have cc : Cancelled A B nominalD (-t x) := by
    apply shared_cancel (by rw [fA]; ring) (by rw [fB]; ring)
      (by rw [sa]; exact neg_ne_zero.mpr wa.ne') (by rw [sb]; exact wb.ne')
      (pure_negative nominalD rfl (by linarith)).ne
    rw [sa,sb]
    ring
  have inequ : bag A B nominalD ≠ bag U V nominalD := by
    intro he
    have mem : A ∈ bag U V nominalD := he ▸ (show A ∈ bag A B nominalD by simp [bag])
    have choices : A = U ∨ A = V ∨ A = nominalD := by simpa [bag,or_assoc] using mem
    rcases choices with i | i | i
    · have eqn : a₀ = x := congrArg Branch.a i
      linarith [show a₀ = 1/12 from rfl,C.xBand.1]
    · have eqn : a₀ = g x := congrArg Branch.a i
      linarith [show a₀ = 1/12 from rfl,C.gBand.2]
    · have eqn : a₀ = 1/3 := congrArg Branch.a i
      norm_num [a₀] at eqn
  refine ⟨⟨A,B,U,V,p x,q x,s,n x,m x,t x,⟨by linarith,by linarith,by linarith [hs.1]⟩,
    ⟨by linarith,by linarith,by linarith⟩,hroot,?_,⟨wa,wb,wu,wv⟩,fA,fB,fU,fV,cc,?_,inequ,
    (fun d => exchange fA fB fU fV rfl rfl rfl rfl d),
    ⟨x,hx,zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
  · change 0 < a₀+n x+t x-p x ∧ 0 < y x+m x+t x-q x ∧
      0 < x+n x+m x-p x ∧ 0 < g x+n x+m x-q x
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [fU,fV]
    exact ⟨mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith),
           mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)⟩

/-- A fixed real quadratic can occur in at most one pure denominator with
positive remaining root. The residues determine the weight separately. -/
theorem pure_shared_quadratic {A B : Branch} {p q k l : ℝ} (hp : 0 < p)
    (hh : A.h = 0) (hh' : B.h = 0)
    (hA : ∀ z : ℝ, A.val z = (z-p)*(z^2+k*z+l))
    (hB : ∀ z : ℝ, B.val z = (z-q)*(z^2+k*z+l)) : A.a = B.a ∧ p = q := by
  have cf (I : Branch) (u : ℝ) (f : ∀ z : ℝ, I.val z = (z-u)*(z^2+k*z+l)) :
      I.e = k-u ∧ I.v = u*k-l ∧ I.w = u*l := by
    have f₀ := f 0
    have f₁ := f 1
    have f₂ := f (-1)
    unfold Branch.val at f₀ f₁ f₂
    exact ⟨by nlinarith only [f₀,f₁,f₂],by nlinarith only [f₁,f₂],by nlinarith only [f₀]⟩
  obtain ⟨ep,va,wa⟩ := cf A p hA
  obtain ⟨eqn,vb,wb⟩ := cf B q hB
  unfold Branch.e at ep eqn
  have ap : p = A.a+k := by linarith
  have bq : q = B.a+k := by linarith
  have lp : 0 < l := pos_of_mul_pos_right (wa ▸ A.w_pos) hp.le
  have kp : 0 < k := pos_of_mul_pos_right (show 0 < p*k by linarith [A.coeffs.1]) hp.le
  rw [ap] at va wa
  rw [bq] at vb wb
  have reduced (I : Branch) (vv : I.v = (I.a+k)*k-l) (ww : I.w = (I.a+k)*l) :
      (2-I.a)*((I.a+k)*k-l) = 3*(I.a+k)*l := by
    unfold Branch.w at ww
    linear_combination 3*ww-(2-I.a)*vv
  have ra := reduced A va wa
  have rb := reduced B vb wb
  have aa : A.a = B.a := by
    by_contra ne
    unfold Branch.v at va vb
    have s₁ : (A.a-B.a)*(1-A.a-B.a-2*k) = 0 := by linear_combination 2*(va-vb)
    have s₂ : (A.a-B.a)*((2-A.a-B.a-k)*k-2*l) = 0 := by linear_combination ra-rb
    have s := (mul_eq_zero.mp s₁).resolve_left (sub_ne_zero.mpr ne)
    have d := (mul_eq_zero.mp s₂).resolve_left (sub_ne_zero.mpr ne)
    have c : k^2+k-2*l = 0 := by linear_combination d-k*s
    have ab : A.a*B.a-(k^2-k) = 0 := by linear_combination -A.a*s+2*va+c
    have small : k < 1 := by linarith [A.ha,B.ha]
    nlinarith only [ab,mul_pos A.ha B.ha,mul_pos kp (sub_pos.mpr small)]
  exact ⟨aa,by rw [ap,bq,aa]⟩

/-- The remaining matching would assign q and -n to the same branch.
Their two observed residues force a negative coefficient v, outside the GL model. -/
theorem crossed_incompatible {x u a : ℝ} (hx : x ∈ Set.Icc left right)
    (ha : 0 < a) (ha' : a < 1)
    (forced :
      let rn := (p x+t x)/(p x+n x)
      let rq := (t x-m x)/(q x+m x)
      (rn+rq)*u = n x*rn-q x*rq) : ¬ Compatible a (q x) (n x) u := by
  intro hc
  have h := controls hx
  obtain ⟨pL,pU⟩ := h.pBand
  obtain ⟨qL,qU⟩ := h.qBand
  obtain ⟨nL,nU⟩ := h.nBand
  obtain ⟨mL,mU⟩ := h.mBand
  obtain ⟨tL,tU⟩ := h.tBand
  let rn := (p x+t x)/(p x+n x)
  let rq := (t x-m x)/(q x+m x)
  change (rn+rq)*u = n x*rn-q x*rq at forced
  have hn : (769:ℝ)/1000 < rn := (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hp : rq < (169:ℝ)/1000 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have qr : 0 < rq := div_pos (by linarith) (by linarith)
  have d : (306:ℝ)/1000 < u := by
    have leftBd := mul_le_mul (le_of_lt hn) (show (413:ℝ)/1000-306/1000 ≤ n x-306/1000 by linarith)
      (by norm_num) (by linarith)
    have rightBd := mul_le_mul hp.le (show q x+306/1000 ≤ (175:ℝ)/1000+306/1000 by linarith)
      (by linarith) (by norm_num)
    by_contra! hu
    have bound := mul_le_mul_of_nonneg_left hu (show 0 ≤ rn+rq by linarith)
    nlinarith only [forced,leftBd,rightBd,bound]
  have upper := mul_le_mul (show q x ≤ (175:ℝ)/1000 by linarith)
    (show n x ≤ (414:ℝ)/1000 by linarith) (by linarith) (by norm_num)
  have lower := mul_le_mul (show (413:ℝ)/1000-175/1000 ≤ n x-q x by linarith)
    d.le (by norm_num) (by linarith)
  have va : 0 < v a := div_pos (mul_pos ha (sub_pos.mpr ha')) (by norm_num)
  nlinarith only [upper,lower,hc.1,va]

end
end ChemProofs.CPERecovery.Collision
