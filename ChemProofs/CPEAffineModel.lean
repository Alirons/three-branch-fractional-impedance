module

public import ChemProofs.CPEIntervalTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A two-variable affine enclosure. Coefficients and the remainder are
    signed intervals. Carrying the same two normalized variables through the
    calculation preserves cancellation along the guide to the global branch. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
noncomputable section

def Span.meet (a b : Span) : Span := ⟨max a.lo b.lo,min a.hi b.hi⟩
theorem Span.contains_meet {a b : Span} {x : ℝ} (ha : a.Holds x) (hb : b.Holds x) : (a.meet b).Holds x := by
  simpa [Span.meet,Span.Holds] using And.intro (max_le ha.1 hb.1) (le_min ha.2 hb.2)

def unitSpan : Span := ⟨-grid,grid⟩

structure Affine where
  base : Span
  a : Span
  d : Span
  rem : Span
  val : Span
  good : Bool
  deriving Inhabited, Repr

namespace Affine
def fluct (a d r : Span) := ((a.mul unitSpan).add (d.mul unitSpan)).add r
def make (b a d r outer : Span) (ok : Bool) : Affine :=
  ⟨b,a,d,r,(b.add (fluct a d r)).meet outer,ok⟩
def dev (m : Affine) := (fluct m.a m.d m.rem).meet (m.val.sub m.base)
def constant (s : Span) : Affine := ⟨s,.point 0,.point 0,.point 0,s,true⟩
def point (n : ℤ) := constant (.point n)
def add (s t : Affine) := make (s.base.add t.base) (s.a.add t.a) (s.d.add t.d) (s.rem.add t.rem)
  (s.val.add t.val) (s.good && t.good)
def sub (s t : Affine) := make (s.base.sub t.base) (s.a.sub t.a) (s.d.sub t.d) (s.rem.sub t.rem)
  (s.val.sub t.val) (s.good && t.good)
def mul (s t : Affine) := make (s.base.mul t.base)
  ((s.a.mul t.base).add (s.base.mul t.a)) ((s.d.mul t.base).add (s.base.mul t.d))
  (((s.rem.mul t.base).add (s.base.mul t.rem)).add (s.dev.mul t.dev)) (s.val.mul t.val) (s.good && t.good)
def inv (s : Affine) :=
  let b := s.base.inv
  let v := s.val.inv
  let k := b.mul b
  let e := s.dev
  make b ((s.a.mul k).neg) ((s.d.mul k).neg) ((((e.mul e).mul v).sub s.rem).mul k) v
    (s.good && s.base.apart && s.val.apart)
def div (s t : Affine) := s.mul t.inv
def sqrt (s : Affine) :=
  let b := s.base.root
  let v := s.val.root
  let twoB := b.add b
  let k := twoB.inv
  let q := v.add b
  let q2 := q.mul q
  let e := s.dev
  make b (s.a.mul k) (s.d.mul k) ((s.rem.sub ((e.mul e).div q2)).mul k) v
    (s.good && s.base.rootOK && s.val.rootOK && twoB.apart && q2.apart)
def ops : Ops Affine := ⟨point,add,sub,mul,div,sqrt⟩

structure Represents (s : Affine) (u v x : ℝ) : Prop where
  range : s.val.Holds x
  terms : ∃ B A D R : ℝ, s.base.Holds B ∧ s.a.Holds A ∧ s.d.Holds D ∧ s.rem.Holds R ∧ x=B+A*u+D*v+R
def Bounds (s : Affine) (u v x : ℝ) := s.good=true → s.Represents u v x

private theorem fluct_mem {a d r : Span} {A D R u v : ℝ} (ha : a.Holds A) (hd : d.Holds D)
    (hr : r.Holds R) (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) :
    (fluct a d r).Holds (A*u+D*v+R) :=
  Span.contains_add (Span.contains_add (Span.contains_mul ha hu) (Span.contains_mul hd hv)) hr

theorem make_rep {b a d r outer : Span} {ok : Bool} {B A D R u v x : ℝ} (hu : unitSpan.Holds u)
    (hv : unitSpan.Holds v) (hb : b.Holds B) (ha : a.Holds A) (hd : d.Holds D) (hr : r.Holds R)
    (hx : outer.Holds x) (eqn : x=B+A*u+D*v+R) : (make b a d r outer ok).Represents u v x := by
  refine ⟨Span.contains_meet ?_ hx,⟨B,A,D,R,hb,ha,hd,hr,eqn⟩⟩
  rw [show x=B+(A*u+D*v+R) by rw [eqn]; ring]
  exact Span.contains_add hb (fluct_mem ha hd hr hu hv)

private theorem dev_mem {s : Affine} {x u v B A D R : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (h : s.val.Holds x) (b : s.base.Holds B) (a : s.a.Holds A) (d : s.d.Holds D) (r : s.rem.Holds R)
    (eqn : x=B+A*u+D*v+R) : s.dev.Holds (x-B) := by
  refine Span.contains_meet ?_ (Span.contains_sub h b)
  rw [show x-B=A*u+D*v+R by rw [eqn]; ring]
  exact fluct_mem a d r hu hv

theorem constant_rep {s : Span} {x : ℝ} (h : s.Holds x) (u v : ℝ) : (constant s).Represents u v x := by
  have z : (Span.point 0).Holds (0:ℝ) := by simpa using Span.atPoint 0
  exact ⟨h,⟨x,0,0,0,h,z,z,z,by ring⟩⟩

theorem boundAdd {s t : Affine} {u v x y : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) (ht : t.Bounds u v y) : (s.add t).Bounds u v (x+y) := by
  intro ok
  obtain ⟨os,ot⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sx,B,A,D,R,b,a,d,r,h⟩ := hs os
  obtain ⟨ty,F,H,K,M,f,j,k,m,e⟩ := ht ot
  exact make_rep hu hv (Span.contains_add b f) (Span.contains_add a j) (Span.contains_add d k)
    (Span.contains_add r m) (Span.contains_add sx ty) (by rw [h,e]; ring)

theorem boundSub {s t : Affine} {u v x y : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) (ht : t.Bounds u v y) : (s.sub t).Bounds u v (x-y) := by
  intro ok
  obtain ⟨os,ot⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sx,B,A,D,R,b,a,d,r,h⟩ := hs os
  obtain ⟨ty,F,H,K,M,f,j,k,m,e⟩ := ht ot
  exact make_rep hu hv (Span.contains_sub b f) (Span.contains_sub a j) (Span.contains_sub d k)
    (Span.contains_sub r m) (Span.contains_sub sx ty) (by rw [h,e]; ring)

theorem boundMul {s t : Affine} {u v x y : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) (ht : t.Bounds u v y) : (s.mul t).Bounds u v (x*y) := by
  intro ok
  obtain ⟨os,ot⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sx,B,A,D,R,b,a,d,r,h⟩ := hs os
  obtain ⟨ty,F,H,K,M,f,j,k,m,e⟩ := ht ot
  have dx := dev_mem hu hv sx b a d r h
  have dy := dev_mem hu hv ty f j k m e
  refine make_rep hu hv (Span.contains_mul b f)
    (Span.contains_add (Span.contains_mul a f) (Span.contains_mul b j))
    (Span.contains_add (Span.contains_mul d f) (Span.contains_mul b k))
    (Span.contains_add (Span.contains_add (Span.contains_mul r f) (Span.contains_mul b m)) (Span.contains_mul dx dy))
    (Span.contains_mul sx ty) ?_
  rw [h,e]; ring

theorem boundInv {s : Affine} {u v x : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) : s.inv.Bounds u v (1/x) := by
  intro ok
  obtain ⟨ab,ox⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨os,ob⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨sx,B,A,D,R,b,a,d,r,h⟩ := hs os
  have dx := dev_mem hu hv sx b a d r h
  have v₀ := Span.contains_inv sx ox
  have b₀ := Span.contains_inv b ob
  have k := Span.contains_mul b₀ b₀
  refine make_rep hu hv b₀ (Span.contains_neg (Span.contains_mul a k)) (Span.contains_neg (Span.contains_mul d k))
    (Span.contains_mul (Span.contains_sub (Span.contains_mul (Span.contains_mul dx dx) v₀) r) k) v₀ ?_
  have xn := Span.nonzero sx ox
  have bn := Span.nonzero b ob
  rw [show R=x-B-A*u-D*v by linarith only [h]]
  field_simp [xn,bn] <;> ring

theorem boundDiv {s t : Affine} {u v x y : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) (ht : t.Bounds u v y) : (s.div t).Bounds u v (x/y) := by
  simpa only [div,one_div,div_eq_mul_inv,one_mul] using boundMul hu hv hs (boundInv hu hv ht)

theorem boundSqrt {s : Affine} {u v x : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (hs : s.Bounds u v x) : s.sqrt.Bounds u v (Real.sqrt x) := by
  intro ok
  obtain ⟨a₁,sqOK⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a₂,twoOK⟩ := Bool.and_eq_true_iff.mp a₁
  obtain ⟨a₃,xOK⟩ := Bool.and_eq_true_iff.mp a₂
  obtain ⟨os,bOK⟩ := Bool.and_eq_true_iff.mp a₃
  obtain ⟨sx,B,A,D,R,b,a,d,r,h⟩ := hs os
  obtain ⟨xp,_,xx⟩ := Span.contains_root sx xOK
  obtain ⟨bp,_,bb⟩ := Span.contains_root b bOK
  have dx := dev_mem hu hv sx b a d r h
  have k := Span.contains_inv (Span.contains_add bb bb) twoOK
  have q := Span.contains_add xx bb
  refine make_rep hu hv bb (Span.contains_mul a k) (Span.contains_mul d k)
    (Span.contains_mul (Span.contains_sub r (Span.contains_div (Span.contains_mul dx dx) (Span.contains_mul q q) sqOK)) k) xx ?_
  set X := Real.sqrt x
  set T := Real.sqrt B
  have bx : X^2=x := Real.sq_sqrt xp.le
  have bt : T^2=B := Real.sq_sqrt bp.le
  have den : X+T≠0 := (add_pos (Real.sqrt_pos.mpr xp) (Real.sqrt_pos.mpr bp)).ne'
  have two : T+T≠0 := (add_pos (Real.sqrt_pos.mpr bp) (Real.sqrt_pos.mpr bp)).ne'
  have tn : T≠0 := (Real.sqrt_pos.mpr bp).ne'
  rw [show R=x-B-A*u-D*v by linarith only [h],← bx,← bt]
  field_simp [den,two,tn] <;> ring_nf <;> field_simp [tn] <;> ring

theorem respects {u v : ℝ} (hu : unitSpan.Holds u) (hv : unitSpan.Holds v) :
    Respects ops realOps (fun m x => m.Bounds u v x) :=
  ⟨fun n _ => by change (constant (.point n)).Represents u v (realLiteral n)
                 rw [realLiteral_eq]; exact constant_rep (Span.atPoint n) u v,
    boundAdd hu hv,boundSub hu hv,boundMul hu hv,boundDiv hu hv,boundSqrt hu hv⟩

end Affine
end
end ChemProofs.CPERecovery.Cert
