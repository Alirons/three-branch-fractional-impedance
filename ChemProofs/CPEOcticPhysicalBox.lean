module

public import ChemProofs.CPEOwnExponents
import Mathlib.Tactic.LinearCombination

/-! Strict necessary inequalities before the two-dimensional interval cover. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision
noncomputable section

private theorem level_eq {a r n m : ℝ} (hn : 0<n) (hm : 0<m) (f : Compatible a r n m) :
    v a=w a/n+w a/m-n*m := by rw [f.1,f.2]; field_simp [hn.ne',hm.ne']; ring

private theorem short_middle {x p n m : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hm : 0<m) (mn : m<n) (fit : Compatible x p n m) : m<1/2 := by
  by_contra! big
  have hn := hm.trans mn
  have vv : 0<v x := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have ww : 0<w x := div_pos (mul_pos (by linarith [hx.2]) vv) (by norm_num)
  have small : v x≤1/8 := by unfold v; nlinarith [sq_nonneg (x-1/2)]
  have upper : 4*w x-v x≤5/24 := by unfold w; nlinarith [mul_pos hx.1 vv]
  have ndiv : w x/n<2*w x := (div_lt_iff₀ hn).mpr (by nlinarith [mul_pos ww (show 0<n-1/2 by linarith)])
  have mdiv : w x/m≤2*w x := (div_le_iff₀ hm).mpr (by nlinarith [mul_nonneg ww.le (sub_nonneg.mpr big)])
  have prod : (1:ℝ)/4≤n*m := by nlinarith [mul_nonneg (show 0≤n-1/2 by linarith) hm.le]
  linarith [level_eq hn hm fit]

private def G (T P z : ℝ) := z*(1-z)*((2-z)*T-3*P)-6*P^2

private theorem G_zero {a r n m : ℝ} (h : Compatible a r n m) : G (n+m) (n*m) a=0 := by
  have ev : a*(1-a)=2*(r*(n+m)-n*m) := by have hv := h.1; unfold v at hv; linarith only [hv]
  have ew : (2-a)*(r*(n+m)-n*m)=3*r*(n*m) := by
    have hw := h.2
    unfold w at hw
    rw [h.1] at hw
    linear_combination 3*hw
  unfold G
  linear_combination ((2-a)*(n+m)-3*(n*m))*ev+2*(n+m)*ew

private theorem descending_root {g x T P : ℝ} (g1 : g<1) (gx : g<x) (x1 : x<1)
    (tpos : 0<T) (ppos : 0<P) (fg : G T P g=0) (fx : G T P x=0) :
    T*(2-6*x+3*x^2)-3*P*(1-2*x)<0 := by
  let A := 3*P-3*T
  let B := 2*T-3*P
  have relation : T*(x^2+x*g+g^2)+A*(x+g)+B=0 := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr gx.ne'))
    rw [mul_zero]
    dsimp [A,B]; unfold G at fx fg
    linear_combination fx-fg
  have factor (z : ℝ) : G T P z=(z-x)*(z-g)*(T*z+T*(x+g)+A) := by
    unfold G at fx ⊢
    dsimp [A,B] at relation ⊢
    linear_combination fx+(z-x)*relation
  have atOne : (1-x)*(1-g)*(T*1+T*(x+g)+A)<0 := by
    rw [← factor]
    simp only [G,sub_self,mul_zero,zero_mul,zero_sub,neg_lt_zero]
    positivity
  have v1 := neg_of_mul_neg_right atOne (mul_nonneg (sub_pos.mpr x1).le (sub_pos.mpr g1).le)
  have vx : T*x+T*(x+g)+A<0 := by linarith [mul_pos tpos (sub_pos.mpr x1)]
  have eqn : T*(2-6*x+3*x^2)-3*P*(1-2*x)=(x-g)*(T*x+T*(x+g)+A) := by
    dsimp [A,B] at relation ⊢
    linear_combination relation
  rw [eqn]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr gx) vx

private theorem x_lower {x g p q n m : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (gx : g<x)
    (hm : 0<m) (mn : m<n) (small : m<1/2) (fx : Compatible x p n m) (fg : Compatible g q n m) :
    1/6<x := by
  let T := n+m
  let P := n*m
  have hn := hm.trans mn
  have ts : 0<T := add_pos hn hm
  have desc := descending_root (gx.trans hx.2) gx hx.2 ts (mul_pos hn hm) (G_zero fg) (G_zero fx)
  by_contra! tiny
  have ratio : P<T/2 := by dsimp [T,P]; nlinarith [mul_pos hn (sub_pos.mpr small)]
  have one : 0<1-2*x := by linarith
  have mid : 0<1/2-3*x+3*x^2 := by nlinarith [sq_pos_of_pos hx.1]
  change T*(2-6*x+3*x^2)-3*P*(1-2*x)<0 at desc
  nlinarith [mul_pos (sub_pos.mpr ratio) one,mul_pos ts mid]

private theorem j_increases {a d e : ℝ} (ha : a<1) (he : e<1) (de : d<e) :
    J a d<J a e := by
  apply sub_pos.mp
  rw [show J a e-J a d=(e-d)*(3-a-d-e) by unfold J; ring]
  exact mul_pos (sub_pos.mpr de) (by linarith)

private theorem x_upper {x c m : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (xc : x<c) (small : m<1/2) (eqn : S x c=m) : x<1/2 := by
  by_contra! half
  have inc := s_increases hx hx hc xc
  have bound : (1:ℝ)/2≤S x x := by
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hx.1) (sub_pos.mpr hx.2))).mpr
    have id : 2*(2-x)*J x x-3*x*(1-x)=(2*x-1)*(3*(1-x)^2+3*(1-x)+2) := by unfold J; ring
    have sign := mul_nonneg (show 0≤2*x-1 by linarith) (show 0≤3*(1-x)^2+3*(1-x)+2 by nlinarith [sq_nonneg (1-x),hx.2])
    linarith
  linarith

private theorem c_upper {x c m : ℝ} (hx : 1/6<x) (xu : x<1/2) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (small : m<1/2) (eqn : S x c=m) : c<9/10 := by
  by_contra! high
  have base : (1:ℝ)/5 < J (1/6) (9/10) := by norm_num [J]
  have sym (a b : ℝ) : J a b=J b a := by unfold J; ring
  have left : J (1/6) (9/10)<J x (9/10) := by
    rw [sym (1/6) _,sym x _]
    exact j_increases (by norm_num) (by linarith) hx
  have right : J x (9/10)≤J x c :=
    (eq_or_lt_of_le high).elim (fun e => e ▸ le_rfl) (fun lt => (j_increases (by linarith) hc.2 lt).le)
  have j := (base.trans left).trans_le right
  have den := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hc.1) (sub_pos.mpr hc.2)
  have related := (div_eq_iff den.ne').mp eqn
  have smallDen : 3*c*(1-c)≤3/10 := by nlinarith [mul_nonneg (sub_pos.mpr hc.2).le (sub_pos.mpr hc.2).le]
  have num : (3:ℝ)/10 < (2-x)*J x c := by
    nlinarith [mul_pos (show 0<2-x-3/2 by linarith) (lt_trans (by norm_num) j)]
  nlinarith [mul_pos (sub_pos.mpr small) den]

private theorem reciprocal_bound {q n m t g y : ℝ} (hq : 0<q) (hn : 0<n) (hm : 0<m) (ht : 0<t)
    (hg : g ∈ Set.Ioo (0:ℝ) 1) (hy : y<1) (fg : Compatible g q n m) (fy : Compatible y q m t) :
    1/t-1/n<3/2 := by
  have gEq := coordinate_of_compatible hq hn hm hg.2 fg
  have yEq := coordinate_of_compatible hq hm ht hy fy
  have ly : (3:ℝ)/(2-y)<3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have lg : (3:ℝ)/2<3/(2-g) := (lt_div_iff₀ (by linarith [hg.2])).mpr (by linarith [hg.1])
  linarith

structure PhysicalBox (c x : ℝ) : Prop where
  xLo : 1/6<x
  xHi : x<1/2
  order : x<c
  cHi : c<9/10
  jLo : 1/100<J x c
  short : Pencil.m c x<1/2
  reciprocal : Pencil.t c x-Pencil.n c x+3*(Pencil.t c x*Pencil.n c x)/2>0

theorem physical_box {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) : PhysicalBox c x := by
  let n := Pencil.n c x
  let m := Pencil.m c x
  let t := Pencil.t c x
  let p := Pencil.p c x
  have hm : 0<m := h.low.trans h.middle
  have hn : 0<n := hm.trans h.high
  have hp : 0<p := h.positive.1.trans h.positive.2
  have hs : 0<Pencil.S c x := add_pos hn hm
  obtain ⟨ac,ax,ag,ay⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 hs h.discPos.le h.vPos zero
  obtain ⟨_,gx,xc,_⟩ := exponent_order h.positive.1 h.positive.2 h.low h.middle h.high h.cRange h.xRange h.gRange h.yRange ac ax ag ay
  have small := short_middle h.xRange hm h.high ax
  obtain ⟨_,sm,zt⟩ := coordinates h.xRange h.cRange hp hn h.middle ax ac
  have xl := x_lower h.xRange gx hm h.high small ax ag
  have xu := x_upper h.xRange h.cRange xc small sm
  have cu := c_upper xl xu h.cRange small sm
  have gap : 1/t-1/n<3/2 := reciprocal_bound h.positive.1 hn hm h.low h.gRange h.yRange.2 ag ay
  have tn := mul_pos h.low hn
  have recip : 0<t-n+3*(t*n)/2 := by
    have ht : t≠0 := h.low.ne'
    have id : (1/t-1/n)*(t*n)=n-t := by field_simp [ht,hn.ne'] <;> ring
    nlinarith only [mul_lt_mul_of_pos_right gap tn,id]
  refine ⟨xl,xu,xc,cu,?_,small,recip⟩
  have den := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) h.cRange.1) (sub_pos.mpr h.cRange.2)
  have sx : (2-x)*J x c=m*(3*c*(1-c)) := (div_eq_iff den.ne').mp sm
  have jp : 0<J x c := by
    have pr : 0<(2-x)*J x c := sx ▸ mul_pos hm den
    exact pos_of_mul_pos_right pr (by linarith)
  by_contra! tiny
  have xs : x+c<1 := by
    by_contra! large
    have id : J x c=(x+c-1)*(2-x-c)+x*c := by unfold J; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr large) (show 0≤2-x-c by linarith),
      mul_pos (show 0<x-1/6 by linarith) h.cRange.1]
  have vxl : 1/24<v x := by unfold v; nlinarith [mul_pos (sub_pos.mpr xl) (sub_pos.mpr h.xRange.2)]
  have vcl : 1/120<v c := by unfold v; nlinarith [mul_pos (show 0<c-1/6 by linarith) (sub_pos.mpr h.cRange.2)]
  have kj : p*n*J x c=2*v x*v c := by
    apply mul_left_cancel₀ (show 2-x≠0 by linarith)
    have ww : (2-x)*v x=3*(p*n*m) := by have eqn := ax.2; unfold w at eqn; linarith
    unfold v
    unfold v at ww
    linear_combination (p*n)*sx-(c*(1-c))*ww
  have kl : 1/16<p*n := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) jp.le,
      mul_pos (sub_pos.mpr vxl) (show 0<v c by linarith)]
  have np : p<n := by
    have vdiff : 0<v c-v x := by
      rw [show v c-v x=(c-x)*(1-c-x)/2 by unfold v; ring]
      exact div_pos (mul_pos (sub_pos.mpr xc) (by linarith)) (by norm_num)
    have id : v c-v x=(n-p)*(m-t) := by rw [ac.1,ax.1]; ring
    rw [id] at vdiff
    exact sub_pos.mp (pos_of_mul_pos_left vdiff (sub_pos.mpr h.middle).le)
  have nl : 1/4<n := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) hp.le,mul_nonneg (show 0≤1/4-p by linarith) (by norm_num : (0:ℝ)≤1/4)]
  have dx := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) h.xRange.1) (sub_pos.mpr h.xRange.2)
  have tEq : (2-c)*J x c=t*(3*x*(1-x)) := (div_eq_iff dx.ne').mp zt
  have tl : t<1/10 := by
    by_contra! bad
    have dlo : 1/4<3*x*(1-x) := by nlinarith [vxl,show 2*v x=x*(1-x) by unfold v; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) dx.le,mul_pos h.cRange.1 jp]
  have ni : 1/n<4 := (div_lt_iff₀ hn).mpr (by linarith)
  have ti : 10<1/t := (lt_div_iff₀ h.low).mpr (by linarith)
  linarith

end
end ChemProofs.CPERecovery.Octic.Observation.Own
