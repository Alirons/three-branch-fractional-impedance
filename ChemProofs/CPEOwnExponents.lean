module

public import ChemProofs.CPEOcticRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Fixed exponents of a single physical circuit in the octic ambiguity class. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision
open Collision.DoubleCancellation (PhysicalPoleTest physical_pole_test_iff)
noncomputable section

private theorem vpos {a : ℝ} (ha : 0<a ∧ a<1) : 0<v a := by
  unfold v; exact div_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) (by norm_num)

private theorem wpos {a : ℝ} (ha : 0<a ∧ a<1) : 0<w a := by
  unfold w; exact div_pos (mul_pos (by linarith [ha.2]) (vpos ha)) (by norm_num)

def offset (a s : ℝ) := (w a/s-v a)/s
def shift (a s : ℝ) := a+s+offset a s
def positive (a s : ℝ) := (Real.sqrt ((offset a s)^2+4*(w a/s))-offset a s)/2
def extra (a s : ℝ) := (Real.sqrt ((offset a s)^2+4*(w a/s))+offset a s)/2

theorem roots {a s : ℝ} (ha : 0<a ∧ a<1) (hs : 0<s) :
    0<positive a s ∧ 0<extra a s ∧ extra a s-positive a s=offset a s ∧
    positive a s*extra a s=w a/s := by
  have k := div_pos (wpos ha) hs
  have ds := Real.sq_sqrt (show 0≤(offset a s)^2+4*(w a/s) by nlinarith [sq_nonneg (offset a s)])
  have mul : positive a s*extra a s=w a/s := by
    unfold positive extra; linear_combination ds/4
  have sum : 0≤positive a s+extra a s := by
    unfold positive extra; linarith only [Real.sqrt_nonneg ((offset a s)^2+4*(w a/s))]
  rcases mul_pos_iff.mp (show 0<positive a s*extra a s by rw [mul]; exact k) with h|h
  · exact ⟨h.1,h.2,by unfold positive extra; ring,mul⟩
  · linarith only [h.1,h.2,sum]

theorem coefficients {a s : ℝ} (ha : 0<a ∧ a<1) (hs : 0<s) :
    Compatible a (positive a s) s (extra a s) := by
  obtain ⟨_,_,gap,prod⟩ := roots ha hs
  have off : offset a s*s=w a/s-v a := div_mul_cancel₀ _ hs.ne'
  have ww : w a/s*s=w a := div_mul_cancel₀ _ hs.ne'
  constructor
  · linear_combination off + s*gap - prod
  · linear_combination -ww - s*prod

theorem recover {a s r u : ℝ} (ha : 0<a ∧ a<1) (hs : 0<s) (hr : 0<r)
    (fit : Compatible a r s u) : positive a s=r ∧ extra a s=u := by
  obtain ⟨_,hu,gap,prod⟩ := roots ha hs
  have old : w a/s=r*u := (div_eq_iff hs.ne').mpr (by rw [fit.2]; ring)
  have diff : u-r=offset a s := by
    unfold offset; apply (eq_div_iff hs.ne').mpr; rw [old,fit.1]; ring
  have eqn : (positive a s-r)*(extra a s+r)=0 := by
    calc
      _ = positive a s*extra a s-r*u+r*((u-r)-(extra a s-positive a s)) := by ring
      _ = 0 := by rw [prod,old,diff,gap]; ring
  have e := (mul_eq_zero.mp eqn).resolve_right (add_pos hu hr).ne'
  exact ⟨sub_eq_zero.mp e,by linarith only [e,gap,diff]⟩

theorem recovers_shift {A : Branch} {r s u : ℝ} (hs : 0<s) (hr : 0<r)
    (f : Factors A r s u) : A.h=shift A.a s := by
  obtain ⟨rr,uu⟩ := recover ⟨A.ha,A.ha'⟩ hs hr (compatible_of_factor A f)
  obtain ⟨_,_,gap,_⟩ := roots ⟨A.ha,A.ha'⟩ hs
  rw [rr,uu] at gap
  have f₀ := f 0
  have f₁ := f 1
  have f₂ := f (-1)
  unfold Branch.val Branch.e at f₀ f₁ f₂
  unfold shift; linear_combination (f₁+f₂)/2-f₀+gap

/-- The high positive pole has exponent α. In each alternative the last two
    tests are exactly the two competing branch denominators. -/
def Alternatives (α β p q s j k : ℝ) : Prop :=
  (β<α ∧ j<k ∧ k<s ∧ PhysicalPoleTest p s k ∧ PhysicalPoleTest q k j) ∨
  (α<β ∧ k<s ∧ s<j ∧ PhysicalPoleTest p j k ∧ PhysicalPoleTest q j s)

structure Pass (α β s : ℝ) : Prop where
  highRange : 0<α ∧ α<1
  lowRange : 0<β ∧ β<1
  shared : 0<s
  highShift : 0<shift α s
  lowShift : 0<shift β s
  poleOrder : positive β s<positive α s
  alternatives : Alternatives α β (positive α s) (positive β s) s (extra α s) (extra β s)

theorem diagonal (a s : ℝ) : ¬Pass a a s := fun h => (lt_irrefl _) h.poleOrder

def J (a d : ℝ) := 3*(a+d)-2-a^2-a*d-d^2
def S (a d : ℝ) := (2-a)*J a d/(3*d*(1-d))
def Z (a d : ℝ) := (2-d)*J a d/(3*a*(1-a))

/-- Eliminate the retained positive and negative root from the smaller-exponent
    branch and its rival. The two discarded magnitudes are S and Z. -/
theorem coordinates {a d r u s z : ℝ} (ha : 0<a ∧ a<1) (hd : 0<d ∧ d<1)
    (hr : 0<r) (hu : 0<u) (zs : z<s) (f : Compatible a r u s) (g : Compatible d r u z) :
    a<d ∧ S a d=s ∧ Z a d=z := by
  have va := vpos ha
  have vd := vpos hd
  have cross : (d-a)*v a*v d=3*(r*u)^2*(s-z) := by
    calc
      _ = 3*(w a*v d-w d*v a) := by unfold w; ring
      _ = _ := by rw [f.2,g.2,f.1,g.1]; ring
  have sign : 0<(d-a)*v a*v d := by
    rw [cross]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hr hu))) (sub_pos.mpr zs)
  have ad : a<d := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) va.le) vd.le)) sign
  have dif : (d-a)*J a d=6*(r*u)*(s-z) := by
    calc
      _ = 6*(w a-w d) := by unfold J w v; ring
      _ = _ := by rw [f.2,g.2]; ring
  have kj : (r*u)*J a d=2*v a*v d := by
    apply mul_left_cancel₀ (sub_pos.mpr ad).ne'
    linear_combination (r*u)*dif-2*cross
  refine ⟨ad,?_,?_⟩
  · unfold S; apply (div_eq_iff (mul_pos (mul_pos (by norm_num) hd.1) (sub_pos.mpr hd.2)).ne').mpr
    apply mul_left_cancel₀ va.ne'
    calc
      _ = 3*w a*J a d := by unfold w; ring
      _ = 3*s*((r*u)*J a d) := by rw [f.2]; ring
      _ = _ := by rw [kj]; unfold v; ring
  · unfold Z; apply (div_eq_iff (mul_pos (mul_pos (by norm_num) ha.1) (sub_pos.mpr ha.2)).ne').mpr
    apply mul_left_cancel₀ vd.ne'
    calc
      _ = 3*w d*J a d := by unfold w; ring
      _ = 3*z*((r*u)*J a d) := by rw [g.2]; ring
      _ = _ := by rw [kj]; unfold v; ring

theorem s_increases {a d e : ℝ} (ha : 0<a ∧ a<1) (hd : 0<d ∧ d<1)
    (he : 0<e ∧ e<1) (de : d<e) : S a d<S a e := by
  have h₁ := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) hd.1) (sub_pos.mpr hd.2)
  have h₂ := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) he.1) (sub_pos.mpr he.2)
  unfold S; apply (div_lt_div_iff₀ h₁ h₂).mpr
  apply sub_pos.mp
  have identity : (2-a)*J a e*(3*d*(1-d))-(2-a)*J a d*(3*e*(1-e)) =
      3*(2-a)^2*(e-d)*((1-a)*(1-d)*(1-e)+a*d*e) := by unfold J; ring
  rw [identity]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [ha.2])))
    (sub_pos.mpr de)) (add_pos (mul_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hd.2))
      (sub_pos.mpr he.2)) (mul_pos (mul_pos ha.1 hd.1) he.1))

private theorem z_increases {a d e : ℝ} (ha : 0<a ∧ a<1) (de : d<e) (he : e<1)
    (small : Z a e<2/3) : Z a d<Z a e := by
  have den := mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) ha.1) (sub_pos.mpr ha.2)
  have sm := (div_lt_iff₀ den).mp small
  have last : 0<(2-1)*J a 1-(2-e)*J a e := by
    unfold J at sm ⊢
    nlinarith only [sm,sq_pos_of_pos ha.1]
  have id : (1-e)*((2-e)*J a e-(2-d)*J a d) =
      (e-d)*((2-1)*J a 1-(2-e)*J a e+(1-e)*(1-d)*(4-a-d-e)) := by unfold J; ring
  have pos := mul_pos (sub_pos.mpr de) (add_pos last (mul_pos
    (mul_pos (sub_pos.mpr he) (sub_pos.mpr (de.trans he))) (by linarith [ha.2] : 0<4-a-d-e)))
  rw [← id] at pos
  exact div_lt_div_of_pos_right (sub_pos.mp (pos_of_mul_pos_right pos (sub_pos.mpr he).le)) den

private theorem short_root {b r s z : ℝ} (hb : 0<b ∧ b<1) (hz : 0<z) (zs : z<s)
    (f : Compatible b r s z) : z<2/3 := by
  have hs := hz.trans zs
  have vb := vpos hb
  have wb := wpos hb
  have vbmax : v b≤1/8 := by unfold v; nlinarith only [sq_nonneg (2*b-1)]
  have wbmax : w b<1/12 := by
    unfold w; nlinarith only [mul_pos hb.1 vb,vbmax]
  have id : (s*z)^2+v b*(s*z)=w b*(s+z) := by rw [f.1,f.2]; ring
  have rel : s*z^2<2*w b := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right (a:=s) _ hs.le
    nlinarith only [id,mul_pos vb (mul_pos hs hz),mul_pos wb (sub_pos.mpr zs)]
  by_contra! h
  have u : (2/3:ℝ)^2≤z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤z+2/3)]
  have bad := mul_le_mul h u (sq_nonneg _) hz.le
  nlinarith only [bad,rel,wbmax,mul_pos (sub_pos.mpr zs) (sq_pos_of_pos hz)]

private theorem level {b r s z : ℝ} (hs : 0<s) (hz : 0<z) (f : Compatible b r s z) :
    v b=w b/s+w b/z-s*z := by rw [f.1,f.2]; field_simp [hs.ne',hz.ne']; ring

structure Candidate (a b d : ℝ) : Prop where
  after : a<d
  upper : d<1
  pos : 0<Z a d
  order : Z a d<S a d
  short : Z a d<2/3
  equation : v b=w b/S a d+w b/Z a d-S a d*Z a d

/-- An explicit polynomial in the candidate exponent d, with coefficients
    determined by the two input exponents. Its leading term is (2-a)^2*d^8. -/
def eliminant (a b d : ℝ) : ℝ :=
  let c := 3*a*(1-a)
  let e := 3*d*(1-d)
  w b*e*c*((2-a)*c+(2-d)*e) - v b*(2-a)*(2-d)*J a d*e*c -
    (2-a)^2*(2-d)^2*(J a d)^3

theorem eliminant_iff {a b d : ℝ} (ha : 0<a ∧ a<1) (hd : 0<d ∧ d<1)
    (ss : 0<S a d) (zz : 0<Z a d) :
    eliminant a b d=0 ↔ v b=w b/S a d+w b/Z a d-S a d*Z a d := by
  have ca := (mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) ha.1) (sub_pos.mpr ha.2)).ne'
  have ed := (mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) hd.1) (sub_pos.mpr hd.2)).ne'
  have jn : J a d≠0 := by intro bad; simp [Z,bad] at zz
  have identity : eliminant a b d*J a d =
      (3*d*(1-d)*(3*a*(1-a)))^2*
        (w b*(S a d+Z a d)-v b*(S a d*Z a d)-(S a d*Z a d)^2) := by
    unfold eliminant S Z
    field_simp [ca,ed,ha.1.ne',hd.1.ne',(sub_pos.mpr ha.2).ne',(sub_pos.mpr hd.2).ne']
  have weight := pow_ne_zero 2 (mul_ne_zero ed ca)
  have eqn : eliminant a b d=0 ↔
      w b*(S a d+Z a d)-v b*(S a d*Z a d)-(S a d*Z a d)^2=0 := by
    constructor
    · intro he
      rw [he,zero_mul] at identity
      exact (mul_eq_zero.mp identity.symm).resolve_left weight
    · intro he
      rw [he,mul_zero] at identity
      exact (mul_eq_zero.mp identity).resolve_right jn
  rw [eqn]
  constructor
  · intro he
    field_simp [ss.ne',zz.ne'] <;> linear_combination -he
  · intro he
    rw [he]
    field_simp [ss.ne',zz.ne'] <;> ring

theorem candidate_of_factors {a b d r u s z q : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1)
    (hd : 0<d ∧ d<1) (hr : 0<r) (hu : 0<u) (hz : 0<z) (zs : z<s)
    (f : Compatible a r u s) (g : Compatible d r u z) (k : Compatible b q s z) :
    Candidate a b d ∧ S a d=s := by
  obtain ⟨ad,ss,zz⟩ := coordinates ha hd hr hu zs f g
  refine ⟨⟨ad,hd.2,by simpa [zz],by simpa [zz,ss],?_,?_⟩,ss⟩
  · rw [zz]; exact short_root hb hz zs k
  · rw [ss,zz]; exact level (hz.trans zs) hz k

theorem candidate_unique {a b d e : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1)
    (h : Candidate a b d) (k : Candidate a b e) : d=e := by
  have excludes {d e : ℝ} (h : Candidate a b d) (k : Candidate a b e) (de : d<e) : False := by
    have si := s_increases ha ⟨ha.1.trans h.after,h.upper⟩ ⟨ha.1.trans k.after,k.upper⟩ de
    have zi := z_increases ha de k.upper k.short
    have hs := h.pos.trans h.order
    have x := div_lt_div_of_pos_left (wpos hb) hs si
    have y := div_lt_div_of_pos_left (wpos hb) h.pos zi
    have p := mul_lt_mul_of_pos_right si h.pos
    have q := mul_lt_mul_of_pos_left zi (k.pos.trans k.order)
    linarith only [h.equation,k.equation,x,y,p,q]
  exact le_antisymm (le_of_not_gt (excludes k h)) (le_of_not_gt (excludes h k))

private theorem swap_fit {a r j k : ℝ} (f : Compatible a r j k) : Compatible a r k j :=
  ⟨by rw [f.1]; ring,by rw [f.2]; ring⟩

private theorem extract_candidate {a b s : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hs : 0<s)
    (zs : extra b s<s) (test : PhysicalPoleTest (positive a s) (extra a s) (extra b s)) :
    ∃ d, Candidate a b d ∧ S a d=s := by
  obtain ⟨D,_,_,f⟩ := (physical_pole_test_iff _ _ _ 1).mp test
  exact ⟨D.a,candidate_of_factors ha hb ⟨D.ha,D.ha'⟩ (roots ha hs).1 (roots ha hs).2.1
    (roots hb hs).2.1 zs (swap_fit (coefficients ha hs)) (compatible_of_factor D f) (coefficients hb hs)⟩

private theorem sorted_candidate {α β s : ℝ} (h : Pass α β s) :
    ∃ d, Candidate (min α β) (max α β) d ∧ S (min α β) d=s := by
  rcases h.alternatives with ⟨ba,jk,ks,_,t⟩ | ⟨ab,ks,_,t,_⟩
  · rw [min_eq_right ba.le,max_eq_left ba.le]
    exact extract_candidate h.lowRange h.highRange h.shared (jk.trans ks) t
  · rw [min_eq_left ab.le,max_eq_right ab.le]
    exact extract_candidate h.highRange h.lowRange h.shared ks t

/-- Fixed exponents of one circuit allow at most one shared pole and hence at
    most one ordered pair of normalized conductances. -/
theorem pass_unique {α β s t : ℝ} (h : Pass α β s) (k : Pass α β t) : s=t := by
  obtain ⟨d,hd,hs⟩ := sorted_candidate h
  obtain ⟨e,he,ht⟩ := sorted_candidate k
  have lo : 0<min α β ∧ min α β<1 :=
    ⟨lt_min h.highRange.1 h.lowRange.1,lt_of_le_of_lt (min_le_left _ _) h.highRange.2⟩
  have hi : 0<max α β ∧ max α β<1 :=
    ⟨lt_of_lt_of_le h.highRange.1 (le_max_left _ _),max_lt h.highRange.2 h.lowRange.2⟩
  rw [candidate_unique lo hi hd he] at hs
  exact hs.symm.trans ht

def Conductances (α β h₁ h₂ : ℝ) : Prop :=
  ∃ s, Pass α β s ∧ h₁=shift α s ∧ h₂=shift β s

theorem conductances_unique {α β h₁ h₂ k₁ k₂ : ℝ} (h : Conductances α β h₁ h₂)
    (k : Conductances α β k₁ k₂) : h₁=k₁ ∧ h₂=k₂ := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  obtain ⟨t,ht,rfl,rfl⟩ := k
  exact ⟨congrArg (shift α) (pass_unique hs ht),congrArg (shift β) (pass_unique hs ht)⟩

/-- Double negative pole and double central exponent at the right endpoint. -/
theorem endpoint_identity (x : ℝ) (hx : 1-2*x≠0) :
    let m := 2*(2-6*x+3*x^2)/(3*(1-2*x))
    27*(2*x-1)^3*(2*w x-m*v x-m^3)=
      (12*x^3-36*x^2+33*x-8)*(15*x^3-54*x^2+39*x-8) := by
  dsimp only
  unfold w v
  field_simp [hx]
  ring

private theorem swap_f {A : Branch} {p j k : ℝ} (f : Factors A p j k) : Factors A p k j :=
  fun z => by rw [f]; ring

private theorem test_of_factor {A : Branch} {p j k : ℝ} (ha : 0<A.h) (f : Factors A p j k) :
    PhysicalPoleTest p j k := (physical_pole_test_iff _ _ _ A.b).mpr ⟨A,ha,rfl,f⟩

private theorem pass_of_factors {A V : Branch} {p q s j k : ℝ}
    (hq : 0<q) (qp : q<p) (hs : 0<s) (ha : 0<A.h) (hv : 0<V.h)
    (fa : Factors A p s j) (fv : Factors V q s k) (al : Alternatives A.a V.a p q s j k) :
    Pass A.a V.a s ∧ A.h=shift A.a s ∧ V.h=shift V.a s := by
  have hp := hq.trans qp
  obtain ⟨rp,ej⟩ := recover ⟨A.ha,A.ha'⟩ hs hp (compatible_of_factor A fa)
  obtain ⟨rq,ek⟩ := recover ⟨V.ha,V.ha'⟩ hs hq (compatible_of_factor V fv)
  have aa := recovers_shift hs hp fa
  have vv := recovers_shift hs hq fv
  exact ⟨⟨⟨A.ha,A.ha'⟩,⟨V.ha,V.ha'⟩,hs,aa ▸ ha,vv ▸ hv,by simpa [rp,rq] using qp,
    by simpa [rp,rq,ej,ek] using al⟩,aa,vv⟩

private theorem passes_generated {A V U B : Branch} {p q : ℝ} (hq : 0<q) (qp : q<p)
    (ha : 0<A.h) (hv : 0<V.h) (hu : 0<U.h) (hb : 0<B.h) (g : Generated A V U B p q) :
    (∃ s, Pass A.a V.a s ∧ A.h=shift A.a s ∧ V.h=shift V.a s) ∧
    (∃ s, Pass U.a B.a s ∧ U.h=shift U.a s ∧ B.h=shift B.a s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,tm,mn,fa,fv,fu,fb,_⟩ := g
  obtain ⟨_,vx,xc,cy⟩ := exponent_order hq qp ht tm mn ⟨A.ha,A.ha'⟩ ⟨U.ha,U.ha'⟩
    ⟨V.ha,V.ha'⟩ ⟨B.ha,B.ha'⟩ (compatible_of_factor A fa) (compatible_of_factor U fu)
    (compatible_of_factor V fv) (compatible_of_factor B fb)
  exact ⟨⟨_,pass_of_factors hq qp ((ht.trans tm).trans mn) ha hv fa fv
    (Or.inl ⟨vx.trans xc,tm,mn,test_of_factor hu fu,test_of_factor hb fb⟩)⟩,
    ⟨_,pass_of_factors hq qp (ht.trans tm) hu hb (swap_f fu) fb
    (Or.inr ⟨xc.trans cy,tm,mn,test_of_factor ha fa,test_of_factor hv fv⟩)⟩⟩

/-- Read both pairs of conductances directly on the physical residual curve. -/
theorem conductances_of_pencil {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) :
    Conductances c (Pencil.g c x) (c+Pencil.n c x+Pencil.t c x-Pencil.p c x)
      (Pencil.g c x+Pencil.n c x+Pencil.m c x-Pencil.q c x) ∧
    Conductances x (Pencil.y c x) (x+Pencil.n c x+Pencil.m c x-Pencil.p c x)
      (Pencil.y c x+Pencil.m c x+Pencil.t c x-Pencil.q c x) := by
  have hm := h.low.trans h.middle
  have hn := hm.trans h.high
  have hs : 0<Pencil.S c x := add_pos hn hm
  obtain ⟨ac,ax,ag,ay⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 hs h.discPos.le h.vPos zero
  obtain ⟨_,gx,xc,cy⟩ := exponent_order h.positive.1 h.positive.2 h.low h.middle h.high
    h.cRange h.xRange h.gRange h.yRange ac ax ag ay
  let A := mkBranch c (Pencil.p c x) (Pencil.n c x) (Pencil.t c x) 1 h.cRange.1 h.cRange.2
  let V := mkBranch (Pencil.g c x) (Pencil.q c x) (Pencil.n c x) (Pencil.m c x) 1 h.gRange.1 h.gRange.2
  let U := mkBranch x (Pencil.p c x) (Pencil.n c x) (Pencil.m c x) 1 h.xRange.1 h.xRange.2
  let B := mkBranch (Pencil.y c x) (Pencil.q c x) (Pencil.m c x) (Pencil.t c x) 1 h.yRange.1 h.yRange.2
  have fa : Factors A _ _ _ := mk_val h.cRange.1 h.cRange.2 ac
  have fv : Factors V _ _ _ := mk_val h.gRange.1 h.gRange.2 ag
  have fu : Factors U _ _ _ := mk_val h.xRange.1 h.xRange.2 ax
  have fb : Factors B _ _ _ := mk_val h.yRange.1 h.yRange.2 ay
  obtain ⟨ta,tv,tu,tb⟩ := (residual_iff_denominators h).mp zero
  exact ⟨⟨_,pass_of_factors h.positive.1 h.positive.2 hn h.shifts.1 h.shifts.2.1 fa fv
    (Or.inl ⟨gx.trans xc,h.middle,h.high,tu,tb⟩)⟩,
    ⟨_,pass_of_factors h.positive.1 h.positive.2 hm h.shifts.2.2.1 h.shifts.2.2.2 (swap_f fu) fb
    (Or.inr ⟨xc.trans cy,h.middle,h.high,ta,tv⟩)⟩⟩

/-- Completeness for an arbitrary ambiguous full octic record. The two
    exponents and both returned conductances belong to its first circuit. -/
theorem from_record {A V D U B W : Branch} {d e : ℝ} {N Q : Polynomial ℝ}
    (I : Global.Physical A V D) (K : Global.Physical U B W)
    (hi : I.poles.q<I.poles.p) (hk : K.poles.q<K.poles.p) (o : Record d A V D N Q)
    (same : Same d A V D e U B W) (diff : bag A V D≠bag U B W) :
    ∃ s, Pass A.a V.a s ∧ A.h=shift A.a s ∧ V.h=shift V.a s := by
  obtain ⟨_,_,g|g⟩ := (ambiguity_iff I K hi hk o).mp ⟨same,diff⟩
  · exact (passes_generated I.poles.hq hi I.ha I.hb K.ha K.hb g).1
  · exact (passes_generated I.poles.hq hi K.ha K.hb I.ha I.hb g).2

private theorem original_test {a s : ℝ} (ha : 0<a ∧ a<1) (hs : 0<s) (hh : 0<shift a s) :
    PhysicalPoleTest (positive a s) s (extra a s) := by
  have gap := (roots ha hs).2.2.1
  apply (physical_pole_test_iff _ _ _ 1).mpr
  refine ⟨mkBranch a (positive a s) s (extra a s) 1 ha.1 ha.2,?_,rfl,mk_val ha.1 ha.2 (coefficients ha hs)⟩
  change 0<a+s+extra a s-positive a s
  unfold shift at hh; linarith only [hh,gap]

private theorem swap_test {p j k : ℝ} (h : PhysicalPoleTest p j k) : PhysicalPoleTest p k j := by
  obtain ⟨A,ha,_,f⟩ := (physical_pole_test_iff _ _ _ 1).mp h
  exact test_of_factor ha (swap_f f)

private theorem identifies {A : Branch} {a s : ℝ} (ha : 0<a ∧ a<1) (hs : 0<s)
    (f : Factors A (positive a s) s (extra a s)) : A.a=a ∧ A.h=shift a s := by
  have f₁ := compatible_of_factor A f
  have f₂ := coefficients ha hs
  have vv := f₁.1.trans f₂.1.symm
  have ww := f₁.2.trans f₂.2.symm
  unfold w at ww
  rw [vv] at ww
  have eqn : A.a=a := by
    apply mul_right_cancel₀ (vpos ha).ne'
    linear_combination -3*ww
  exact ⟨eqn,by simpa [eqn] using recovers_shift hs (roots ha hs).1 f⟩

/-- Soundness. At any positive weight scale, an accepted pole constructs two
    different physical realizations with the same impedance and a reduced octic.
    The disjunction identifies which realization carries the input exponents. -/
theorem to_record {α β s l weight : ℝ} (h : Pass α β s) (D : Branch) (d : ℝ)
    (scale : 0<weight) (hd : D.h=0) (wd : 0<D.b) (hl : 0<l) (dl : D.val l=0)
    (pl : positive α s≠l) (ql : positive β s≠l) :
    ∃ (A V U B : Branch) (N Q : Polynomial ℝ),
      0<A.h ∧ 0<V.h ∧ 0<U.h ∧ 0<B.h ∧ 0<A.b ∧ 0<V.b ∧ 0<U.b ∧ 0<B.b ∧
      Same d A V D d U B D ∧ bag A V D≠bag U B D ∧ Record d A V D N Q ∧
      ((A.a=α ∧ V.a=β ∧ A.h=shift α s ∧ V.h=shift β s) ∨
       (U.a=α ∧ B.a=β ∧ U.h=shift α s ∧ B.h=shift β s)) := by
  have hp := (roots h.highRange h.shared).1
  have hs := h.shared
  have hq := (roots h.lowRange h.shared).1
  have hj := (roots h.highRange h.shared).2.1
  have hk := (roots h.lowRange h.shared).2.1
  have t₁ := original_test h.highRange h.shared h.highShift
  have t₂ := original_test h.lowRange h.shared h.lowShift
  rcases h.alternatives with ⟨_,jk,ks,tu,tb⟩ | ⟨_,ks,sj,ta,tv⟩
  · obtain ⟨A,V,U,B,N,Q,ha,hv,hu,hb,fa,fv,_,_,wa,wv,wu,wb,same,diff,rec⟩ :=
      (denominators_iff D d hq h.poleOrder hj jk ks scale hd wd hl dl pl ql).mp ⟨t₁,t₂,tu,tb⟩
    obtain ⟨aa,ah⟩ := identifies h.highRange h.shared fa
    obtain ⟨vv,vh⟩ := identifies h.lowRange h.shared fv
    refine ⟨A,V,U,B,N,Q,ha,hv,hu,hb,?_,?_,?_,?_,same,diff,rec,Or.inl ⟨aa,vv,ah,vh⟩⟩
    all_goals first | rw [wa] | rw [wv] | rw [wu] | rw [wb]
    all_goals first
      | exact mul_pos scale (mul_pos (by positivity) (sub_pos.mpr (jk.trans ks)))
      | exact mul_pos scale (mul_pos (by positivity) (sub_pos.mpr jk))
  · obtain ⟨A,V,U,B,N,Q,ha,hv,hu,hb,_,_,fu,fb,wa,wv,wu,wb,same,diff,rec⟩ :=
      (denominators_iff D d hq h.poleOrder hk ks sj scale hd wd hl dl pl ql).mp ⟨ta,tv,swap_test t₁,t₂⟩
    obtain ⟨uu,uh⟩ := identifies h.highRange h.shared (swap_f fu)
    obtain ⟨bb,bh⟩ := identifies h.lowRange h.shared fb
    refine ⟨A,V,U,B,N,Q,ha,hv,hu,hb,?_,?_,?_,?_,same,diff,rec,Or.inr ⟨uu,bb,uh,bh⟩⟩
    all_goals first | rw [wa] | rw [wv] | rw [wu] | rw [wb]
    all_goals first
      | exact mul_pos scale (mul_pos (by positivity) (sub_pos.mpr (ks.trans sj)))
      | exact mul_pos scale (mul_pos (by positivity) (sub_pos.mpr ks))

end
end ChemProofs.CPERecovery.Octic.Observation.Own
