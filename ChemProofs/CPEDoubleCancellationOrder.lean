module

public import ChemProofs.CPEDoubleCancellationSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation
noncomputable section

abbrev xa (L J R d u g : ℝ) := L-d+(J+u)-(R-g)
abbrev xb (L J R d u g : ℝ) := L+d+(J+u)-(R+g)
abbrev xc (L J R d u g : ℝ) := L+d+(J-u)-(R-g)
abbrev xd (L J R d u g : ℝ) := L-d+(J-u)-(R+g)

/-- The two interlacing, cancelling assignments with the measured residue balance. -/
structure Layout (L J R d u g : ℝ) : Prop where
  dp : 0<d
  gp : 0<g
  np : 0<L-d
  pp : 0<R-g
  tl : L-d<J+u
  tr : J+u<L+d
  kl : L-d<J-u
  kr : J-u<L+d
  balance : (L-J)*((L+R)^2+d^2-g^2)=(L+R)*((L-J)^2+d^2-u^2)
  pa : Point (xa L J R d u g) ((R-g)*(L-d)*(J+u))
  pb : Point (xb L J R d u g) ((R+g)*(L+d)*(J+u))
  pc : Point (xc L J R d u g) ((R-g)*(L+d)*(J-u))
  pd : Point (xd L J R d u g) ((R+g)*(L-d)*(J-u))

structure Ordered (L J R d u g : ℝ) : Prop where
  nlow : 3/2<L-d
  below : J<L
  large : L<R
  gu : g<u
  ud : u<d
  spaced : 1/(L-d)<g/u/d
  outer : slope (xa L J R d u g) (xc L J R d u g)<slope (xd L J R d u g) (xb L J R d u g)

theorem slope_from_increment {a b ya yb s : ℝ} (pa : Point a ya) (pb : Point b yb)
    (ab : a<b) (inc : yb-ya=(b-a)*s) : slope a b=s :=
  mul_left_cancel₀ (sub_pos.mpr ab).ne' ((chord pa pb).symm.trans inc)

theorem Layout.ordered {L J R d u g : ℝ} (f : Layout L J R d u g) : Ordered L J R d u g := by
  have lp : 0<L := by linarith only [f.np,f.dp]
  have rp : 0<R := by linarith only [f.pp,f.gp]
  have jp : 0<J := by linarith only [f.kl,f.tl,f.np]
  have tp := f.np.trans f.tl
  have kp := f.np.trans f.kl
  have mp : 0<L+d := by linarith only [lp,f.dp]
  have qp : 0<R+g := by linarith only [rp,f.gp]
  have ap := add_pos lp rp
  have ud : u<d := by linarith only [f.tr,f.kl]
  have du : -u<d := by linarith only [f.kr,f.tl]
  have u2 : 0<d^2-u^2 := by nlinarith only [mul_pos (sub_pos.mpr ud) (show 0<d+u by linarith)]
  have fac : 0<(L+R)^2+d^2-g^2 := by
    nlinarith only [mul_pos (show 0<L+R-g by linarith only [lp,f.pp])
      (show 0<L+R+g by linarith only [lp,rp,f.gp]),sq_nonneg d]
  have posE : 0<L-J := by
    have h : 0<(L-J)*((L+R)^2+d^2-g^2) := by
      rw [f.balance]; exact mul_pos ap (by nlinarith only [sq_nonneg (L-J),u2])
    exact pos_of_mul_pos_left h fac.le
  let Z := J+R+(d^2-g^2)/(L+R)
  have ez : (L-J)*Z=d^2-u^2 := by
    dsimp [Z]; field_simp [ap.ne']; linear_combination f.balance
  have zp : 0<Z := by
    have h : 0<(L-J)*Z := by rw [ez]; exact u2
    exact pos_of_mul_pos_right h posE.le
  have alo := f.pa.lo; have ahi := f.pa.hi
  have blo' := f.pb.lo; have bhi' := f.pb.hi
  have clo := f.pc.lo; have chi := f.pc.hi
  have dlo := f.pd.lo; have dhi := f.pd.hi
  dsimp only [xa] at alo ahi
  dsimp only [xb] at blo' bhi'
  dsimp only [xc] at clo chi
  dsimp only [xd] at dlo dhi
  have dw : d<3/4 := by linarith only [alo,dlo,bhi',chi]
  have gw : g<3/4 := by linarith only [blo',dlo,ahi,chi]
  have center : 3/2<L+J-R := by linarith only [alo,blo',clo,dlo]
  have nlow : 3/2<L-d := by
    by_contra! h
    have t3 : J+u<3 := by linarith only [h,dw,f.tr]
    have p3 : R-g<3 := by linarith only [h,t3,alo]
    have cap : (R-g)*(L-d)*(J+u) ≤ 3*(3/2:ℝ)*3 := by gcongr; linarith
    linarith only [cap,f.pa.lower]
  have large : L<R := by
    have p := large_positive_pole mp kp f.pc
    have q := large_positive_pole mp tp f.pb
    linarith only [p,q,f.kl,f.tl]
  have jr : J<R := (sub_pos.mp posE).trans large
  have sj : 3/2<J := by linarith only [nlow,f.tl,f.kl]
  have sp : slope (xa L J R d u g) (xc L J R d u g)=(R-g)*(J-u*(d+u)/Z) := by
    apply slope_from_increment f.pa f.pc (by dsimp [xa,xc]; linarith only [ud])
    dsimp [xa,xc]
    field_simp [zp.ne']
    linear_combination -2*(R-g)*u*ez
  have sq : slope (xd L J R d u g) (xb L J R d u g)=(R+g)*(J+u*(d-u)/Z) := by
    apply slope_from_increment f.pd f.pb (by dsimp [xd,xb]; linarith only [du])
    dsimp only [xd,xb]
    apply mul_right_cancel₀ zp.ne'
    have frac := div_mul_cancel₀ (u*(d-u)) zp.ne'
    linear_combination 2*(R+g)*u*ez-2*(d+u)*(R+g)*frac
  have zdif : Z/2*(slope (xd L J R d u g) (xb L J R d u g)-
      slope (xa L J R d u g) (xc L J R d u g))=g*(J*Z-u^2)+R*d*u := by
    rw [sp,sq]; field_simp [zp.ne']; ring
  have za : (L+R)*Z=(L+R)*(J+R)+d^2-g^2 := by
    dsimp [Z]; field_simp [ap.ne']; ring
  have zl : J+R-g<Z := by
    have zz : 0<(Z-(J+R-g))*(L+R) := by
      nlinarith only [za,mul_pos f.gp (show 0<L+R-g by linarith only [lp,f.pp]),sq_nonneg d]
    exact sub_pos.mp (pos_of_mul_pos_left zz ap.le)
  have zstrong : R*d<J*Z-u^2 := by
    have dj : d<J := by linarith only [sj,dw]
    have dd : d<J-g := by linarith only [sj,dw,gw]
    have prod := mul_lt_mul_of_pos_left dd f.dp
    have prod' := mul_lt_mul_of_pos_right dj (show 0<J-g by linarith)
    nlinarith only [prod,prod',mul_pos jp (sub_pos.mpr zl),u2,mul_pos rp (sub_pos.mpr dj)]
  have alt : g<u ∨ g< -u := by
    by_contra! bad
    have grow := secants_increase f.pa f.pb f.pc f.pd
      (by dsimp [xa,xd]; linarith only [bad.2])
      (by dsimp [xc,xb]; linarith only [bad.1])
      (by dsimp [xa,xb,xc,xd]; linarith only [f.gp])
    have pos : 0<g*(J*Z-u^2)+R*d*u := by
      nlinarith only [mul_pos f.gp (sub_pos.mpr zstrong),
        mul_nonneg (mul_pos rp f.dp).le (show 0≤g+u by linarith only [bad.2])]
    have neg := mul_neg_of_pos_of_neg (show 0<Z/2 by positivity) (sub_neg.mpr grow)
    linarith only [zdif,pos,neg]
  have un : u≠0 := by rcases alt with h|h <;> intro z <;> linarith only [h,z,f.gp]
  let b := g/u
  let B := b/d
  have bu : b*u=g := div_mul_cancel₀ g un
  have bd : B*d=b := div_mul_cancel₀ b f.dp.ne'
  have bs : b^2<1 := by
    have gg : 0<u^2-g^2 := by
      rcases alt with h|h
      · nlinarith only [mul_pos (sub_pos.mpr h) (show 0<u+g by linarith only [h,f.gp])]
      · nlinarith only [mul_pos (sub_pos.mpr h) (show 0< -u+g by linarith only [h,f.gp])]
    have z : 0<(1-b^2)*u^2 := by rw [← bu] at gg; nlinarith only [gg]
    exact sub_pos.mp (pos_of_mul_pos_left z (sq_nonneg u))
  have blo : -1<b := by
    by_contra! h
    nlinarith only [bs,mul_nonneg (show 0≤ -1-b by linarith) (show 0≤1-b by linarith)]
  have bhi : b<1 := by
    by_contra! h
    nlinarith only [bs,mul_nonneg (show 0≤b-1 by linarith) (show 0≤b+1 by linarith)]
  let sl := slope (xd L J R d u g) (xa L J R d u g)
  let sr := slope (xc L J R d u g) (xb L J R d u g)
  have lbal : (1+b)*sl=(L-d)*(R-J*b) := by
    have ch := chord f.pd f.pa
    change _ = (_ - _) * sl at ch
    dsimp only [xa,xd] at ch
    rw [← bu] at ch
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) un)
    linear_combination -ch
  have rbal : (1-b)*sr=(L+d)*(R+J*b) := by
    have ch := chord f.pc f.pb
    change _ = (_ - _) * sr at ch
    dsimp only [xc,xb] at ch
    rw [← bu] at ch
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) un)
    linear_combination -ch
  let G := (sr-sl)/(2*d)
  have gg : (2*d)*G=sr-sl := by dsimp [G]; field_simp [f.dp.ne']
  have stat : (1-b^2)*(G-R)=B*(R+J)*(L+d*b) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) f.dp.ne')
    linear_combination (1-b^2)*gg+(1+b)*rbal-(1-b)*lbal-2*(R+J)*(L+d*b)*bd
  have gd : g<d := by rcases alt with z|z <;> linarith only [z,ud,du]
  have limits := curvature_gain f.pa f.pb f.pc f.pd
    (by dsimp [xd,xc]; linarith only [f.dp,f.gp])
    (by dsimp [xa,xb]; linarith only [gd]) f.dp
    (by dsimp [xa,xb,xc,xd]; ring) gg
  have yn : R*(L-d)^2<(R+g)*(L-d)*(J-u) := by
    nlinarith only [mul_pos (mul_pos rp f.np) (sub_pos.mpr f.kl),mul_pos (mul_pos f.gp f.np) kp]
  have bigB := spacing nlow f.dp dw (show L=(L-d)+d by ring) jp jr
    (by linarith only [center,posE]) blo bhi bd stat limits.1
    (by nlinarith only [yn,limits.2])
  have Bp := (one_div_pos.mpr f.np).trans bigB
  have bp : 0<b := bd ▸ mul_pos Bp f.dp
  have up : 0<u := pos_of_mul_pos_right (show 0<b*u by rw [bu]; exact f.gp) bp.le
  have gu : g<u := by rcases alt with z|z; exact z; linarith only [z,up,f.gp]
  have outer : slope (xa L J R d u g) (xc L J R d u g) <
      slope (xd L J R d u g) (xb L J R d u g) := by
    have pos := add_pos (mul_pos f.gp (show 0<J*Z-u^2 by linarith only [zstrong,mul_pos rp f.dp]))
      (mul_pos (mul_pos rp f.dp) up)
    have z : 0 < Z/2*(slope (xd L J R d u g) (xb L J R d u g)-
       slope (xa L J R d u g) (xc L J R d u g)) := by rw [zdif]; exact pos
    exact sub_pos.mp (pos_of_mul_pos_right z (by positivity))
  exact ⟨nlow,sub_pos.mp posE,large,gu,ud,bigB,outer⟩

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
