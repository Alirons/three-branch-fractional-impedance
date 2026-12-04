module

public import ChemProofs.CPECollisionData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Inverse of the general two-exponent pencil for the surviving octic pairing. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.Pencil
noncomputable section

private theorem common_poly {a r n m : ℝ} (h : Compatible a r n m) :
    a*(1-a)*((2-a)*(n+m)-3*(n*m))-6*(n*m)^2=0 := by
  obtain ⟨hv,hw⟩ := h
  unfold w v at hw
  unfold v at hv
  linear_combination 6*(n+m)*hw-6*(n*m)*hv

private theorem smaller_root {x g P S : ℝ} (hx : 0<x) (hg : g<1) (hx' : x<1)
    (hp : 0<P) (hs : 0<S) (ne : g≠x)
    (cx : x*(1-x)*((2-x)*S-3*P)-6*P^2=0)
    (cg : g*(1-g)*((2-g)*S-3*P)-6*P^2=0) :
    let l := 3-3*P/S-x
    let e := 6*P^2/(S*x)
    0<l^2-4*e ∧ (l-Real.sqrt (l^2-4*e))/2=g := by
  let l := 3-3*P/S-x
  let e := 6*P^2/(S*x)
  let H (z : ℝ) := z^2-l*z+e
  let G (z : ℝ) := z*(1-z)*((2-z)*S-3*P)-6*P^2
  have identity (z : ℝ) : (z-x)*(S*x)*H z=x*G z-z*G x := by
    dsimp [H,G,l,e]
    field_simp [hs.ne',hx.ne']
    ring
  have gx : G x=0 := cx
  have gg : G g=0 := cg
  have hg₀ : H g=0 := by
    have atg := identity g
    simp only [gx,gg,mul_zero,sub_self] at atg
    exact (mul_eq_zero.mp atg).resolve_left (mul_ne_zero (sub_ne_zero.mpr ne) (mul_pos hs hx).ne')
  have neg : G 1<0 := by dsimp [G]; nlinarith only [sq_pos_of_pos hp]
  have h1 : H 1<0 := by
    have product : (1-x)*(S*x)*H 1<0 := by
      rw [identity,gx,mul_zero,sub_zero]
      exact mul_neg_of_pos_of_neg hx neg
    by_contra! nonneg
    exact (mul_nonneg (mul_pos (sub_pos.mpr hx') (mul_pos hs hx)).le nonneg).not_gt product
  change g^2-l*g+e=0 at hg₀
  change 1^2-l*1+e<0 at h1
  have fact : (1-g)*(1+g-l)<0 := by nlinarith only [h1,hg₀]
  have order : 0<l-2*g := by
    have ng : 1+g-l<0 := by
      by_contra! nonneg
      exact (mul_nonneg (sub_pos.mpr hg).le nonneg).not_gt fact
    linarith only [ng,hg]
  have discr : l^2-4*e=(l-2*g)^2 := by linear_combination -4*hg₀
  change 0<l^2-4*e ∧ (l-Real.sqrt (l^2-4*e))/2=g
  rw [discr,Real.sqrt_sq order.le]
  exact ⟨sq_pos_of_pos order,by ring⟩

/-- For every physical four-denominator layout, the two p-branch exponents
    recover all its pole coordinates, both other exponents, and a zero of the scalar residual. -/
theorem inverse {c x g₀ y₀ p₀ q₀ n₀ m₀ t₀ : ℝ}
    (hx : 0<x) (hx' : x<1) (hg' : g₀<1) (hq : 0<q₀) (qp : q₀<p₀)
    (ht : 0<t₀) (tm : t₀<m₀) (mn : m₀<n₀)
    (hc : Compatible c p₀ n₀ t₀) (hu : Compatible x p₀ n₀ m₀)
    (hv : Compatible g₀ q₀ n₀ m₀) (hb : Compatible y₀ q₀ m₀ t₀)
    (hy : 0<v y₀) :
    delta c x<0 ∧ 0<K c x ∧ 0<disc c x ∧ 0<V c x ∧
    p c x=p₀ ∧ n c x=n₀ ∧ t c x=t₀ ∧ m c x=m₀ ∧
    g c x=g₀ ∧ q c x=q₀ ∧ y c x=y₀ ∧ residual c x=0 := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  have pn := mul_pos hp hn
  have nm := mul_pos hn hm
  have tot := add_pos hn hm
  have dd : delta c x=p₀*n₀*(t₀-m₀) := by unfold delta; rw [hc.2,hu.2]; ring
  have dn : delta c x<0 := by rw [dd]; exact mul_neg_of_pos_of_neg pn (sub_neg.mpr tm)
  have mass : K c x=p₀*n₀ := by
    unfold K
    apply (div_eq_iff dn.ne).mpr
    rw [dd,hc.1,hc.2,hu.1,hu.2]
    ring
  have gap₀ : gap c x=n₀-p₀ := by
    unfold gap
    apply (div_eq_iff dn.ne).mpr
    rw [dd,mass,hc.1,hu.1]
    ring
  have ng : n c x=n₀ := by
    unfold n
    rw [gap₀,mass,show (n₀-p₀)^2+4*(p₀*n₀)=(n₀+p₀)^2 by ring,Real.sqrt_sq (add_pos hn hp).le]
    ring
  have pg : p c x=p₀ := by unfold p; rw [ng,gap₀]; ring
  have tg : t c x=t₀ := by unfold t; rw [mass,hc.2]; apply (div_eq_iff pn.ne').mpr; ring
  have mg : m c x=m₀ := by unfold m; rw [mass,hu.2]; apply (div_eq_iff pn.ne').mpr; ring
  have pr : P c x=n₀*m₀ := by unfold P; rw [ng,mg]
  have sm : S c x=n₀+m₀ := by unfold S; rw [ng,mg]
  have ne : g₀≠x := by
    intro eqn
    have hw := hv.2
    rw [eqn,hu.2] at hw
    exact qp.ne' (mul_right_cancel₀ hn.ne' (mul_right_cancel₀ hm.ne' hw))
  have other := smaller_root hx hg' hx' nm tot ne (common_poly hu) (common_poly hv)
  have discr : 0<disc c x := by simpa only [disc,L,E,pr,sm] using other.1
  have gg : g c x=g₀ := by simpa only [g,disc,L,E,pr,sm] using other.2
  have qq : q c x=q₀ := by unfold q; rw [gg,pr,sm]; apply (div_eq_iff tot.ne').mpr; linarith only [hv.1]
  have coeff : V c x=v y₀ := by unfold V; rw [qq,tg,mg,hb.1]
  have wg : W c x=w y₀ := by unfold W; rw [qq,mg,tg,hb.2]
  have yy : y c x=y₀ := by
    unfold y
    rw [coeff,wg]
    unfold w
    field_simp [hy.ne']
    ring
  exact ⟨dn,by rwa [mass],discr,by rwa [coeff],pg,ng,tg,mg,gg,qq,yy,by unfold residual; rw [yy,coeff]; ring⟩

/-- The single residual equation and domain checks generate all four GL coefficient identities. -/
theorem forward {c x : ℝ} (hd : delta c x≠0) (hk : 0<K c x) (hx : 0<x)
    (hs : 0<S c x) (disc₀ : 0≤disc c x) (hv : 0<V c x) (hz : residual c x=0) :
    Compatible c (p c x) (n c x) (t c x) ∧ Compatible x (p c x) (n c x) (m c x) ∧
    Compatible (g c x) (q c x) (n c x) (m c x) ∧ Compatible (y c x) (q c x) (m c x) (t c x) := by
  obtain ⟨a,u⟩ := first_pair hd hk
  exact ⟨a,u,other_exponent u hx.ne' hs.ne' disc₀,last_original hv.ne' hz⟩

end
end ChemProofs.CPERecovery.Collision.Pencil
