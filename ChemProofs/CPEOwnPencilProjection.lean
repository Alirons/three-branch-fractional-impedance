module

public import ChemProofs.CPEOwnExponents

/-! Each accepted same-circuit input lies on one of the two projections
    of the physical pencil, and each projection yields admissible conductances. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision
open Collision.DoubleCancellation (PhysicalPoleTest)
noncomputable section

private theorem fitted_test {r j k : ℝ} (h : PhysicalPoleTest r j k) :
    ∃ a, (0<a ∧ a<1) ∧ 0<a+j+k-r ∧ Compatible a r j k := by
  let V := r*(j+k)-j*k
  let W := r*j*k
  let a := 2-3*W/V
  change 0<V ∧ 0<a ∧ a<1 ∧ 2*V=a*(1-a) ∧ 0<a+j+k-r at h
  obtain ⟨vp,lo,hi,vv,shiftPos⟩ := h
  have value : v a=V := by unfold v; linarith only [vv]
  refine ⟨a,⟨lo,hi⟩,shiftPos,value,?_⟩
  change w a=W
  unfold w; rw [value]; dsimp [a]; field_simp [vp.ne'] <;> ring

private theorem pencil_of_coefficients {c x g y p q n m t : ℝ}
    (cc : 0<c ∧ c<1) (xx : 0<x ∧ x<1) (gg : 0<g ∧ g<1) (yy : 0<y ∧ y<1)
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (ac : Compatible c p n t) (ax : Compatible x p n m)
    (ag : Compatible g q n m) (ay : Compatible y q m t)
    (ca : 0<c+n+t-p) (xv : 0<x+n+m-p) (gv : 0<g+n+m-q) (yb : 0<y+m+t-q) :
    PencilDomain c x ∧ Pencil.residual c x=0 ∧ Pencil.g c x=g ∧ Pencil.y c x=y := by
  obtain ⟨dn,kp,dp,vp,pp,nn,tt,mm,gr,qq,yr,zero⟩ :=
    Pencil.inverse xx.1 xx.2 gg.2 hq qp ht tm mn ac ax ag ay (div_pos (mul_pos yy.1 (sub_pos.mpr yy.2)) (by norm_num))
  refine ⟨⟨cc,xx,dn,kp,dp,vp,?_,?_,?_,?_,?_,?_,?_⟩,zero,gr,yr⟩
  all_goals simp only [pp,nn,tt,mm,gr,qq,yr]
  all_goals first | assumption | exact ⟨hq,qp⟩ | exact ⟨ca,gv,xv,yb⟩

theorem pass_projects {α β s : ℝ} (h : Pass α β s) :
    ∃ c x, PencilDomain c x ∧ Pencil.residual c x=0 ∧
      ((α=c ∧ β=Pencil.g c x) ∨ (α=x ∧ β=Pencil.y c x)) := by
  let p := positive α s
  let q := positive β s
  let j := extra α s
  let k := extra β s
  obtain ⟨_,hj,dj,_⟩ := roots h.highRange h.shared
  obtain ⟨hq,hk,dk,_⟩ := roots h.lowRange h.shared
  have aPos : 0<α+s+j-p := by
    have pos := h.highShift; unfold shift at pos; dsimp [j,p]; linarith only [pos,dj]
  have bPos : 0<β+s+k-q := by
    have pos := h.lowShift; unfold shift at pos; dsimp [k,q]; linarith only [pos,dk]
  have ac : Compatible α p s j := coefficients h.highRange h.shared
  have bc : Compatible β q s k := coefficients h.lowRange h.shared
  rcases h.alternatives with ⟨_,jk,ks,tu,tb⟩ | ⟨_,ks,sj,ta,tv⟩
  · obtain ⟨x,xx,ux,ax⟩ := fitted_test tu
    obtain ⟨y,yy,byPos,ay⟩ := fitted_test tb
    obtain ⟨phys,zero,g,_⟩ := pencil_of_coefficients h.highRange xx h.lowRange yy hq h.poleOrder
      hj jk ks ac ax bc ay aPos ux bPos byPos
    exact ⟨α,x,phys,zero,Or.inl ⟨rfl,g.symm⟩⟩
  · obtain ⟨c,cc,ca,fc⟩ := fitted_test ta
    obtain ⟨g,gg,gv,fg⟩ := fitted_test tv
    have swap : Compatible α p j s := ⟨by rw [ac.1]; ring,by rw [ac.2]; ring⟩
    obtain ⟨phys,zero,_,y⟩ := pencil_of_coefficients cc h.highRange gg h.lowRange hq h.poleOrder
      hk ks sj fc swap fg bc ca (by linarith only [aPos]) gv bPos
    exact ⟨c,α,phys,zero,Or.inr ⟨rfl,y.symm⟩⟩

theorem exponents_iff_pencil {α β : ℝ} :
    (∃ h₁ h₂, Conductances α β h₁ h₂) ↔
    ∃ c x, PencilDomain c x ∧ Pencil.residual c x=0 ∧
      ((α=c ∧ β=Pencil.g c x) ∨ (α=x ∧ β=Pencil.y c x)) := by
  constructor
  · rintro ⟨_,_,_,pass,_,_⟩
    exact pass_projects pass
  · rintro ⟨c,x,phys,zero,h|h⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,_,(conductances_of_pencil phys zero).1⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,_,(conductances_of_pencil phys zero).2⟩

end
end ChemProofs.CPERecovery.Octic.Observation.Own
