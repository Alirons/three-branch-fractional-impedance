module

public import ChemProofs.CPEOwnEndpointBounds

/-! At the isolated algebraic pair the two middle negative roots coincide,
    as do the positive poles and the corresponding branch exponents. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision
noncomputable section

private theorem magnitude_bounds {x : ℝ} (hx : x ∈ Set.Ioo endXLo endXHi) :
    0<endM x ∧ endM x<1 := by
  have l : (37:ℝ)/100<x := (by norm_num [endXLo] : (37:ℝ)/100<endXLo).trans hx.1
  have r : x<(39:ℝ)/100 := hx.2.trans (by norm_num [endXHi])
  have den : 0<3*(1-2*x) := by linarith
  have sqUpper := mul_pos (sub_pos.mpr r) (show 0<39/100+x by linarith)
  unfold endM
  exact ⟨div_pos (by nlinarith only [l,r,sq_nonneg (x-37/100)]) den,
    (div_lt_one den).mpr (by nlinarith only [l,sqUpper])⟩

private theorem double_equation {x T P : ℝ} (hx : 0<x) (hT : 0<T)
    (eqn : x*(1-x)*((2-x)*T-3*P)-6*P^2=0)
    (stationary : (2-6*x+3*x^2)*T-3*(1-2*x)*P=0)
    (ord : 0<(3-3*P/T-x)-2*x) :
    ((3-3*P/T-x)-Real.sqrt ((3-3*P/T-x)^2-4*(6*P^2/(T*x))))/2=x := by
  let L := 3-3*P/T-x
  let E := 6*P^2/(T*x)
  have quad : x^2-L*x+E=0 := by
    apply (mul_eq_zero.mp (show (T*x)*(x^2-L*x+E)=0 from ?_)).resolve_left (mul_pos hT hx).ne'
    calc
      _ = x*((2-6*x+3*x^2)*T-3*(1-2*x)*P)-(x*(1-x)*((2-x)*T-3*P)-6*P^2) := by
        dsimp [L,E]; field_simp [hT.ne',hx.ne'] <;> ring
      _ = 0 := by rw [stationary,eqn]; ring
  have disc : L^2-4*E=(L-2*x)^2 := by linear_combination -4*quad
  change (L-Real.sqrt (L^2-4*E))/2=x
  rw [disc,Real.sqrt_sq ord.le]; ring

theorem right_degeneracy {x c : ℝ} (hx : x ∈ Set.Ioo endXLo endXHi) (hc : c ∈ Set.Ioo endCLo endCHi)
    (cubic : endCubic x=0) (level : S x c=endM x) :
    Pencil.n c x=Pencil.m c x ∧ Pencil.p c x=Pencil.q c x ∧
      Pencil.g c x=x ∧ Pencil.y c x=c ∧ Pencil.residual c x=0 := by
  let M := endM x
  obtain ⟨hm,mb⟩ := magnitude_bounds hx
  change 0<M at hm
  change M<1 at mb
  have xl : 0<x := (by norm_num [endXLo] : (0:ℝ)<endXLo).trans hx.1
  have xu : x<2/5 := hx.2.trans (by norm_num [endXHi])
  have cl : 0<c := (by norm_num [endCLo] : (0:ℝ)<endCLo).trans hc.1
  have cu : c<1 := hc.2.trans (by norm_num [endCHi])
  have xc : x<c := hx.2.trans ((by norm_num [endXHi,endCLo] : endXHi<endCLo).trans hc.1)
  have vx : 0<v x := div_pos (mul_pos xl (by linarith)) (by norm_num)
  have vc : 0<v c := div_pos (mul_pos cl (by linarith)) (by norm_num)
  have wx : 0<w x := div_pos (mul_pos (by linarith) vx) (by norm_num)
  have dc : 0<3*c*(1-c) := mul_pos (mul_pos (by norm_num) cl) (sub_pos.mpr cu)
  have sj : (2-x)*J x c=M*(3*c*(1-c)) := (div_eq_iff dc.ne').mp level
  have jp : 0<J x c := by
    have pos : 0<(2-x)*J x c := by rw [sj]; exact mul_pos hm dc
    exact (mul_pos_iff_of_pos_left (show 0<2-x by linarith)).mp pos
  have dd : Pencil.delta c x=(x-c)*J x c/6 := by unfold Pencil.delta J w v; ring
  have dn : Pencil.delta c x≠0 := by rw [dd]; exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr xc.ne) jp.ne') (by norm_num)
  have K : Pencil.K c x=2*v c*v x/J x c := by
    unfold Pencil.K
    apply (div_eq_iff dn).mpr
    rw [dd]; unfold w; field_simp [jp.ne'] <;> ring
  have kp : 0<Pencil.K c x := by rw [K]; positivity
  have mEq : Pencil.m c x=M := by
    calc
      Pencil.m c x=(2-x)*J x c/(6*v c) := by
        unfold Pencil.m; rw [K]; unfold w
        field_simp [jp.ne',vc.ne',vx.ne'] <;> ring
      _ = S x c := by unfold S v; ring
      _ = M := level
  have rad : 0<(Pencil.gap c x)^2+4*Pencil.K c x := by nlinarith [sq_nonneg (Pencil.gap c x)]
  have sqLt : (Pencil.gap c x)^2<(Real.sqrt ((Pencil.gap c x)^2+4*Pencil.K c x))^2 := by
    rw [Real.sq_sqrt rad.le]; linarith
  have ab := sq_lt_sq.mp sqLt
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at ab
  have pp : 0<Pencil.p c x := by unfold Pencil.p Pencil.n; linarith only [(abs_lt.mp ab).2]
  obtain ⟨ac,ax⟩ := Pencil.first_pair dn kp
  have nonzero : 1-2*x≠0 := by linarith
  have balance : 2*w x-M*v x-M^3=0 := by
    have i := endpoint_identity x nonzero
    change 27*(2*x-1)^3*(2*w x-M*v x-M^3)=endCubic x*(15*x^3-54*x^2+39*x-8) at i
    rw [cubic,zero_mul] at i
    exact (mul_eq_zero.mp i).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (by linarith)))
  let p₀ := w x/M^2
  have p₀pos : 0<p₀ := div_pos wx (sq_pos_of_pos hm)
  have prod : p₀*M*M=w x := by dsimp [p₀]; field_simp [hm.ne'] <;> ring
  have fit : Compatible x p₀ M M := by
    refine ⟨?_,prod.symm⟩
    apply mul_left_cancel₀ hm.ne'
    linear_combination -balance-2*prod
  have swap : Compatible x (Pencil.p c x) M (Pencil.n c x) := by
    rw [mEq] at ax
    exact ⟨by rw [ax.1]; ring,by rw [ax.2]; ring⟩
  have actual := recover ⟨xl,by linarith⟩ hm pp swap
  have equal := recover ⟨xl,by linarith⟩ hm p₀pos fit
  have nEq := actual.2.symm.trans equal.2
  have PE : Pencil.P c x=M*M := by unfold Pencil.P; rw [nEq,mEq]
  have SE : Pencil.S c x=M+M := by unfold Pencil.S; rw [nEq,mEq]
  have comp : x*(1-x)*((2-x)*(M+M)-3*(M*M))-6*(M*M)^2=0 := by
    have e := fit.2
    unfold w v at e
    have h := fit.1
    unfold v at h
    linear_combination 6*(M+M)*e-6*(M*M)*h
  have mDef : M*(3*(1-2*x))=2*(2-6*x+3*x^2) :=
    ((div_eq_iff (mul_ne_zero (by norm_num) nonzero)).mp (show endM x=M from rfl)).symm
  have stationary : (2-6*x+3*x^2)*(M+M)-3*(1-2*x)*(M*M)=0 := by linear_combination -M*mDef
  have twice : M+M≠0 := (add_pos hm hm).ne'
  have ratio : 3*(M*M)/(M+M)=3*M/2 := by field_simp [twice]; ring
  have ord : 0<3-3*(M*M)/(M+M)-x-2*x := by rw [ratio]; linarith
  have gx : Pencil.g c x=x := by
    unfold Pencil.g Pencil.disc Pencil.L Pencil.E
    rw [PE,SE]
    exact double_equation xl (add_pos hm hm) comp stationary ord
  have nm := nEq.trans mEq.symm
  have qp : Pencil.q c x=Pencil.p c x := by
    unfold Pencil.q
    rw [gx]
    apply (div_eq_iff (show Pencil.S c x≠0 by rwa [SE])).mpr
    change v x+Pencil.n c x*Pencil.m c x=Pencil.p c x*(Pencil.n c x+Pencil.m c x)
    linarith only [ax.1]
  have coeff : Pencil.V c x=v c := by unfold Pencil.V; rw [qp,← nm]; exact ac.1.symm
  have wEq : Pencil.W c x=w c := by unfold Pencil.W; rw [qp,← nm]; exact ac.2.symm
  have yc : Pencil.y c x=c := by unfold Pencil.y; rw [coeff,wEq]; unfold w; field_simp [vc.ne']; ring
  exact ⟨nm,qp.symm,gx,yc,by unfold Pencil.residual; rw [yc,coeff,sub_self]⟩

end
end ChemProofs.CPERecovery.Octic.Observation.Own

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.right_degeneracy
