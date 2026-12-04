module

public import ChemProofs.CPECancellationAmbiguity
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots

/-! Identifying the unknown pure branch from the original record on the
single-cancellation locus. A nonreal conjugate pair is labelled by its
real quadratic. Coverage of an exclusive root is polynomial evaluation. -/

@[expose] public section

namespace ChemProofs.CPERecovery.TwoRate

open Polynomial
open scoped Polynomial
noncomputable section

local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

structure PositivePoles (A B D : Branch) where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  za : A.val p = 0
  zb : B.val q = 0
  zd : D.val r = 0

/-- For simple roots, the last equality is the vanishing of the sum of
the two residues after multiplication by the nonzero slopes. -/
structure SimpleCancellation (A B : Branch) where
  t : ℝ
  ht : 0 < t
  za : A.val (-t) = 0
  zb : B.val (-t) = 0
  simpleA : A.slope (-t) ≠ 0
  simpleB : B.slope (-t) ≠ 0
  balance : A.b*B.slope (-t)+B.b*A.slope (-t)=0

def key (B : Branch) (r : ℝ) : ℝ × ℝ := (B.e+r,r^2+B.e*r-B.v)
def nonreal (K : ℝ × ℝ) := K.1^2 < 4*K.2
def point (K : ℝ × ℝ) : ℂ := ⟨-K.1/2,Real.sqrt (4*K.2-K.1^2)/2⟩
def cv (I : Branch) (z : ℂ) := I.P.eval₂ Complex.ofRealHom z

private theorem eval_cv (I : Branch) (z : ℂ) : I.P.eval₂ Complex.ofRealHom z = cv I z := rfl

theorem factor_poly (B : Branch) {r : ℝ} (hr : B.val r = 0) :
    B.P=(X-C r)*(X^2+C (key B r).1*X+C (key B r).2) := by
  apply Polynomial.funext
  intro x
  simp only [Branch.eval_P,eval_mul,eval_sub,eval_add,eval_pow,eval_C,eval_X]
  exact B.at_root_factor hr x

theorem complex_key (K : ℝ × ℝ) (hk : nonreal K) (B : Branch) {r : ℝ} (hz : B.val r=0) :
    cv B (point K)=0 ↔ key B r=K := by
  have im : 0 < (point K).im := div_pos (Real.sqrt_pos.2 (sub_pos.mpr hk)) (by norm_num)
  have qz : (point K)^2+(K.1:ℂ)*point K+(K.2:ℂ)=0 := by
    have sq := Real.sq_sqrt (sub_nonneg.mpr hk.le)
    simp only [pow_two] at sq
    apply Complex.ext <;> simp [point,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have dist : point K-(r:ℂ) ≠ 0 := by
    intro he
    have contra := congrArg Complex.im (sub_eq_zero.mp he)
    simp at contra
    exact im.ne' contra
  unfold cv
  rw [factor_poly B hz]
  simp only [eval₂_mul,eval₂_sub,eval₂_add,eval₂_pow,eval₂_C,eval₂_X,Complex.ofRealHom_eq_coe]
  constructor
  · intro he
    have e := (mul_eq_zero.mp he).resolve_left dist
    have diff : (((key B r).1:ℂ)-(K.1:ℂ))*point K+(((key B r).2:ℂ)-(K.2:ℂ))=0 := by
      linear_combination e-qz
    have di := congrArg Complex.im diff
    simp [Complex.mul_im] at di
    have fk : (key B r).1=K.1 := sub_eq_zero.mp (di.resolve_right im.ne')
    rw [fk] at diff
    have fl : (key B r).2=K.2 := by
      simp only [sub_self,zero_mul,zero_add,sub_eq_zero] at diff
      exact_mod_cast diff
    exact Prod.ext fk fl
  · intro he
    rw [he,qz,mul_zero]

theorem pure_key (B : Branch) (h : B.h=0) {r : ℝ} (hr : 0<r) (zero : B.val r=0) :
    nonreal (key B r) := by
  let k := (key B r).1
  let l := (key B r).2
  have prod : r*l=B.w := by
    dsimp [l,key]
    unfold Branch.val at zero
    linear_combination zero
  have lp : 0<l := pos_of_mul_pos_right (prod.symm ▸ B.w_pos) hr.le
  have vk : r*k-l=B.v := by dsimp [k,l,key]; ring
  have kp : 0<k := pos_of_mul_pos_right (show 0<r*k by linarith [B.coeffs.1]) hr.le
  have neg := Collision.pure_negative B h (show 0<k/2 by linarith)
  rw [B.at_root_factor zero] at neg
  change (-(k/2)-r)*((-(k/2))^2+k*(-(k/2))+l)<0 at neg
  have pos : 0<(-(k/2))^2+k*(-(k/2))+l := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) hn)) neg
  change k^2<4*l
  nlinarith only [pos]

private theorem real_key (B : Branch) {r t : ℝ} (hr : 0<r) (ht : 0<t)
    (pos : B.val r=0) (neg : B.val (-t)=0) : ¬nonreal (key B r) := by
  rw [B.at_root_factor pos] at neg
  have qz := (mul_eq_zero.mp neg).resolve_left (by linarith)
  change (-t)^2+(key B r).1*(-t)+(key B r).2=0 at qz
  unfold nonreal
  nlinarith only [qz,sq_nonneg (2*(-t)+(key B r).1)]

theorem positive_root (B : Branch) (hh : 0 ≤ B.h) : ∃ r : ℝ, 0<r ∧ B.val r=0 := by
  have low : B.val 0 < 0 := by simpa [Branch.val] using neg_lt_zero.mpr B.w_pos
  have wle : B.w ≤ B.v := by
    unfold Branch.w
    exact le_of_lt (by simpa using mul_lt_mul_of_pos_right (show (2-B.a)/3<1 by linarith [B.ha]) B.coeffs.1)
  have high : 0 ≤ B.val 2 := by unfold Branch.val Branch.e; linarith [B.ha',B.coeffs.2.1]
  obtain ⟨r,hr,rz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2)
    B.P.continuous.continuousOn (show 0 ∈ Set.Icc (B.P.eval 0) (B.P.eval 2) by
      exact ⟨by simpa only [Branch.eval_P] using low.le,by simpa only [Branch.eval_P] using high⟩)
  change B.P.eval r=0 at rz
  rw [Branch.eval_P] at rz
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,rz⟩
  intro eqn
  subst r
  exact low.ne rz

/-- The pure cubic always contains a real irreducible quadratic factor. -/
theorem pure_quadratic_factor (D : Branch) (hd : D.h=0) :
    ∃ K : ℝ[X], Irreducible K ∧ K.natDegree=2 ∧ K ∣ D.P := by
  obtain ⟨r,rpos,root⟩ := positive_root D hd.ge
  let k := (key D r).1
  let l := (key D r).2
  have disc : k^2<4*l := pure_key D hd rpos root
  let K : ℝ[X] := X^2+C k*X+C l
  have deg : K.natDegree=2 := by dsimp only [K]; compute_degree!
  have mon : K.Monic := by dsimp only [K]; monicity!
  refine ⟨K,?_,deg,⟨X-C r,?_⟩⟩
  · by_contra reducible
    obtain ⟨u,v,prod,sum⟩ := (mon.not_irreducible_iff_exists_add_mul_eq_coeff deg).mp reducible
    have const : K.coeff 0=l := by simp [K,coeff_add,coeff_X_pow,coeff_C,coeff_X]
    have first : K.coeff 1=k := by simp [K,coeff_add,coeff_X_pow,coeff_C]
    rw [const] at prod
    rw [first] at sum
    rw [prod,sum] at disc
    nlinarith only [disc,sq_nonneg (u-v)]
  · rw [factor_poly D root]
    exact mul_comm _ _

private theorem rotateFit {A B D U V W : Branch} (h : Fits A B D U V W) :
    Fits B D A U V W := by unfold Fits num den at *; linear_combination h

private theorem backFit {A B D U V W : Branch} (h : Fits A B D U V W) :
    Fits U V W A B D := by unfold Fits at *; exact h.symm

private theorem key_cover {A B D U V W : Branch} {a b d u v w : ℝ}
    (h : Fits A B D U V W) (bd : 0<D.b)
    (za : A.val a=0) (zb : B.val b=0) (zd : D.val d=0)
    (zu : U.val u=0) (zv : V.val v=0) (zw : W.val w=0)
    (nd : nonreal (key D d)) (ad : key A a≠key D d) (be : key B b≠key D d) :
    key U u=key D d ∨ key V v=key D d ∨ key W w=key D d := by
  let K := key D d
  let z := point K
  have ca : cv A z ≠ 0 := fun e => ad ((complex_key K nd A za).mp e)
  have cb : cv B z ≠ 0 := fun e => be ((complex_key K nd B zb).mp e)
  have cd : cv D z = 0 := (complex_key K nd D zd).mpr rfl
  by_contra! bad
  obtain ⟨ku,kv,kw⟩ := bad
  have cu : cv U z ≠ 0 := fun e => ku ((complex_key K nd U zu).mp e)
  have cV : cv V z ≠ 0 := fun e => kv ((complex_key K nd V zv).mp e)
  have cw : cv W z ≠ 0 := fun e => kw ((complex_key K nd W zw).mp e)
  have e := congrArg (fun p : ℝ[X] => p.eval₂ Complex.ofRealHom z) h
  simp only [num,den,eval₂_add,eval₂_mul,eval₂_C,eval_cv,cd,mul_zero,zero_mul,add_zero,
    zero_add,Complex.ofRealHom_eq_coe] at e
  exact (mul_ne_zero (mul_ne_zero ca (mul_ne_zero (show (D.b:ℂ) ≠ 0 by exact_mod_cast bd.ne') cb))
    (mul_ne_zero cu (mul_ne_zero cV cw))) e

theorem negative_other {I : Branch} {r t : ℝ} (hr : 0<r) (ht : 0<t)
    (pr : I.val r=0) (nt : I.val (-t)=0) :
    ∃ n : ℝ, 0<n ∧ (∀ z : ℝ, I.val z=(z-r)*(z+t)*(z+n)) ∧ I.slope (-t)=(-t-r)*(n-t) := by
  let n := I.e+r-t
  rw [I.at_root_factor pr] at nt
  have zero := (mul_eq_zero.mp nt).resolve_left (by linarith)
  unfold Branch.cofactor at zero
  have wt : r*(t*n)=I.w := by
    dsimp [n]
    unfold Branch.val at pr
    linear_combination pr-r*zero
  have pn : 0<n := pos_of_mul_pos_right (pos_of_mul_pos_right (wt.symm ▸ I.w_pos) hr.le) ht.le
  refine ⟨n,pn,?_,?_⟩
  · intro z
    rw [I.at_root_factor pr]
    unfold Branch.cofactor
    dsimp [n]
    linear_combination (z-r)*zero
  · unfold Branch.slope
    dsimp [n]
    linear_combination zero

private theorem exclusive_negative {A B D : Branch} (p : PositivePoles A B D)
    (f : SimpleCancellation A B) (wa : 0<A.b) (wb : 0<B.b) :
    ∃ n : ℝ, 0<n ∧ A.val (-n)=0 ∧ B.val (-n)≠0 := by
  obtain ⟨n,hn,na,sa⟩ := negative_other p.hp f.ht p.za f.za
  obtain ⟨m,hm,mb,sb⟩ := negative_other p.hq f.ht p.zb f.zb
  have nt : n≠f.t := by intro e; apply f.simpleA; rw [sa,e,sub_self,mul_zero]
  have nm : n≠m := by
    intro e
    have z := f.balance
    rw [sa,sb,← e] at z
    have prod : (n-f.t)*(A.b*(f.t+p.q)+B.b*(f.t+p.p))=0 := by linear_combination -z
    exact (mul_ne_zero (sub_ne_zero.mpr nt) (add_pos (mul_pos wa (add_pos f.ht p.hq))
      (mul_pos wb (add_pos f.ht p.hp))).ne') prod
  refine ⟨n,hn,by rw [na]; ring,?_⟩
  rw [mb]
  exact mul_ne_zero (mul_ne_zero (by linarith [p.hq]) (by intro e; exact nt (by linarith)))
    (by intro e; exact nm (by linarith))

theorem different_orders {A B D : Branch} (p : PositivePoles A B D)
    (f : SimpleCancellation A B) : A.a ≠ B.a := by
  intro eqn
  have za := f.za
  have zb := f.zb
  have va : A.v=B.v := by simp only [Branch.v,eqn]
  have wv : A.w=B.w := by simp only [Branch.w,Branch.v,eqn]
  unfold Branch.val Branch.e at za zb
  rw [eqn,va,wv] at za
  have prod : (A.h-B.h)*(-f.t)^2=0 := by linear_combination za-zb
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (pow_ne_zero 2 (neg_ne_zero.mpr f.ht.ne')))
  have zp := p.za
  have same : A.val p.p=B.val p.p := by simp only [Branch.val,Branch.e,eqn,hh,va,wv]
  rw [same] at zp
  exact p.pq (B.positive_unique p.hp p.hq zp p.zb)

/-- An unknown pure CPE is uniquely determined by the first record on the
positive three-branch single-cancellation locus. -/
theorem unknown_pure {A B D U V W : Branch} (p : PositivePoles A B D)
    (f : SimpleCancellation A B) (hd : D.h=0) (hw : W.h=0)
    (hu : 0 ≤ U.h) (hv : 0 ≤ V.h) (ba : 0<A.b) (bb : 0<B.b)
    (bd : 0<D.b) (bw : 0<W.b) (fits : Fits A B D U V W) : D=W := by
  obtain ⟨u,up,zu⟩ := positive_root U hu
  obtain ⟨v,vp,zv⟩ := positive_root V hv
  obtain ⟨w,wp,zw⟩ := positive_root W hw.ge
  have ka := real_key A p.hp f.ht p.za f.za
  have kb := real_key B p.hq f.ht p.zb f.zb
  have kd := pure_key D hd p.hr p.zd
  have kw := pure_key W hw wp zw
  obtain ⟨n,np,an,bn⟩ := exclusive_negative p f ba bb
  have nw := (Collision.pure_negative W hw np).ne
  have nc := cover fits ba.ne' an bn (Collision.pure_negative D hd np).ne
  have realOther : ¬nonreal (key U u) ∨ ¬nonreal (key V v) := by
    rcases nc with hz|hz|hz
    · exact Or.inl (real_key U up np zu hz)
    · exact Or.inr (real_key V vp np zv hz)
    · exact (nw hz).elim
  have fwd := key_cover fits bd p.za p.zb p.zd zu zv zw kd
    (fun e => ka (by rw [e]; exact kd)) (fun e => kb (by rw [e]; exact kd))
  have keys : key D p.r=key W w := by
    by_contra ne
    have absent (a : key U u≠key W w) (b : key V v≠key W w) : False := by
      rcases key_cover (backFit fits) bw zu zv zw p.za p.zb p.zd kw a b with i|i|i
      · exact ka (by rw [i]; exact kw)
      · exact kb (by rw [i]; exact kw)
      · exact ne i
    rcases fwd with i|i|i
    · have nu : nonreal (key U u) := by rw [i]; exact kd
      have nv := realOther.resolve_left (not_not.mpr nu)
      exact absent (fun e => ne (i.symm.trans e)) (fun e => nv (by rw [e]; exact kw))
    · have nv : nonreal (key V v) := by rw [i]; exact kd
      have nu := realOther.resolve_right (not_not.mpr nv)
      exact absent (fun e => nu (by rw [e]; exact kw)) (fun e => ne (i.symm.trans e))
    · exact ne i.symm
  have split (I : Branch) {z : ℝ} (rz : I.val z=0) (x : ℝ) :
      I.val x=(x-z)*(x^2+(key I z).1*x+(key I z).2) := I.at_root_factor rz x
  have sd := split D p.zd
  have sw (x : ℝ) : W.val x=(x-w)*(x^2+(key D p.r).1*x+(key D p.r).2) := by
    rw [keys]; exact split W zw x
  obtain ⟨orders,roots⟩ := Collision.pure_shared_quadratic p.hr hd hw sd sw
  have dp : D.P=W.P := by simp only [Branch.P,orders,hd,hw]
  have atp := cover fits ba.ne' p.za
    (fun e => p.pq (B.positive_unique p.hp p.hq e p.zb))
    (fun e => p.pr (D.positive_unique p.hp p.hr e p.zd))
  have atq := cover (rotateFit fits) bb.ne' p.zb
    (fun e => p.qr (D.positive_unique p.hq p.hr e p.zd))
    (fun e => p.pq (A.positive_unique p.hp p.hq p.za e))
  have regP : W.val p.p≠0 := fun e => p.pr ((W.positive_unique p.hp wp e zw).trans roots.symm)
  have regQ : W.val p.q≠0 := fun e => p.qr ((W.positive_unique p.hq wp e zw).trans roots.symm)
  have uu : U.val p.r≠0 ∧ V.val p.r≠0 := by
    rcases atp with i|i|i <;> rcases atq with j|j|j
    all_goals first
      | exact (regP i).elim
      | exact (regQ j).elim
      | exact (p.pq (U.positive_unique p.hp p.hq i j)).elim
      | exact (p.pq (V.positive_unique p.hp p.hq i j)).elim
      | exact ⟨fun e => p.pr (U.positive_unique p.hp p.hr i e),
               fun e => p.qr (V.positive_unique p.hq p.hr j e)⟩
      | exact ⟨fun e => p.qr (U.positive_unique p.hq p.hr j e),
               fun e => p.pr (V.positive_unique p.hp p.hr i e)⟩
  have nd : D.P≠0 := by
    intro hi
    have h := congrArg (fun f : ℝ[X] => f.eval 0) hi
    simp [Branch.eval_P,Branch.val] at h
    exact D.w_pos.ne' h
  have iden : num A B D*(U.P*V.P)=num U V W*(A.P*B.P) := by
    apply mul_right_cancel₀ nd
    unfold Fits den at fits
    rw [← dp] at fits
    linear_combination fits
  have val := congrArg (fun f : ℝ[X] => f.eval p.r) iden
  simp only [num,eval_mul,eval_add,eval_C,Branch.eval_P,p.zd,zero_mul,mul_zero,
    zero_add,add_zero] at val
  have rzW : W.val p.r=0 := by rw [roots]; exact zw
  rw [rzW] at val
  have coef : (D.b-W.b)*(A.val p.r*B.val p.r*U.val p.r*V.val p.r)=0 := by
    linear_combination val
  have weight := sub_eq_zero.mp ((mul_eq_zero.mp coef).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun e => p.pr (A.positive_unique p.hp p.hr p.za e))
    (fun e => p.qr (B.positive_unique p.hq p.hr p.zb e))) uu.1) uu.2))
  exact Branch.ext orders (hd.trans hw.symm) weight

end
end ChemProofs.CPERecovery.TwoRate
