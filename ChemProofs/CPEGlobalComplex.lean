module

public import ChemProofs.CPEGlobalRecord
public import ChemProofs.CPEPairMultiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree

/-! A nonreal pole pair identifies each positive branch carrying it. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
open scoped Polynomial
noncomputable section

theorem Row.coefficients (R : Row) :
    R.branch.v=R.root*R.key.1-R.key.2 ∧ R.branch.w=R.root*R.key.2 := by
  have z := R.zero
  unfold Branch.val at z
  dsimp [Row.key,TwoRate.key]
  exact ⟨by ring,by linear_combination -z⟩

theorem Row.key_pos (R : Row) : 0<R.key.1 ∧ 0<R.key.2 := by
  have l := pos_of_mul_pos_right (R.coefficients.2 ▸ R.branch.w_pos) R.positive.le
  exact ⟨pos_of_mul_pos_right (show 0<R.root*R.key.1 by linarith [R.coefficients.1,R.branch.coeffs.1]) R.positive.le,l⟩

private theorem root_order (R : Row) {K : ℝ × ℝ} (h : R.key=K) :
    K.1*R.branch.a^3+(3*K.2-3*K.1)*R.branch.a^2+(2*K.1-3*K.2)*R.branch.a-6*K.2^2=0 := by
  obtain ⟨v,w⟩ := R.coefficients
  rw [h] at v w
  have id : K.1*R.branch.w-(R.branch.v+K.2)*K.2=0 := by rw [v,w]; ring
  unfold Branch.w Branch.v at id
  linear_combination 6*id

theorem at_most_two_roots (R S T : Row) (hs : S.key=R.key) (ht : T.key=R.key) :
    R.root=S.root ∨ R.root=T.root ∨ S.root=T.root := by
  have same (U V : Row) (u : U.key=R.key) (v : V.key=R.key) (a : U.branch.a=V.branch.a) :
      U.root=V.root := by
    have x := U.coefficients.1
    have y := V.coefficients.1
    rw [u] at x
    rw [v] at y
    have vv : U.branch.v=V.branch.v := by unfold Branch.v; rw [a]
    apply mul_right_cancel₀ R.key_pos.1.ne'
    linarith only [x,y,vv]
  by_contra! distinct
  obtain ⟨rs,rt,st⟩ := distinct
  have fact := Branch.cubic_factor (fun a => rs (same R S rfl hs a))
    (fun a => rt (same R T rfl ht a)) (fun a => st (same S T hs ht a))
    (root_order R rfl) (root_order S hs) (root_order T ht) 1
  have sg := mul_pos (mul_pos (mul_pos R.key_pos.1 (sub_pos.mpr R.branch.ha'))
    (sub_pos.mpr S.branch.ha')) (sub_pos.mpr T.branch.ha')
  nlinarith only [fact,sg,sq_nonneg R.key.2]

private theorem two_support (R : Row) : ∃ s : ℝ, R.root≠s ∧
    ∀ U : Row, U.key=R.key → U.root=R.root ∨ U.root=s := by
  by_cases ex : ∃ S : Row, S.key=R.key ∧ R.root≠S.root
  · obtain ⟨S,hs,ne⟩ := ex
    refine ⟨S.root,ne,fun U hu => ?_⟩
    exact ((at_most_two_roots R S U hs hu).resolve_left ne).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
  · exact ⟨R.root+1,by linarith,fun U hu => Or.inl (by
      by_contra ne; exact ex ⟨U,hu,Ne.symm ne⟩)⟩

abbrev Rows := Fin 3 → Row
def flow (T : Rows) := response (T 0).branch (T 1).branch (T 2).branch
def Distinct (T : Rows) := Function.Injective (fun i => (T i).root)

/-- Different branches may share a positive pole, but each monic denominator occurs once. -/
def DistinctDenominators (T : Rows) := Function.Injective (fun i => (T i).branch.P)

theorem Row.root_eq_of_denominator {R S : Row} (h : R.branch.P=S.branch.P) : R.root=S.root :=
  R.branch.positive_unique R.positive S.positive R.zero (by
    rw [← Branch.eval_P,h,Branch.eval_P]
    exact S.zero)

theorem Distinct.denominators {T : Rows} (h : Distinct T) : DistinctDenominators T :=
  fun _ _ e => h (Row.root_eq_of_denominator e)

private def ce (z : ℂ) : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
private theorem point_im (K : ℝ × ℝ) (h : TwoRate.nonreal K) : 0<(TwoRate.point K).im :=
  div_pos (Real.sqrt_pos.2 (sub_pos.mpr h)) (by norm_num)

private theorem separation {z : ℂ} (hz : 0<z.im) (r : ℝ) : z-(r:ℂ)≠0 := by
  intro e
  have h := congrArg Complex.im (sub_eq_zero.mp e)
  simp at h
  exact hz.ne' h

private def mass (K : ℝ × ℝ) (p : ℝ) (R : Row) : ℝ :=
  if R.key=K ∧ R.root=p then R.branch.b else 0
private def total (T : Rows) (K : ℝ × ℝ) (p : ℝ) :=
  mass K p (T 0)+mass K p (T 1)+mass K p (T 2)

private theorem rook (R : Row) {K : ℝ × ℝ} (hk : TwoRate.nonreal K)
    (vanish : ce (TwoRate.point K) (quad K)=0) :
    At (ce (TwoRate.point K)) (emb (quad K)*term R.branch)
      (if R.key=K then (R.branch.b:ℂ)/(TwoRate.point K-R.root) else 0) := by
  let z := TwoRate.point K
  have leval : ce z (lin R.root)=z-(R.root:ℂ) := by simp [ce,lin]
  have ln := separation (point_im K hk) R.root
  by_cases eqn : R.key=K
  · rw [ite_eq_left eqn]
    refine ⟨C R.branch.b,lin R.root,by rw [leval]; exact ln,?_,?_⟩
    · unfold term
      rw [R.factor,eqn,map_mul]
      have mon : (quad K).Monic := by unfold quad; monicity!
      apply (eq_div_iff (lin_nz R.root)).mpr
      calc
        _ = (emb (C R.branch.b)/(emb (lin R.root)*emb (quad K)))*(emb (lin R.root)*emb (quad K)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (lin_nz R.root) (emb_nz mon.ne_zero))
    · change _=ce z (C R.branch.b)/ce z (lin R.root)
      rw [leval]
      simp [ce,z]
  · rw [ite_eq_right eqn]
    have reg : ce z R.branch.P≠0 := fun h => eqn ((TwoRate.complex_key K hk R.branch R.zero).mp h)
    refine ⟨quad K*C R.branch.b,R.branch.P,reg,?_,?_⟩
    · simp only [term,map_mul]; ring
    · simp only [map_mul,vanish,zero_mul,zero_div]

private theorem principal (R : Row) (hk : TwoRate.nonreal R.key) {s : ℝ}
    (ne : R.root≠s) (cap : ∀ U : Row, U.key=R.key → U.root=R.root ∨ U.root=s) (T : Rows) :
    let z := TwoRate.point R.key
    At (ce z) (emb (quad R.key)*flow T)
      ((total T R.key R.root:ℂ)/(z-R.root)+(total T R.key s:ℂ)/(z-s)) := by
  let K := R.key
  let z := TwoRate.point K
  have rz : ce z R.branch.P=0 := (TwoRate.complex_key K hk R.branch R.zero).mpr rfl
  rw [R.factor,map_mul] at rz
  have leval : ce z (lin R.root)=z-(R.root:ℂ) := by simp [ce,lin]
  have vanish := (mul_eq_zero.mp rz).resolve_left (by rw [leval]; exact separation (point_im K hk) R.root)
  have one (U : Row) : At (ce z) (emb (quad K)*term U.branch)
      ((mass K R.root U:ℂ)/(z-R.root)+(mass K s U:ℂ)/(z-s)) := by
    have h := rook U hk vanish
    by_cases ku : U.key=K
    · rcases cap U ku with e|e
      · simpa [mass,ku,e,ne,K,z] using h
      · simpa [mass,ku,e,Ne.symm ne,K,z] using h
    · simpa [mass,ku,K,z] using h
  have h := ((one (T 0)).add (one (T 1))).add (one (T 2))
  change At (ce z) (emb (quad K)*flow T) _
  convert h using 1
  · unfold flow response; ring
  · simp only [total,Complex.ofReal_add]; dsimp only [K,z]; ring

private theorem independent {z : ℂ} (im : 0<z.im) {p s a b c d : ℝ} (ps : p≠s)
    (h : (a:ℂ)/(z-p)+(b:ℂ)/(z-s)=(c:ℂ)/(z-p)+(d:ℂ)/(z-s)) : a=c := by
  field_simp [separation im p,separation im s] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re,Complex.mul_im] at hi hr
  have mass : (a+b-c-d)*z.im=0 := by linear_combination hi
  have sm := (mul_eq_zero.mp mass).resolve_right im.ne'
  have e : (a-c)*(p-s)=0 := by linear_combination hr-(z.re-p)*sm
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ps))

private theorem total_self (T : Rows) (hd : DistinctDenominators T) (i : Fin 3) :
    total T (T i).key (T i).root=(T i).branch.b := by
  have val (j : Fin 3) (h : j≠i) : mass (T i).key (T i).root (T j)=0 := by
    apply ite_eq_right
    intro both
    apply h
    apply hd
    change (T j).branch.P=(T i).branch.P
    rw [(T j).factor,(T i).factor,both.1,both.2]
  have self : mass (T i).key (T i).root (T i)=(T i).branch.b := by simp [mass]
  have cases₃ : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
  rcases cases₃ i with rfl|rfl|rfl
  · simp only [total,self,val 1 (by decide),val 2 (by decide),add_zero]
  · simp only [total,self,val 0 (by decide),val 2 (by decide),zero_add,add_zero]
  · simp only [total,self,val 0 (by decide),val 1 (by decide),zero_add,add_zero]

/-- An observed conjugate pair recovers every individual branch carrying it, even if
    another branch shares the same pair. Only within-record distinctness is needed. -/
theorem nonreal_match_of_distinct_denominators {T U : Rows}
    (dt : DistinctDenominators T) (du : DistinctDenominators U)
    (same : flow T=flow U) (i : Fin 3) (w : (T i).branch.b≠0) (hk : TwoRate.nonreal (T i).key) :
    ∃ j, (T i).branch=(U j).branch := by
  let R := T i
  obtain ⟨s,ne,cap⟩ := two_support R
  have eqn := (principal R hk ne cap T).single (principal R hk ne cap U)
    (congrArg (fun f => emb (quad R.key)*f) same)
  have m := independent (point_im R.key hk) ne eqn
  rw [total_self T dt i] at m
  have found : ∃ j, (U j).key=R.key ∧ (U j).root=R.root := by
    by_contra! no
    have absent (j) : mass R.key R.root (U j)=0 := ite_eq_right (fun h => no j h.1 h.2)
    have zero : total U R.key R.root=0 := by simp [total,absent]
    exact w (m.trans zero)
  obtain ⟨j,kj,rj⟩ := found
  have bw : R.branch.b=(U j).branch.b := by simpa only [← kj,← rj,total_self U du j] using m
  have pol : R.branch.P=(U j).branch.P := by rw [R.factor,(U j).factor,kj,rj]
  exact ⟨j,Branch.eq_of_weighted_denominator w (by rw [bw,pol])⟩

theorem nonreal_match {T U : Rows} (dt : Distinct T) (du : Distinct U)
    (same : flow T=flow U) (i : Fin 3) (w : (T i).branch.b≠0) (hk : TwoRate.nonreal (T i).key) :
    ∃ j, (T i).branch=(U j).branch :=
  nonreal_match_of_distinct_denominators dt.denominators du.denominators same i w hk

end
end ChemProofs.CPERecovery.Global
