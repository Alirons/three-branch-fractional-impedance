module

public import ChemProofs.CPENyquistLaw
public import ChemProofs.CPEGlobalComplex
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! The principal coefficients in Section 5. -/
@[expose] public section
namespace ChemProofs.CPERecovery.PoleLimits
open Global Nyquist Filter Topology Polynomial Complex
open scoped Polynomial
noncomputable section

def remnant (B : Branch) (r : ℝ) :=
  r^2 + (TwoRate.key B r).1*r + (TwoRate.key B r).2

def contribution (B : Branch) (r : ℝ) :=
  if B.val r=0 then r^2*B.b/remnant B r else 0

theorem remnant_pos (B : Branch) {r : ℝ} (hr : 0<r) (h : B.val r=0) :
    0 < remnant B r := by
  let R : Row := ⟨B,r,hr,h⟩
  exact add_pos (add_pos (sq_pos_of_pos hr) (mul_pos R.key_pos.1 hr)) R.key_pos.2

theorem branch_limit (B : Branch) {r : ℝ} (hr : 0<r) :
    Tendsto (fun z : ℂ => (z-r)*part B z) (𝓝[≠] (r:ℂ)) (𝓝 (contribution B r:ℂ)) := by
  unfold contribution
  by_cases hit : B.val r=0
  · rw [ite_eq_left hit]
    let k := TwoRate.key B r
    let q (z : ℂ) := z^2 + (k.1:ℂ)*z + k.2
    have factor (z : ℂ) : Nyquist.den B z=(z-r)*q z := by
      rw [← polynomial,TwoRate.factor_poly B hit]
      simp only [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,eval₂_add,eval₂_pow,ofRealHom_eq_coe,q,k]
    have val : q (r:ℂ)=(remnant B r:ℂ) := by simp [q,k,remnant]
    have nz : q (r:ℂ)≠0 := by rw [val]; exact ofReal_ne_zero.mpr (remnant_pos B hr hit).ne'
    have c : ContinuousAt (fun z : ℂ => (B.b:ℂ)*z^2/q z) (r:ℂ) :=
      (by fun_prop : ContinuousAt (fun z : ℂ => (B.b:ℂ)*z^2) (r:ℂ)).div
        (by unfold q; fun_prop) nz
    have t : Tendsto (fun z : ℂ => (B.b:ℂ)*z^2/q z) (𝓝[≠] (r:ℂ))
        (𝓝 ((B.b:ℂ)*(r:ℂ)^2/q (r:ℂ))) := c.continuousWithinAt
    rw [val,mul_comm (B.b:ℂ),← ofReal_pow,← ofReal_mul,← ofReal_div] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have diff : z-r≠0 := sub_ne_zero.mpr hz
    rw [part,factor]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  · rw [ite_eq_right hit,ofReal_zero]
    have nz : Nyquist.den B (r:ℂ) ≠ 0 := by
      simpa only [Nyquist.den,Branch.val,ofReal_add,ofReal_sub,ofReal_mul,ofReal_pow] using
        (ofReal_ne_zero.mpr hit)
    have c : ContinuousAt (fun z : ℂ => (z-r)*part B z) (r:ℂ) := by
      unfold part
      exact (by fun_prop : ContinuousAt (fun z : ℂ => z-r) (r:ℂ)).mul
        (ContinuousAt.div (by fun_prop) (by unfold Nyquist.den; fun_prop) nz)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s:={(r:ℂ)}ᶜ))
    simpa only [sub_self,zero_mul] using t

theorem positive_residue (d : ℝ) (A B D : Branch) {r : ℝ} (hr : 0<r)
    (a : 0<A.b) (b : 0<B.b) (c : 0<D.b) (hit : A.val r=0 ∨ B.val r=0 ∨ D.val r=0) :
    let R := contribution A r + contribution B r + contribution D r
    0<R ∧ Tendsto (fun z : ℂ => (z-r)*Nyquist.response d A B D z) (𝓝[≠] (r:ℂ)) (𝓝 (R:ℂ)) := by
  have pos (U : Branch) (w : 0<U.b) (h : U.val r=0) : 0<contribution U r := by
    rw [contribution,ite_eq_left h]
    exact div_pos (mul_pos (sq_pos_of_pos hr) w) (remnant_pos U hr h)
  have nn (U : Branch) (w : 0<U.b) : 0≤contribution U r := by
    by_cases h : U.val r=0
    · exact (pos U w h).le
    · simp [contribution,h]
  constructor
  · rcases hit with h|h|h
    · linarith [pos A a h,nn B b,nn D c]
    · linarith [nn A a,pos B b h,nn D c]
    · linarith [nn A a,nn B b,pos D c h]
  · have t : Tendsto (fun z : ℂ => (z-r)*(d:ℂ)) (𝓝[≠] (r:ℂ)) (𝓝 0) := by
      have m := (continuous_id.sub (continuous_const (y:=(r:ℂ)))).mul
        (continuous_const (y:=(d:ℂ)))
      have t := (m.continuousAt (x:=(r:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s:={(r:ℂ)}ᶜ))
      simp at t
      exact t
    simp only [Nyquist.response,mul_add,ofReal_add]
    have total := ((t.add (branch_limit A hr)).add (branch_limit B hr)).add (branch_limit D hr)
    rw [zero_add] at total
    exact total

def ev (z : ℂ) : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
def incidence (K : ℝ × ℝ) (R : Row) : ℝ := if R.key=K then R.branch.b else 0
def atPair (K : ℝ × ℝ) (R : Row) : ℂ := (incidence K R:ℂ)/(TwoRate.point K-R.root)

theorem nonrealTerm (K : ℝ × ℝ) (hk : TwoRate.nonreal K) (R : Row)
    (zero : ev (TwoRate.point K) (quad K)=0) :
    At (ev (TwoRate.point K)) (emb (quad K)*term R.branch) (atPair K R) := by
  let z := TwoRate.point K
  have leval : ev z (lin R.root)=z-(R.root:ℂ) := by simp [ev,lin]
  have im : 0<z.im := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hk)) two_pos
  have ln : z-R.root≠0 := sub_ne_zero.mpr fun eq =>
    im.ne' (by rw [eq]; rfl)
  unfold atPair incidence
  by_cases h : R.key=K
  · rw [ite_eq_left h]
    refine ⟨C R.branch.b,lin R.root,by rw [leval]; exact ln,?_,?_⟩
    · unfold term
      rw [R.factor,h,map_mul]
      have mon : (quad K).Monic := by unfold quad; monicity!
      apply (eq_div_iff (lin_nz R.root)).mpr
      calc
        _ = (emb (C R.branch.b)/(emb (lin R.root)*emb (quad K)))*(emb (lin R.root)*emb (quad K)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (lin_nz R.root) (emb_nz mon.ne_zero))
    · rw [leval]; simp [ev,z]
  · rw [ite_eq_right h,ofReal_zero,zero_div]
    have reg : ev z R.branch.P≠0 := fun x => h ((TwoRate.complex_key K hk R.branch R.zero).mp x)
    refine ⟨quad K*C R.branch.b,R.branch.P,reg,?_,?_⟩
    · rw [map_mul,term,mul_div_assoc]
    · rw [map_mul,zero,zero_mul,zero_div]

def size (K : ℝ × ℝ) (R : Row) := normSq (TwoRate.point K-R.root)
def intensity (K : ℝ × ℝ) (R : Row) := incidence K R / size K R

theorem nonreal_residue (A B D : Row) (hk : TwoRate.nonreal A.key)
    (a : 0<A.branch.b) (b : 0<B.branch.b) (c : 0<D.branch.b) :
    let K := A.key
    let ξ := TwoRate.point K
    let V := atPair K A+atPair K B+atPair K D
    At (ev ξ) (emb (quad K)*Global.response A.branch B.branch D.branch) V ∧
      V.im = -ξ.im * (intensity K A+intensity K B+intensity K D) ∧ V.im<0 := by
  let K := A.key
  let ξ := TwoRate.point K
  have im : 0<ξ.im := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hk)) two_pos
  have nz (R : Row) : ξ-R.root≠0 := sub_ne_zero.mpr fun eq => im.ne' (by rw [eq]; rfl)
  have vanish : ev ξ (quad K)=0 := by
    have h : ev ξ A.branch.P=0 := (TwoRate.complex_key K hk A.branch A.zero).mpr rfl
    rw [A.factor,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa [ev,lin] using nz A)
  have value (R : Row) : (atPair K R).im= -ξ.im*intensity K R := by
    simp [atPair,div_im,ξ,intensity,size]
    <;> ring
  have sq (R : Row) : 0<size K R := normSq_pos.mpr (nz R)
  have nn (R : Row) (w : 0<R.branch.b) : 0 ≤ intensity K R := by
    apply div_nonneg _ (sq R).le
    unfold incidence
    split <;> linarith
  have pos : 0 < intensity K A := div_pos (by simpa [incidence,K] using a) (sq A)
  have all := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg pos (nn B b)) (nn D c)
  have atR := fun R => nonrealTerm K hk R vanish
  refine ⟨?_,?_,?_⟩
  · rw [Global.response,mul_add,mul_add]
    exact ((atR A).add (atR B)).add (atR D)
  · rw [add_im,add_im,value,value,value]; ring
  · rw [add_im,add_im,value,value,value,← mul_add,← mul_add]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr im) all

end
end ChemProofs.CPERecovery.PoleLimits
