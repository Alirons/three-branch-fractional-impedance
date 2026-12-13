module

public import ChemProofs.CPEComplexRecovery
public import ChemProofs.CPEOcticReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The quantifiers in the degree-eight argument and the incidence cubic. -/
@[expose] public section
namespace ChemProofs.CPERecovery.PoleLimits
open Global Polynomial Complex
open scoped Polynomial
noncomputable section

/-- The root count in §5 is for the entire open interval, before testing
whether a root produces a physical branch. -/
theorem incidence_root_bound {k l x y z : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (a : k*x^3+(3*l-3*k)*x^2+(2*k-3*l)*x-6*l^2=0)
    (b : k*y^3+(3*l-3*k)*y^2+(2*k-3*l)*y-6*l^2=0)
    (c : k*z^3+(3*l-3*k)*z^2+(2*k-3*l)*z-6*l^2=0) :
    x=y ∨ x=z ∨ y=z := by
  by_contra! h
  obtain ⟨xy,xz,yz⟩ := h
  simp only [sub_eq_add_neg] at a b c
  have eq := Branch.cubic_factor xy xz yz a b c 1
  have pos := mul_pos (mul_pos (mul_pos hk (sub_pos.mpr hx.2)) (sub_pos.mpr hy.2))
    (sub_pos.mpr hz.2)
  nlinarith only [eq,pos,sq_pos_of_pos hl]

private theorem nonreal_zero {K : ℝ × ℝ} (hk : TwoRate.nonreal K) {z : ℂ}
    (zero : ev z (quad K)=0) : z.im ≠ 0 := by
  have eq : z^2+(K.1:ℂ)*z+K.2=0 := by simpa [ev,quad] using zero
  intro h
  have re := congrArg Complex.re eq
  simp [pow_two,mul_re,h] at re
  unfold TwoRate.nonreal at hk
  nlinarith only [hk,re,sq_nonneg (2*z.re+K.1)]

private theorem away {z : ℂ} (im : z.im ≠ 0) (r : ℝ) : ev z (lin r) ≠ 0 := by
  have ne : z-(r:ℂ) ≠ 0 := sub_ne_zero.mpr fun e => im (by rw [e]; rfl)
  simpa [ev,lin] using ne

private theorem real_term {K : ℝ × ℝ} {z : ℂ}
    (zero : ev z (quad K)=0) (im : z.im ≠ 0) {A : Branch} {p n m : ℝ}
    (roots : ∀ t, A.val t=(t-p)*(t+n)*(t+m)) :
    At (ev z) (emb (quad K)*term A) 0 := by
  refine ⟨quad K*C A.b,A.P,?_,?_,?_⟩
  · rw [RealPair.as_poly A roots,map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero (away im p) (away im (-n))) (away im (-m))
  · rw [map_mul,term,mul_div_assoc]
  · rw [map_mul,zero,zero_mul,zero_div]

/-- At *each* zero of the pure quadratic, recover the regularized value
directly from an octic record. There is no choice of a half-plane here. -/
theorem octic_either_zero {d : ℝ} {A B D : Branch} {N Q : ℝ[X]}
    (I : Physical A B D) (o : Octic.Observation.Record d A B D N Q)
    (z : ℂ) (zero : ev z (quad (TwoRate.key D I.poles.r))=0) :
    z.im ≠ 0 ∧ At (ev z)
      (emb (quad (TwoRate.key D I.poles.r))*Global.response A B D)
      ((D.b:ℂ)/(z-I.poles.r)) := by
  obtain ⟨l,_⟩ := Octic.Observation.octic_to_quintic I o
  let K := TwoRate.key D I.poles.r
  have im := nonreal_zero (TwoRate.pure_key D I.hd I.poles.hr I.poles.zd) zero
  have pureValue : At (ev z) (emb (quad K)*term D) ((D.b:ℂ)/(z-I.poles.r)) := by
    refine ⟨C D.b,lin I.poles.r,away im _,?_,?_⟩
    · unfold term
      have mon : (quad K).Monic := by unfold quad; monicity!
      have fac : D.P=lin I.poles.r*quad K := TwoRate.factor_poly D I.poles.zd
      rw [fac,map_mul]
      apply (eq_div_iff (lin_nz I.poles.r)).mpr
      calc
        _ = (emb (C D.b)/(emb (lin I.poles.r)*emb (quad K)))*
            (emb (lin I.poles.r)*emb (quad K)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (lin_nz I.poles.r) (emb_nz mon.ne_zero))
    · simp [ev,lin]
  refine ⟨im,?_⟩
  rw [Global.response,mul_add,mul_add]
  simpa only [zero_add] using
    (((real_term zero im l.left).add (real_term zero im l.right)).add pureValue)

end
end ChemProofs.CPERecovery.PoleLimits
