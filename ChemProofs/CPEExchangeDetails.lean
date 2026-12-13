module

public import ChemProofs.CPEOcticOnlyPair
public import ChemProofs.CPEComponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The observable quadratic, the omitted roots, and the two tests
    for prescribed weights in Sections 3 and 4. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic
open Model
noncomputable section

variable {p q t n m a v : ℝ}

/-- Interpolation in the precise format used for the quintic record. -/
theorem leading_and_values (pq : p ≠ q) {c e f i j : ℝ}
    (u : a*(p-q)*(p+i)=c*p^2+e*p+f) (w : v*(q-p)*(q+j)=c*q^2+e*q+f)
    (mass : a+v=c) (z : ℝ) :
    a*(z-q)*(z+i)+v*(z-p)*(z+j)=c*z^2+e*z+f := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr pq)
  linear_combination (z-q)*u-(z-p)*w+(p-q)*(z-p)*(z-q)*mass

theorem omitted_monotone (hp : 0<p) (ha : 0<a) :
    StrictAntiOn (fun i : ℝ => a/(p+i)) (Set.Ioi 0) := by
  intro i hi j hj h
  exact div_lt_div_of_pos_left ha (add_pos hp hi) (add_lt_add_right h _)

def numerator (a v p q i j z : ℝ) := a*(z-q)*(z+i)+v*(z-p)*(z+j)

theorem signs (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (ha : 0<a) (hv : 0<v) :
    let N := numerator a v p q m t
    0<N p ∧ N q<0 ∧ 0<N (-n) ∧ 0<N (-m) ∧ N (-t)<0 := by
  dsimp only [numerator]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [sub_self,mul_zero,zero_mul,add_zero]
    exact mul_pos (mul_pos ha (by linarith)) (by linarith)
  · simp only [sub_self,mul_zero,zero_mul,zero_add]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith)
  · exact add_pos
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith))
  · simp only [neg_add_cancel,mul_zero,zero_add]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith)
  · simp only [neg_add_cancel,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith)

theorem ratio_iff {u b : ℝ} (ha : 0<a) (hv : 0<v) (hu : 0<u) (hb : 0<b) :
    a/v=u/b ↔ ∃ k : ℝ, 0<k ∧ a=k*u ∧ v=k*b := by
  rw [div_eq_div_iff hv.ne' hb.ne']
  constructor
  · intro e
    refine ⟨a/u,div_pos ha hu,(div_mul_cancel₀ _ hu.ne').symm,?_⟩
    rw [div_mul_eq_mul_div,(eq_div_iff hu.ne')]
    exact e.symm.trans (mul_comm u v)
  · rintro ⟨k,_,rfl,rfl⟩
    ring

section
variable {A V U B : Branch}
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n)
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t)) (fv : ∀ z, V.val z=(z-q)*(z+n)*(z+m))
    (fu : ∀ z, U.val z=(z-p)*(z+n)*(z+m)) (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t))

include fa fv fu fb in
theorem products (z : ℝ) :
    let L := (z-p)*(z-q)*(z+n)*(z+m)*(z+t)
    A.val z*V.val z=(z+n)*L ∧ U.val z*B.val z=(z+m)*L := by
  dsimp only
  rw [fa,fv,fu,fb]
  constructor <;> ring

include hq qp ht tm mn fa fv fu fb in
theorem prescribed_I (D : Branch) (d : ℝ) (ha : 0<A.b) (hv : 0<V.b) :
    A.b/V.b=((p+t)*(n-t))/((q+n)*(m-t)) ↔
    ∃ u b : ℝ, 0<u ∧ 0<b ∧ Same d A V D d {U with b:=u} {B with b:=b} D := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  have nt := sub_pos.mpr (tm.trans mn)
  have mt := sub_pos.mpr tm
  rw [ratio_iff ha hv (by positivity) (by positivity)]
  have iff' (u b : ℝ) := full_exchange_iff (D:=D) (U:={U with b:=u}) (B:={B with b:=b})
    d hq qp ht tm mn ha fa fv fu fb
  constructor
  · rintro ⟨k,hk,ka,kv⟩
    refine ⟨k*((p+m)*(n-t)),k*((q+t)*(m-t)),by positivity,by positivity,?_⟩
    exact (iff' _ _).mpr ⟨k,hk,ka,kv,rfl,rfl⟩
  · rintro ⟨u,b,_,_,same⟩
    obtain ⟨k,hk,ka,kv,_⟩ := (iff' u b).mp same
    exact ⟨k,hk,ka,kv⟩

include hq qp ht tm mn fa fv fu fb in
theorem prescribed_II (D : Branch) (d : ℝ) (hu : 0<U.b) (hb : 0<B.b) :
    U.b/B.b=((p+m)*(n-t))/((q+t)*(m-t)) ↔
    ∃ a v : ℝ, 0<a ∧ 0<v ∧ Same d {A with b:=a} {V with b:=v} D d U B D := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  have nt := sub_pos.mpr (tm.trans mn)
  have mt := sub_pos.mpr tm
  rw [ratio_iff hu hb (by positivity) (by positivity)]
  have iff' (a v : ℝ) (ha : 0<a) := full_exchange_iff (D:=D) (A:={A with b:=a}) (V:={V with b:=v})
    d hq qp ht tm mn ha fa fv fu fb
  constructor
  · rintro ⟨k,hk,ku,kb⟩
    have ka : 0<k*((p+t)*(n-t)) := by positivity
    exact ⟨_,k*((q+n)*(m-t)),ka,by positivity,(iff' _ _ ka).mpr ⟨k,hk,rfl,rfl,ku,kb⟩⟩
  · rintro ⟨a,v,ha,_,same⟩
    obtain ⟨k,hk,_,_,ku,kb⟩ := (iff' a v ha).mp same
    exact ⟨k,hk,ku,kb⟩

end
end
end ChemProofs.CPERecovery.Octic
