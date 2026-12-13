module

public import ChemProofs.CPESharedPositive
import Mathlib.Tactic.LinearCombination

/-! The weak pole alignment of Section 5 and the linear numerator in
Section 6 after a simple negative root cancels. -/
@[expose] public section
namespace ChemProofs.CPERecovery
noncomputable section

namespace Global

/-- Once the common pure term is removed, weak ordering suffices.
In particular these hypotheses permit the two resistive poles to coincide. -/
theorem weak_pair_alignment {A B U V : Row} (ab : B.root≤A.root) (uv : V.root≤U.root)
    (wa : 0<A.branch.b) (wb : 0<B.branch.b) (wu : 0<U.branch.b) (wv : 0<V.branch.b)
    (same : pair A.branch B.branch=pair U.branch V.branch) :
    A.root=U.root ∧ B.root=V.root ∧ (A.root=B.root ↔ U.root=V.root) := by
  have compare {I J K L : Row} (ord : L.root≤K.root)
      (wi : 0<I.branch.b) (wj : 0<J.branch.b)
      (eq : pair I.branch J.branch=pair K.branch L.branch) :
      I.root≤K.root ∧ L.root≤J.root := by
    have i := pair_positive_cover (A:=I) (B:=J) (U:=K) (V:=L) eq wi wj
    have j := pair_positive_cover (A:=J) (B:=I) (U:=K) (V:=L) ((pair_flip _ _).trans eq) wj wi
    exact ⟨i.elim (fun e => e.le) (fun e => e.trans_le ord),
      j.elim (fun e => ord.trans e.symm.le) (fun e => e.symm.le)⟩
  have x := compare (I:=A) (J:=B) (K:=U) (L:=V) uv wa wb same
  have y := compare (I:=U) (J:=V) (K:=A) (L:=B) ab wu wv same.symm
  have f := le_antisymm x.1 y.1
  have g := le_antisymm y.2 x.2
  exact ⟨f,g,by rw [f,g]⟩

end Global

namespace Hidden

/-- Equality of residues at a positive pole fixes the new weight.
The common negative magnitude may sit in either position. -/
theorem residue_weight {r j x y a u : ℝ} (hr : 0<r) (hj : 0<j)
    (hx : 0<x) (hy : 0<y) :
    (a/((r+j)*(r+x))=u/((r+j)*(r+y)) ↔ a*(r+y)=u*(r+x)) ∧
    (a*(r+y)=u*(r+x) ↔ u=a*(r+y)/(r+x)) := by
  have h := add_pos hr hj
  constructor
  · rw [div_eq_div_iff (mul_pos h (add_pos hr hx)).ne' (mul_pos h (add_pos hr hy)).ne']
    constructor
    · intro e
      apply mul_left_cancel₀ h.ne'
      linear_combination e
    · intro e
      linear_combination (r+j)*e
  · rw [eq_div_iff (add_pos hr hx).ne']
    exact eq_comm

/-- Cancellation yields a linear numerator. Matching the two residues
is both necessary and sufficient for agreement of that numerator. -/
theorem cancellation_interpolation {p q n m t a b u v : ℝ}
    (hp : 0<p) (hq : 0<q) (pq : p≠q) (hm : 0<m) (mt : m<t) (tn : t<n)
    (bal : a*((q+t)*(t-m))=b*((p+t)*(n-t))) :
    let L := fun z : ℝ => (a+b)*z+a*(m-q-t)+b*(n-p-t)
    (∀ z : ℝ, a*(z-q)*(z+m)+b*(z-p)*(z+n)=(z+t)*L z) ∧
    ((∀ z : ℝ, L z=u*(z-q)+v*(z-p)) ↔
      a/((p+n)*(p+t))=u/((p+n)*(p+m)) ∧ b/((q+m)*(q+t))=v/((q+m)*(q+n))) := by
  let L := fun z : ℝ => (a+b)*z+a*(m-q-t)+b*(n-p-t)
  have ht := hm.trans mt
  have hn := ht.trans tn
  have fac (z : ℝ) : a*(z-q)*(z+m)+b*(z-p)*(z+n)=(z+t)*L z := by
    unfold L
    linear_combination bal
  have values : (∀ z : ℝ, L z=u*(z-q)+v*(z-p)) ↔
      L p=u*(p-q) ∧ L q=v*(q-p) := by
    constructor
    · intro f
      exact ⟨by rw [f]; ring,by rw [f]; ring⟩
    · rintro ⟨left,right⟩ z
      apply mul_left_cancel₀ (sub_ne_zero.mpr pq)
      unfold L at left right ⊢
      linear_combination (z-q)*left-(z-p)*right
  have pe : (p+t)*L p=(p-q)*(a*(p+m)) := by linear_combination -fac p
  have qe : (q+t)*L q=(q-p)*(b*(q+n)) := by linear_combination -fac q
  refine ⟨fac,?_⟩
  change (∀ z : ℝ, L z=u*(z-q)+v*(z-p)) ↔ _
  rw [values,(residue_weight (a:=a) (u:=u) hp hn ht hm).1,
    (residue_weight (a:=b) (u:=v) hq hm ht hn).1]
  constructor
  · rintro ⟨left,right⟩
    rw [left] at pe
    rw [right] at qe
    constructor
    · apply mul_left_cancel₀ (sub_ne_zero.mpr pq)
      linear_combination -pe
    · apply mul_left_cancel₀ (sub_ne_zero.mpr pq.symm)
      linear_combination -qe
  · rintro ⟨left,right⟩
    constructor
    · apply mul_left_cancel₀ (add_pos hp ht).ne'
      linear_combination pe+(p-q)*left
    · apply mul_left_cancel₀ (add_pos hq ht).ne'
      linear_combination qe+(q-p)*right

end Hidden

end
end ChemProofs.CPERecovery
