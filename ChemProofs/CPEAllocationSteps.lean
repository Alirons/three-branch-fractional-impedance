module

public import ChemProofs.CPEExchangeDetails
public import ChemProofs.CPEOcticReduction
public import ChemProofs.CPEOcticOnlyPair
public import ChemProofs.CPEStripIdentities
public import ChemProofs.CPEExactInequalities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! The scalar comparisons behind the root allocation, the continuation
on the full strip, and the endpoint signs for the pure branch. -/
@[expose] public section
namespace ChemProofs.CPERecovery
noncomputable section

namespace Octic

/-- No sorting or admissibility assumption on the magnitudes is needed. -/
theorem opposite_omissions {p q a b i j k l : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (total : a/(p+i)+b/(q+j)=a/(p+k)+b/(q+l)) :
    i < k ↔ l < j := by
  have left := omitted_monotone hp ha
  have right := omitted_monotone hq hb
  constructor
  · intro lt
    by_contra! le
    have u : a/(p+k) < a/(p+i) := left (show i ∈ Set.Ioi (0:ℝ) from hi) (show k ∈ Set.Ioi (0:ℝ) from hk) lt
    have v : b/(q+l)≤b/(q+j) := right.antitoneOn (show j ∈ Set.Ioi (0:ℝ) from hj) (show l ∈ Set.Ioi (0:ℝ) from hl) le
    linarith only [u,v,total]
  · intro lt
    by_contra! le
    have u : a/(p+i)≤a/(p+k) := left.antitoneOn (show k ∈ Set.Ioi (0:ℝ) from hk) (show i ∈ Set.Ioi (0:ℝ) from hi) le
    have v : b/(q+j) < b/(q+l) := right (show l ∈ Set.Ioi (0:ℝ) from hl) (show j ∈ Set.Ioi (0:ℝ) from hj) lt
    linarith only [u,v,total]

/-- Three reverse-ordered choices would force the forbidden middle slot. -/
theorem middle_omission : ∀ i j k : Slot,
    i.1 < j.1 → j.1 < k.1 → k.2 < j.2 → j.2 < i.2 →
    i=(0,2) ∧ j=(1,1) ∧ k=(2,0) := by
  decide +kernel

/-- The upper comparison does not assume the four hypothetical cubics. -/
theorem reversed_comparison {P Q N M : ℝ} (hp : 0 < P) (pq : P < Q) (hm : 0 < M) :
    P*N-Q*M=P*(N-M)-M*(Q-P) ∧
    P*(N-M)-M*(Q-P) < P*(N-M) ∧ P*(N-M) < P*(2*(Q-P)+(N-M)) := by
  exact ⟨by ring,sub_lt_self _ (mul_pos hm (sub_pos.mpr pq)),
    by nlinarith only [mul_pos hp (sub_pos.mpr pq)]⟩

theorem positive_ray_entries {p q n m t k : ℝ} (hq : 0 < q) (qp : q < p)
    (ht : 0 < t) (tm : t < m) (mn : m < n) (hk : 0 < k) :
    0 < k*((p+t)*(n-t)) ∧ 0 < k*((q+n)*(m-t)) ∧
    0 < k*((p+m)*(n-t)) ∧ 0 < k*((q+t)*(m-t)) := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  have nt := sub_pos.mpr (tm.trans mn)
  have mt := sub_pos.mpr tm
  exact ⟨mul_pos hk (mul_pos (add_pos hp ht) nt),mul_pos hk (mul_pos (add_pos hq hn) mt),
    mul_pos hk (mul_pos (add_pos hp hm) nt),mul_pos hk (mul_pos (add_pos hq ht) mt)⟩

theorem coordinate_increases : StrictMonoOn (fun a : ℝ => 3/(2-a)) (Set.Iio 1) := by
  intro a ha b hb ab
  have h : b < 1 := hb
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

open Collision Collision.DoubleCancellation

/-- In the surviving order, compare the two actual secants, including
the order of their endpoints, without a weight or record hypothesis. -/
theorem allocation_secants {p q n m t : ℝ} (hq : 0 < q) (qp : q < p)
    (ht : 0 < t) (tm : t < m) (mn : m < n)
    (a : admissiblePoles p n t) (v : admissiblePoles q n m)
    (u : admissiblePoles p n m) (b : admissiblePoles q m t) :
    let V := 1/n+1/m-1/q
    let U := 1/n+1/m-1/p
    let A := 1/n+1/t-1/p
    let B := 1/m+1/t-1/q
    V < U ∧ U < A ∧ A < B ∧ Collision.DoubleCancellation.slope V B=1/(q*m) ∧ Collision.DoubleCancellation.slope U A=1/(p*n) ∧
      Collision.DoubleCancellation.slope U A < Collision.DoubleCancellation.slope V B := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  obtain ⟨c,hc,hc',ac⟩ := a
  obtain ⟨g,hg,hg',ag⟩ := v
  obtain ⟨x,hx,hx',ax⟩ := u
  obtain ⟨y,hy,hy',ay⟩ := b
  have gap := (exponent_order hq qp ht tm mn ⟨hc,hc'⟩ ⟨hx,hx'⟩ ⟨hg,hg'⟩ ⟨hy,hy'⟩ ac ax ag ay).1
  have neg := one_div_lt_one_div_of_lt hq qp
  have ua := moving_negative hp hn ht tm ⟨x,hx,hx',ax⟩ ⟨c,hc,hc',ac⟩
  have vb := moving_negative hq hm ht (tm.trans mn)
    (show admissiblePoles q m n from by
      refine ⟨g,hg,hg',?_⟩
      exact ⟨by rw [ag.1]; ring,by rw [ag.2]; ring⟩)
    ⟨y,hy,hy',ay⟩
  have vb' : Collision.DoubleCancellation.slope (1/n+1/m-1/q) (1/m+1/t-1/q)=1/(q*m) := by
    rw [add_comm (1/n) (1/m)]
    exact vb.2.1
  have lt : q*m < p*n := (mul_lt_mul_of_pos_right qp hm).trans (mul_lt_mul_of_pos_left mn hp)
  dsimp only
  refine ⟨by linarith only [neg],ua.1,by linarith only [gap],vb',ua.2.1,?_⟩
  rw [vb',ua.2.1]
  exact one_div_lt_one_div_of_lt (mul_pos hq hm) lt

end Octic

namespace Cert
attribute [local irreducible] evaluate
set_option maxHeartbeats 1600000

/-- Bind the positivity checks and the printed formulas to every section
of the certified strip, including the diagonal and points off the graph. -/
theorem strip_inputs {c x : ℝ} (hc : c ∈ parameterInterval)
    (he : x-wideGuide c ∈ offsetInterval) :
    let z := atReal c x
    (∀ key ∈ stripPositive, 0 < z key) ∧
      z .p=z .n-z .gap ∧ z .m=Collision.w x/z .mass ∧ z .t=Collision.w c/z .mass ∧
      z .g=(z .ell-Real.sqrt (z .disc))/2 ∧ z .residual=Collision.v (z .y)-z .coeff := by
  have pos : ∀ key ∈ stripPositive, 0 < atReal c x key := by
    intro key hk
    have t := (certifiedEnclosure.facts hc he).positive key hk
    unfold continuation at t
    rwa [show wideGuide c+(x-wideGuide c)=x by ring] at t
  exact ⟨pos,strip_formulas (equations c x) pos⟩

end Cert

/-- The two endpoint evaluations before choosing a physical exponent. -/
theorem pure_endpoint_values {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    let D := fun a : ℝ => p^3-a*p^2-Collision.v a*p-Collision.w a
    Continuous D ∧ D 0=p^3 ∧ 0 < D 0 ∧ D 1=p^2*(p-1) ∧ D 1 < 0 := by
  let D := fun a : ℝ => p^3-a*p^2-Collision.v a*p-Collision.w a
  have left : D 0=p^3 := by unfold D Collision.w Collision.v; ring
  have right : D 1=p^2*(p-1) := by unfold D Collision.w Collision.v; ring
  have cont : Continuous D := by unfold D Collision.w Collision.v; fun_prop
  have pos : 0 < D 0 := by rw [left]; exact pow_pos hp 3
  have neg : D 1 < 0 := by rw [right]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hp) (sub_neg.mpr h1)
  exact ⟨cont,left,pos,right,neg⟩

end
end ChemProofs.CPERecovery
