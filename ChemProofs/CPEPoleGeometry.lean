module

public import ChemProofs.HeterogeneousCPE
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Real pole geometry for three heterogeneous finite-memory GL branches at T = 2. -/

@[expose] public section

namespace ChemProofs.CPERecovery

open Polynomial
open scoped Polynomial

noncomputable section

/-- Allow arbitrary real conductance shift and weight in the comparison model.
Zero weights therefore also represent circuits with fewer than three branches. -/
@[ext] structure Branch where
  a : ℝ
  h : ℝ
  b : ℝ
  ha : 0 < a
  ha' : a < 1

namespace Branch

def e (B : Branch) := B.h - B.a
def v (B : Branch) := B.a * (1 - B.a) / 2
def w (B : Branch) := (2 - B.a) / 3 * B.v
def val (B : Branch) (z : ℝ) := z ^ 3 + B.e * z ^ 2 - B.v * z - B.w
def slope (B : Branch) (z : ℝ) := 3 * z ^ 2 + 2 * B.e * z - B.v

def P (B : Branch) : ℝ[X] := CommonOrderCPE.branch B.a 0 B.h

theorem eval_P (B : Branch) (z : ℝ) : B.P.eval z = B.val z := by
  norm_num [P, CommonOrderCPE.branch, CommonOrderCPE.base, CommonOrderCPE.delay,
    CommonOrderCPE.lag, val, e, v, w]
  ring

theorem polynomial_form (B : Branch) : B.P=(X:ℝ[X])^3+C B.e*X^2-C B.v*X-C B.w := by
  letI : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k:ℝ)) Nat.cast_injective
  apply Polynomial.funext
  intro z
  simp [eval_P,val]

theorem slope_P (B : Branch) (z : ℝ) : B.P.derivative.eval z = B.slope z := by
  norm_num [P, CommonOrderCPE.branch, CommonOrderCPE.base, CommonOrderCPE.delay,
    CommonOrderCPE.lag, slope, e, v, derivative_mul]
  ring

theorem coeffs (B : Branch) :
    0 < B.v ∧ B.v ≤ 1 / 8 ∧ 2 * B.v - 3 * B.w = B.a * B.v ∧
      0 < 2 * B.v - 3 * B.w :=
  HeterogeneousCPE.admissible_coefficients B.ha B.ha' rfl rfl

theorem w_pos (B : Branch) : 0 < B.w :=
  mul_pos (div_pos (by linarith [B.ha']) (by norm_num)) B.coeffs.1

theorem positive_unique (B : Branch) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : B.val x = 0) (h₂ : B.val y = 0) : x = y := by
  have hv := B.coeffs.1
  have hw := B.w_pos
  have hz : (x - y) * (x^2 * y^2 + B.v * x * y + B.w * (x+y)) = 0 := by
    unfold val at h₁ h₂
    linear_combination y^2 * h₁ - x^2 * h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

/-- A positive pole p and a negative pole -n in the same branch obey
(p*n)^2 = v*p*n - w*(p-n), independently of the conductance shift. -/
theorem pair_eq (B : Branch) {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hx : B.val p = 0) (hy : B.val (-n) = 0) :
    (p*n)^2 - B.v*(p*n) + B.w*(p-n) = 0 := by
  have h : (p+n) * ((p*n)^2 - B.v*(p*n) + B.w*(p-n)) = 0 := by
    unfold val at hx hy
    linear_combination n^2 * hx - p^2 * hy
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private theorem prod_bounds {x y l u k t : ℝ} (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hx : l ≤ x ∧ x ≤ u) (hy : k ≤ y ∧ y ≤ t) :
    l*k ≤ x*y ∧ x*y ≤ u*t :=
  ⟨mul_le_mul hx.1 hy.1 hk (hl.trans hx.1),
   mul_le_mul hx.2 hy.2 (hk.trans hy.1) (hl.trans (hx.1.trans hx.2))⟩

/-- Root enclosures use integers in ten-thousandths. The two negative
observations are represented by their positive magnitudes. -/
def Band (l u x : ℝ) : Prop := l/10000 ≤ x ∧ x ≤ u/10000

theorem exclude_large (B : Branch) {p n : ℝ} (hp : Band 6502 6503 p)
    (hn : 3025/10000 ≤ n ∧ n ≤ 5368/10000) (hz : B.val p = 0) :
    B.val (-n) ≠ 0 := by
  intro hm
  rcases hp with ⟨hp,hp'⟩
  obtain ⟨hn,hn'⟩ := hn
  have hd := (prod_bounds (by norm_num : (0:ℝ) ≤ 6502/10000)
    (by norm_num : (0:ℝ) ≤ 3025/10000) ⟨hp,hp'⟩ ⟨hn,hn'⟩).1
  have h := B.pair_eq (by linarith) (by linarith) hz hm
  have hdv : 0 < (p*n)*(p*n-B.v) :=
    mul_pos (by linarith) (by linarith [B.coeffs.2.1])
  have hws := mul_pos B.w_pos (show 0 < p-n by linarith)
  nlinarith only [h, hdv, hws]

theorem exclude_cross (B : Branch) {p n : ℝ} (hp : Band 3492 3493 p)
    (hn : Band 3025 3026 n) (hz : B.val p = 0) : B.val (-n) ≠ 0 := by
  intro hm
  rcases hp with ⟨hp,hp'⟩
  rcases hn with ⟨hn,hn'⟩
  obtain ⟨dl,du⟩ := prod_bounds (by norm_num : (0:ℝ) ≤ 3492/10000)
    (by norm_num : (0:ℝ) ≤ 3025/10000) ⟨hp,hp'⟩ ⟨hn,hn'⟩
  have h := B.pair_eq (by linarith) (by linarith) hz hm
  have hv := B.coeffs.1
  have hs : 46/1000 < p-n := by linarith
  have hd : 105/1000 < p*n := by linarith
  have hd' : p*n < 106/1000 := by linarith
  have hvd : p*n < B.v := by
    by_contra! hh
    have ht := mul_nonneg (show 0 ≤ p*n by linarith) (sub_nonneg.mpr hh)
    have hw := mul_pos B.w_pos (show 0 < p-n by linarith)
    nlinarith only [ht,hw,h]
  have ha : B.a < 3/4 := by
    by_contra! hh
    have ht := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ B.a-1/4 by linarith)
    have he : B.v = B.a*(1-B.a)/2 := rfl
    nlinarith only [ht, he, hvd, hd]
  have small := mul_le_mul (show (5:ℝ)/4 ≤ 2-B.a by linarith)
    (show (46:ℝ)/1000 ≤ p-n by linarith) (by norm_num) (by linarith)
  have upper : 3*(p*n)-(2-B.a)*(p-n) ≤ 3*(106/1000)-(5/4)*(46/1000) := by
    linarith
  have prod := mul_le_mul_of_nonneg_left upper hv.le
  have cap := mul_le_mul_of_nonneg_right B.coeffs.2.1
    (by norm_num : (0:ℝ) ≤ 3*(106/1000)-(5/4)*(46/1000))
  have square := mul_le_mul (show (105:ℝ)/1000 ≤ p*n by linarith)
    (show (105:ℝ)/1000 ≤ p*n by linarith) (by norm_num) (by linarith)
  unfold w at h
  nlinarith only [h, prod, cap, square]

theorem exclude_both (B : Branch) {p n m : ℝ} (hp : Band 2678 2679 p)
    (hn : Band 5367 5368 n) (hm : Band 3025 3026 m) (hz : B.val p = 0)
    (hz' : B.val (-m) = 0) : B.val (-n) ≠ 0 := by
  intro hz''
  rcases hp with ⟨hp,hp'⟩
  rcases hn with ⟨hn,hn'⟩
  rcases hm with ⟨hm,hm'⟩
  have h₁ := B.pair_eq (by linarith) (by linarith) hz hz''
  have h₂ := B.pair_eq (by linarith) (by linarith) hz hz'
  have delta : (n-m)*(p^2*(n+m)-B.v*p-B.w) = 0 := by linear_combination h₁-h₂
  have ht := (mul_eq_zero.mp delta).resolve_left (show n-m ≠ 0 by linarith)
  have vv : p^2*(p*(n+m)-n*m-B.v) = 0 := by linear_combination h₁+(p-n)*ht
  have hv := (mul_eq_zero.mp vv).resolve_left (pow_ne_zero 2 (by linarith))
  have hw : B.w = p*(n*m) := by linear_combination -ht+p*hv
  obtain ⟨nm,nm'⟩ := prod_bounds (by norm_num : (0:ℝ) ≤ 5367/10000)
    (by norm_num : (0:ℝ) ≤ 3025/10000) ⟨hn,hn'⟩ ⟨hm,hm'⟩
  have ps := (prod_bounds (by norm_num : (0:ℝ) ≤ 2678/10000)
    (by norm_num : (0:ℝ) ≤ (5367+3025)/10000) ⟨hp,hp'⟩
    (show (5367+3025)/10000 ≤ n+m ∧ n+m ≤ (5368+3026)/10000 from
      ⟨by linarith, by linarith⟩)).2
  have pw := mul_le_mul hp nm (by norm_num) (by linarith)
  linarith only [B.coeffs.2.2.2, hv, hw, nm, ps, pw]


/-- Shift which places a nonzero real root at x. This formula works on either side of zero. -/
def shiftAt (a x : ℝ) :=
  a - x + (a*(1-a)/2)/x + ((2-a)/3*(a*(1-a)/2))/x^2

theorem shift_iff (B : Branch) {x : ℝ} (hx : x ≠ 0) :
    B.val x = 0 ↔ B.h = shiftAt B.a x := by
  have iden : x^2 * (B.h-shiftAt B.a x) = B.val x := by
    unfold val e w v shiftAt
    field_simp [hx]
    ring
  rw [← iden, mul_eq_zero]
  simp [hx, sub_eq_zero]

/-- Exact feasibility test for a positive/negative pole pair at a given
exponent. Only a cubic in the unknown exponent remains after eliminating h. -/
theorem pair_iff (B : Branch) {p n : ℝ} (hp : 0 < p) (hn : 0 < n) :
    (B.val p = 0 ∧ B.val (-n) = 0) ↔ B.h = shiftAt B.a p ∧
      6*(p*n)^2 = B.a*(1-B.a)*(3*(p*n)-(2-B.a)*(p-n)) := by
  constructor
  · rintro ⟨x,y⟩
    refine ⟨(B.shift_iff hp.ne').mp x, ?_⟩
    have h := B.pair_eq hp hn x y
    unfold w v at h
    linear_combination 6*h
  · rintro ⟨hh,ht⟩
    have x := (B.shift_iff hp.ne').mpr hh
    refine ⟨x, ?_⟩
    have E : (p*n)^2 - B.v*(p*n)+B.w*(p-n) = 0 := by
      unfold w v
      linear_combination (1/6:ℝ)*ht
    have z : p^2 * B.val (-n) = 0 := by
      unfold val at x ⊢
      linear_combination n^2*x-(p+n)*E
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 hp.ne')

end Branch
end
end ChemProofs.CPERecovery
