module

public import ChemProofs.CPERecovery
import Mathlib.Tactic.LinearCombination

/-! Rational endpoint certificates for a full open region, including the exact
cancellation example. No pole locations are required of a competing circuit. -/

@[expose] public section

namespace ChemProofs.CPERecovery

open Polynomial
open scoped Polynomial Topology

noncomputable section

def Cross (I : Branch) (l u : ℝ) := I.val l * I.val u < 0

def Region (A B D : Branch) : Prop :=
  A.b ≠ 0 ∧ B.b ≠ 0 ∧ D.b ≠ 0 ∧
  Cross A (3492/10000) (3493/10000) ∧ Cross B (2678/10000) (2679/10000) ∧
  Cross D (6502/10000) (6503/10000) ∧ Cross A (-5368/10000) (-5367/10000) ∧
  Cross B (-3026/10000) (-3025/10000)

private theorem root_between (I : Branch) {l u : ℝ} (hlu : l ≤ u) (hc : Cross I l u) :
    ∃ x, (l ≤ x ∧ x ≤ u) ∧ I.val x = 0 := by
  have iv (P : ℝ[X]) (hl : P.eval l ≤ 0) (hr : 0 ≤ P.eval u) :
      ∃ x ∈ Set.Icc l u, P.eval x = 0 :=
    intermediate_value_Icc hlu P.continuous.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨hl,hr⟩)
  unfold Cross at hc
  by_cases hl : I.val l ≤ 0
  · have hr : 0 ≤ I.val u := by
      by_contra! hh
      linarith [mul_nonneg_of_nonpos_of_nonpos hl hh.le]
    obtain ⟨x,hx,h⟩ := iv I.P (by simpa [Branch.eval_P] using hl)
      (by simpa [Branch.eval_P] using hr)
    exact ⟨x,hx,by simpa [Branch.eval_P] using h⟩
  · have hr : I.val u ≤ 0 := by
      by_contra! hh
      linarith [mul_nonneg (le_of_lt (lt_of_not_ge hl)) hh.le]
    obtain ⟨x,hx,h⟩ := iv (-I.P) (by simp [Branch.eval_P]; linarith) (by simpa [Branch.eval_P])
    exact ⟨x,hx,by simpa [Branch.eval_P] using h⟩

/-- The rational endpoint signs describe an open subset of the reference
parameter space. Comparison circuits range over the entire branch model. -/
theorem region_identifiable {A B D U V W : Branch} {d e : ℝ}
    (hr : Region A B D) (hs : Same d A B D e U V W) :
    d = e ∧ bag A B D = bag U V W := by
  obtain ⟨a,b,c,ap,bq,ds,an,bm⟩ := hr
  obtain ⟨p,hp,ep⟩ := root_between A (by norm_num) ap
  obtain ⟨q,hq,eqn⟩ := root_between B (by norm_num) bq
  obtain ⟨s,ht,es⟩ := root_between D (by norm_num) ds
  obtain ⟨x,hx,ex⟩ := root_between A (by norm_num) an
  obtain ⟨y,hy,ey⟩ := root_between B (by norm_num) bm
  have rules := separated_windows hp hq ht
    (show Branch.Band 5367 5368 (-x) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    (show Branch.Band 3025 3026 (-y) from ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  have g : Pattern A B D := ⟨p,q,s,-x,-y,rules,ep,eqn,es,by simpa using ex,by simpa using ey⟩
  exact g.identifiable a b c hs

def nominalA : Branch := ⟨1/2,49/48,15,by norm_num,by norm_num⟩
def nominalB : Branch := ⟨5/6,173/144,2,by norm_num,by norm_num⟩
def nominalD : Branch := ⟨1/3,0,1,by norm_num,by norm_num⟩

theorem nominal_region : Region nominalA nominalB nominalD := by
  norm_num [Region, Cross, Branch.val, Branch.e, Branch.v, Branch.w, nominalA, nominalB, nominalD]

theorem nominal_identifiable {U V W : Branch} {d e : ℝ}
    (hs : Same d nominalA nominalB nominalD e U V W) :
    d = e ∧ bag nominalA nominalB nominalD = bag U V W :=
  region_identifiable nominal_region hs


/-- Vary the model order explicitly. The empty list has no branch contribution. -/
def listDen : List Branch → ℝ[X]
  | [] => 1
  | I :: tail => I.P * listDen tail

def listNum : List Branch → ℝ[X]
  | [] => 0
  | I :: tail => C I.b * listDen tail + I.P * listNum tail

def SameList (d : ℝ) (A B D : Branch) (e : ℝ) (xs : List Branch) : Prop :=
  (C d*den A B D+X^2*num A B D)*listDen xs =
  (C e*listDen xs+X^2*listNum xs)*den A B D

private theorem to_three {d e : ℝ} {A B D U V W : Branch} (H : SameList d A B D e [U,V,W]) :
    Same d A B D e U V W := by
  simpa [SameList,Same,listDen,listNum,den,num,mul_comm,mul_left_comm,mul_assoc] using H

private theorem prepend_zero {d e : ℝ} {A B D Z : Branch} {xs : List Branch}
    (hz : Z.b = 0) (H : SameList d A B D e xs) : SameList d A B D e (Z :: xs) := by
  unfold SameList at *
  simp only [listDen,listNum,hz,map_zero,zero_mul,zero_add]
  linear_combination Z.P*H

/-- Lift a three-slot recovery theorem to actual lists with zero to three
branches. Short lists are ruled out and equality recovers all three entries. -/
theorem list_identifiable_of_three {d e : ℝ} {A B D : Branch} {xs : List Branch}
    (a : A.b ≠ 0) (b : B.b ≠ 0) (c : D.b ≠ 0)
    (recover : ∀ U V W, Same d A B D e U V W → d = e ∧ bag A B D = bag U V W)
    (hl : xs.length ≤ 3) (H : SameList d A B D e xs) :
    d = e ∧ ∃ U V W, xs = [U,V,W] ∧ bag A B D = bag U V W := by
  let Z : Branch := { A with b := 0 }
  have hz : Z.b = 0 := rfl
  have forbid (V W : Branch) (h : SameList d A B D e [Z,V,W]) : False := by
    have eqn := (recover Z V W (to_three h)).2
    have mem : Z ∈ bag A B D := by rw [eqn]; simp [bag]
    have choice : Z = A ∨ Z = B ∨ Z = D := by simpa [bag,or_assoc] using mem
    rcases choice with ha | hb | hd
    · exact a (ha ▸ hz)
    · exact b (hb ▸ hz)
    · exact c (hd ▸ hz)
  rcases xs with _ | ⟨U,rest⟩
  · exact (forbid Z Z (prepend_zero hz (prepend_zero hz (prepend_zero hz H)))).elim
  rcases rest with _ | ⟨V,rest⟩
  · exact (forbid Z U (prepend_zero hz (prepend_zero hz H))).elim
  rcases rest with _ | ⟨W,rest⟩
  · exact (forbid U V (prepend_zero hz H)).elim
  rcases rest with _ | ⟨I,rest⟩
  · obtain ⟨he,ho⟩ := recover U V W (to_three H)
    exact ⟨he,U,V,W,rfl,ho⟩
  · simp only [List.length_cons] at hl
    omega

theorem region_at_most_three {A B D : Branch} {d e : ℝ} {xs : List Branch}
    (hr : Region A B D) (hl : xs.length ≤ 3) (H : SameList d A B D e xs) :
    d = e ∧ ∃ U V W, xs = [U,V,W] ∧ bag A B D = bag U V W :=
  list_identifiable_of_three hr.1 hr.2.1 hr.2.2.1
    (fun _ _ _ hs => region_identifiable hr hs) hl H

theorem nominal_at_most_three {d e : ℝ} {xs : List Branch} (hl : xs.length ≤ 3)
    (H : SameList d nominalA nominalB nominalD e xs) :
    d = e ∧ ∃ U V W, xs = [U,V,W] ∧ bag nominalA nominalB nominalD = bag U V W :=
  region_at_most_three nominal_region hl H

private theorem continuous_val {S : Type*} [TopologicalSpace S] {A : S → Branch}
    (a : Continuous (fun x => (A x).a)) (h : Continuous (fun x => (A x).h)) (z : ℝ) :
    Continuous (fun x => (A x).val z) := by
  unfold Branch.val Branch.e Branch.w Branch.v
  fun_prop

/-- Openness also holds for any continuously parameterized family, including
families constrained to the exact cancellation locus. -/
theorem isOpen_region {S : Type*} [TopologicalSpace S] (A B D : S → Branch)
    (a₁ : Continuous (fun x => (A x).a)) (h₁ : Continuous (fun x => (A x).h))
    (b₁ : Continuous (fun x => (A x).b)) (a₂ : Continuous (fun x => (B x).a))
    (h₂ : Continuous (fun x => (B x).h)) (b₂ : Continuous (fun x => (B x).b))
    (a₃ : Continuous (fun x => (D x).a)) (h₃ : Continuous (fun x => (D x).h))
    (b₃ : Continuous (fun x => (D x).b)) :
    IsOpen {x | Region (A x) (B x) (D x)} := by
  have crossOpen (F : S → Branch) (a : Continuous (fun x => (F x).a))
      (h : Continuous (fun x => (F x).h)) (l u : ℝ) :
      IsOpen {x | Cross (F x) l u} :=
    isOpen_lt ((continuous_val a h l).mul (continuous_val a h u)) continuous_const
  exact (isOpen_ne_fun b₁ continuous_const).inter
    ((isOpen_ne_fun b₂ continuous_const).inter ((isOpen_ne_fun b₃ continuous_const).inter
    ((crossOpen A a₁ h₁ _ _).inter ((crossOpen B a₂ h₂ _ _).inter
    ((crossOpen D a₃ h₃ _ _).inter ((crossOpen A a₁ h₁ _ _).inter (crossOpen B a₂ h₂ _ _)))))))

end
end ChemProofs.CPERecovery
