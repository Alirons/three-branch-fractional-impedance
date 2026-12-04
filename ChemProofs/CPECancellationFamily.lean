module

public import ChemProofs.CPERecoveryRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! An explicit six-parameter family on which a shared simple pole disappears
from the total impedance and the full three-branch realization remains unique. -/

@[expose] public section

namespace ChemProofs.CPERecovery

noncomputable section

namespace Branch

def cofactor (A : Branch) (r x : ℝ) := x^2+(A.e+r)*x+(r^2+A.e*r-A.v)

theorem cofactor_at (A : Branch) (r : ℝ) : A.cofactor r r = A.slope r := by
  unfold cofactor slope
  ring

theorem at_root_factor (A : Branch) {r : ℝ} (hr : A.val r = 0) (x : ℝ) :
    A.val x = (x-r)*A.cofactor r x := by
  unfold val cofactor at *
  linear_combination hr

/-- r D'(r) when the shift places a root at r. -/
def slopeNumer (a r : ℝ) :=
  r^3 + (a*(1-a)/2)*r + 2*((2-a)/3*(a*(1-a)/2))

theorem slope_numer_at (A : Branch) {r : ℝ} (h : A.val r = 0) :
    r*A.slope r = slopeNumer A.a r := by
  unfold slopeNumer slope val w v at *
  linear_combination 2*h

end Branch

/-- The two simple branch poles are real and the third branch is regular.
The displayed alternate fraction has a denominator nonzero at r. -/
def Cancelled (A B D : Branch) (r : ℝ) : Prop :=
  A.val r = 0 ∧ B.val r = 0 ∧ A.slope r ≠ 0 ∧ B.slope r ≠ 0 ∧ D.val r ≠ 0 ∧
  A.cofactor r r * B.cofactor r r ≠ 0 ∧
  ∀ x : ℝ, (A.b*B.val x+B.b*A.val x)*(A.cofactor r x*B.cofactor r x) =
    (A.b*(x+2*r+B.e)+B.b*(x+2*r+A.e))*(A.val x*B.val x)

theorem shared_cancel {A B D : Branch} {r : ℝ} (ha : A.val r = 0) (hb : B.val r = 0)
    (sa : A.slope r ≠ 0) (sb : B.slope r ≠ 0) (hd : D.val r ≠ 0)
    (balance : A.b*B.slope r+B.b*A.slope r = 0) : Cancelled A B D r := by
  refine ⟨ha,hb,sa,sb,hd,by simpa [Branch.cofactor_at] using mul_ne_zero sa sb,?_⟩
  intro x
  have div (I : Branch) : I.cofactor r x = (x-r)*(x+2*r+I.e)+I.slope r := by
    unfold Branch.cofactor Branch.slope
    ring
  have hc : A.b*B.cofactor r x+B.b*A.cofactor r x =
      (x-r)*(A.b*(x+2*r+B.e)+B.b*(x+2*r+A.e)) := by
    rw [div B, div A]
    linear_combination balance
  rw [A.at_root_factor ha x, B.at_root_factor hb x]
  linear_combination (x-r)*(A.cofactor r x*B.cofactor r x)*hc

namespace Family

abbrev OrderParam := {a : ℝ // a ∈ Set.Ioo (0:ℝ) 1}
abbrev Raw := (OrderParam × OrderParam × ℝ) × (ℝ × OrderParam × ℝ)
abbrev r (x : Raw) := x.1.2.2
abbrev a₁ (x : Raw) : ℝ := x.1.1
abbrev a₂ (x : Raw) : ℝ := x.1.2.1
abbrev a₃ (x : Raw) : ℝ := x.2.2.1
abbrev b₁ (x : Raw) := x.2.1
abbrev b₃ (x : Raw) := x.2.2.2

def domain : Set Raw := {x | r x ≠ 0 ∧ Branch.slopeNumer (a₁ x) (r x) ≠ 0}
abbrev Param := {x : Raw // x ∈ domain}

theorem domain_open : IsOpen domain := by
  have hr : Continuous (fun x : Raw => r x) := by fun_prop
  have hs : Continuous (fun x : Raw => Branch.slopeNumer (a₁ x) (r x)) := by
    unfold Branch.slopeNumer
    fun_prop
  exact (isOpen_ne_fun hr continuous_const).inter (isOpen_ne_fun hs continuous_const)

def A (x : Raw) : Branch := ⟨a₁ x, Branch.shiftAt (a₁ x) (r x), b₁ x,
  x.1.1.2.1, x.1.1.2.2⟩

def B (x : Raw) : Branch := ⟨a₂ x, Branch.shiftAt (a₂ x) (r x),
  -(b₁ x)*Branch.slopeNumer (a₂ x) (r x)/Branch.slopeNumer (a₁ x) (r x),
  x.1.2.1.2.1, x.1.2.1.2.2⟩

def D (x : Raw) : Branch := ⟨a₃ x,0,b₃ x,x.2.2.1.2.1,x.2.2.1.2.2⟩

/-- Positive physical parameters, simple shared pole, regular third branch,
and the endpoint tests defining the identifiable region. -/
def Good (x : Param) : Prop :=
  Region (A x.val) (B x.val) (D x.val) ∧
  0 < (A x.val).h ∧ 0 < (B x.val).h ∧ 0 < (A x.val).b ∧ 0 < (B x.val).b ∧
  0 < (D x.val).b ∧ (A x.val).slope (r x.val) ≠ 0 ∧
  (B x.val).slope (r x.val) ≠ 0 ∧ (D x.val).val (r x.val) ≠ 0

theorem good_open : IsOpen {x : Param | Good x} := by
  have nz (x : Param) : r x.val ≠ 0 := x.property.1
  have nz2 (x : Param) : r x.val ^ 2 ≠ 0 := pow_ne_zero 2 (nz x)
  have ns (x : Param) : Branch.slopeNumer (a₁ x.val) (r x.val) ≠ 0 := x.property.2
  have aa : Continuous (fun x : Param => (A x.val).a) := by unfold A; fun_prop
  have ba : Continuous (fun x : Param => (B x.val).a) := by unfold B; fun_prop
  have da : Continuous (fun x : Param => (D x.val).a) := by unfold D; fun_prop
  have ah : Continuous (fun x : Param => (A x.val).h) := by
    unfold A Branch.shiftAt
    fun_prop (disch := first | exact nz _ | exact nz2 _ | exact nz | exact nz2)
  have bh : Continuous (fun x : Param => (B x.val).h) := by
    unfold B Branch.shiftAt
    fun_prop (disch := first | exact nz _ | exact nz2 _ | exact nz | exact nz2)
  have dh : Continuous (fun x : Param => (D x.val).h) := continuous_const
  have ab : Continuous (fun x : Param => (A x.val).b) := by unfold A; fun_prop
  have bb : Continuous (fun x : Param => (B x.val).b) := by
    unfold B Branch.slopeNumer
    fun_prop (disch := first | exact ns _ | exact ns)
  have db : Continuous (fun x : Param => (D x.val).b) := by unfold D; fun_prop
  have cr : Continuous (fun x : Param => r x.val) := by fun_prop
  have sa : Continuous (fun x : Param => (A x.val).slope (r x.val)) := by
    unfold Branch.slope Branch.e Branch.v
    fun_prop
  have sb : Continuous (fun x : Param => (B x.val).slope (r x.val)) := by
    unfold Branch.slope Branch.e Branch.v
    fun_prop
  have vd : Continuous (fun x : Param => (D x.val).val (r x.val)) := by
    unfold Branch.val Branch.e Branch.w Branch.v
    fun_prop
  exact (isOpen_region (fun x : Param => A x.val) (fun x => B x.val) (fun x => D x.val)
    aa ah ab ba bh bb da dh db).inter
    ((isOpen_lt continuous_const ah).inter ((isOpen_lt continuous_const bh).inter
    ((isOpen_lt continuous_const ab).inter ((isOpen_lt continuous_const bb).inter
    ((isOpen_lt continuous_const db).inter ((isOpen_ne_fun sa continuous_const).inter
    ((isOpen_ne_fun sb continuous_const).inter (isOpen_ne_fun vd continuous_const))))))))

def centerRaw : Raw :=
  ((⟨1/2,by constructor <;> norm_num⟩, ⟨5/6,by constructor <;> norm_num⟩, -1/3),
    (15, ⟨1/3,by constructor <;> norm_num⟩, 1))

def center : Param := ⟨centerRaw, by norm_num [domain,centerRaw,r,a₁,Branch.slopeNumer]⟩

theorem center_good : Good center := by
  norm_num [Good,Region,Cross,center,centerRaw,A,B,D,a₁,a₂,a₃,b₁,b₃,r,Branch.shiftAt,
    Branch.slopeNumer,Branch.val,Branch.e,Branch.v,Branch.w,Branch.slope]

/-- All six free coordinates vary within a nonempty open part of the exact
cancellation family. Every point has global uniqueness against all competitors. -/
theorem cancelled_and_identifiable (x : Param) (hx : Good x) :
    Cancelled (A x.val) (B x.val) (D x.val) (r x.val) ∧
    ∀ (d e : ℝ) (U V W : Branch), Same d (A x.val) (B x.val) (D x.val) e U V W →
      d = e ∧ bag (A x.val) (B x.val) (D x.val) = bag U V W := by
  obtain ⟨reg,_,_,_,_,_,sa,sb,vd⟩ := hx
  have hr := x.property.1
  have h₁ : (A x.val).val (r x.val) = 0 := ((A x.val).shift_iff hr).mpr rfl
  have h₂ : (B x.val).val (r x.val) = 0 := ((B x.val).shift_iff hr).mpr rfl
  have u := (A x.val).slope_numer_at h₁
  have v := (B x.val).slope_numer_at h₂
  change r x.val*(A x.val).slope (r x.val) = Branch.slopeNumer (a₁ x.val) (r x.val) at u
  change r x.val*(B x.val).slope (r x.val) = Branch.slopeNumer (a₂ x.val) (r x.val) at v
  have balance : (A x.val).b*(B x.val).slope (r x.val) + (B x.val).b*(A x.val).slope (r x.val) = 0 := by
    have z : (B x.val).b*Branch.slopeNumer (a₁ x.val) (r x.val) =
        -(b₁ x.val)*Branch.slopeNumer (a₂ x.val) (r x.val) :=
      div_mul_cancel₀ _ x.property.2
    have t : r x.val*(b₁ x.val*(B x.val).slope (r x.val)+(B x.val).b*(A x.val).slope (r x.val)) = 0 := by
      linear_combination (b₁ x.val)*v+((B x.val).b)*u+z
    exact (mul_eq_zero.mp t).resolve_left hr
  exact ⟨shared_cancel h₁ h₂ sa sb vd balance, fun _ _ _ _ _ hs => region_identifiable reg hs⟩

end Family
end
end ChemProofs.CPERecovery
