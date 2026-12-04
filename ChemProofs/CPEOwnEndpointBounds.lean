module

public import ChemProofs.CPEOwnExponents
public import ChemProofs.CPEIntervalArithmetic

/-! Isolate both coordinates of the algebraic candidate for the right endpoint.
    These bounds use just a cubic sign change and the increasing function S. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Cert
noncomputable section

def endCubic (x : ℝ) := 12*x^3-36*x^2+33*x-8
def endM (x : ℝ) := 2*(2-6*x+3*x^2)/(3*(1-2*x))
def endXLo : ℝ := 37999409513/100000000000
def endXHi : ℝ := 37999409515/100000000000
def endCLo : ℝ := 58833153/100000000
def endCHi : ℝ := 58833156/100000000

theorem endCubic_increases {x y : ℝ} (xy : x<y) (hy : y<1/2) : endCubic x<endCubic y := by
  have a : 0<1/2-x := by linarith
  have b : 0<1/2-y := by linarith
  apply sub_pos.mp
  rw [show endCubic y-endCubic x=(y-x)*(6+18*((1/2-x)+(1/2-y))+
    12*((1/2-x)^2+(1/2-x)*(1/2-y)+(1/2-y)^2)) by unfold endCubic; ring]
  exact mul_pos (sub_pos.mpr xy) (by positivity)

theorem isolated_cubic :
    ∃ x ∈ Set.Ioo endXLo endXHi, endCubic x=0 ∧
      ∀ z : ℝ, z<1/2 → endCubic z=0 → z=x := by
  have hl : endCubic endXLo<0 := by norm_num [endCubic,endXLo]
  have hu : 0<endCubic endXHi := by norm_num [endCubic,endXHi]
  have hab : endXLo≤endXHi := by norm_num [endXLo,endXHi]
  have hcont : Continuous endCubic := by unfold endCubic; fun_prop
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hab hcont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hu.le⟩)
  have openL : endXLo<x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hl.ne hzero)
  have openU : x<endXHi := lt_of_le_of_ne hx.2 (by rintro rfl; exact hu.ne' hzero)
  have below : x<1/2 := openU.trans (by norm_num [endXHi])
  refine ⟨x,⟨openL,openU⟩,hzero,?_⟩
  intro z hz ez
  rcases lt_trichotomy z x with lt|eq|gt
  · exact ((endCubic_increases lt below).ne (ez.trans hzero.symm)).elim
  · exact eq
  · exact ((endCubic_increases gt hz).ne (hzero.trans ez.symm)).elim

private def distance (x c : ℝ) :=
  (2-x)*J x c*(3*(1-2*x))-2*(2-6*x+3*x*x)*(3*c*(1-c))

private def distBox (x c : Span) : Span :=
  let one := Span.point 1
  let two := Span.point 2
  let three := Span.point 3
  let start := ((three.mul (x.add c)).sub two).sub (x.mul x)
  let j := (start.sub (x.mul c)).sub (c.mul c)
  let e := (one.sub (two.mul x))
  let v := ((two.sub ((Span.point 6).mul x)).add ((three.mul x).mul x))
  (((two.sub x).mul j).mul (three.mul e)).sub ((two.mul v).mul ((three.mul c).mul (one.sub c)))

private theorem dist_holds {a b : Span} {x c : ℝ} (hx : a.Holds x) (hc : b.Holds c) :
    (distBox a b).Holds (distance x c) := by
  have one : (Span.point 1).Holds (1:ℝ) := by simpa using Span.atPoint 1
  have two : (Span.point 2).Holds (2:ℝ) := by simpa using Span.atPoint 2
  have three : (Span.point 3).Holds (3:ℝ) := by simpa using Span.atPoint 3
  have six : (Span.point 6).Holds (6:ℝ) := by simpa using Span.atPoint 6
  have j := Span.contains_sub (Span.contains_sub (Span.contains_sub (Span.contains_sub
    (Span.contains_mul three (Span.contains_add hx hc)) two) (Span.contains_mul hx hx))
    (Span.contains_mul hx hc)) (Span.contains_mul hc hc)
  have e := Span.contains_sub one (Span.contains_mul two hx)
  have v := Span.contains_add (Span.contains_sub two (Span.contains_mul six hx))
    (Span.contains_mul (Span.contains_mul three hx) hx)
  simpa only [distBox,distance,J,pow_two] using Span.contains_sub
    (Span.contains_mul (Span.contains_mul (Span.contains_sub two hx) j) (Span.contains_mul three e))
    (Span.contains_mul (Span.contains_mul two v) (Span.contains_mul (Span.contains_mul three hc) (Span.contains_sub one hc)))

private def xs : Span := ⟨3799940951300000,3799940951500000⟩
private def ca : Span := ⟨5883315300000000,5883315300000000⟩
private def cb : Span := ⟨5883315600000000,5883315600000000⟩

private theorem endpoint_signs {x : ℝ} (hx : x ∈ Set.Ioo endXLo endXHi) :
    S x endCLo < endM x ∧ endM x < S x endCHi := by
  have hxs : xs.Holds x := by
    obtain ⟨l,r⟩ := hx
    norm_num [endXLo,endXHi] at l r
    constructor <;> norm_num [xs,scale,grid] <;> linarith
  have hl : ca.Holds endCLo := by norm_num [ca,Span.Holds,endCLo,scale,grid]
  have hr : cb.Holds endCHi := by norm_num [cb,Span.Holds,endCHi,scale,grid]
  have neg : distance x endCLo<0 := by
    have u := (dist_holds hxs hl).2
    have k : (distBox xs ca).hi<0 := by decide +kernel
    have s := u.trans_lt (show ((distBox xs ca).hi:ℝ)<0 by exact_mod_cast k)
    exact neg_of_mul_neg_left s scale_pos.le
  have pos := Span.positive (dist_holds hxs hr) (by decide +kernel)
  have dx : 0<3*(1-2*x) := by have u := hx.2; norm_num [endXHi] at u; linarith
  have da : 0<3*endCLo*(1-endCLo) := by norm_num [endCLo]
  have db : 0<3*endCHi*(1-endCHi) := by norm_num [endCHi]
  unfold S endM
  constructor
  · apply (div_lt_div_iff₀ da dx).mpr
    unfold distance at neg
    simpa only [pow_two,mul_assoc] using sub_neg.mp neg
  · apply (div_lt_div_iff₀ dx db).mpr
    unfold distance at pos
    simpa only [pow_two,mul_assoc] using sub_pos.mp pos

theorem isolated_right_pair :
    ∃ x ∈ Set.Ioo endXLo endXHi, endCubic x=0 ∧
      (∀ z : ℝ, z<1/2 → endCubic z=0 → z=x) ∧
      ∃ c ∈ Set.Ioo endCLo endCHi, S x c=endM x ∧
        ∀ d ∈ Set.Ioo (0:ℝ) 1, S x d=endM x → d=c := by
  obtain ⟨x,hx,zero,only⟩ := isolated_cubic
  have sides := endpoint_signs hx
  have ab : endCLo≤endCHi := by norm_num [endCLo,endCHi]
  have inside (d : ℝ) (hd : d ∈ Set.Icc endCLo endCHi) : d ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num [endCLo]) hd.1,lt_of_le_of_lt hd.2 (by norm_num [endCHi])⟩
  have cx : 0<x ∧ x<1 := ⟨(by norm_num [endXLo] : (0:ℝ)<endXLo).trans hx.1,
    hx.2.trans (by norm_num [endXHi])⟩
  have cont : ContinuousOn (S x) (Set.Icc endCLo endCHi) := by
    unfold S J
    fun_prop (disch := intro d hd; exact (mul_pos (mul_pos (by norm_num) (inside d hd).1) (sub_pos.mpr (inside d hd).2)).ne')
  obtain ⟨c,hc,eqn⟩ := intermediate_value_Icc ab cont ⟨sides.1.le,sides.2.le⟩
  have l : endCLo<c := lt_of_le_of_ne hc.1 (by rintro rfl; exact sides.1.ne eqn)
  have r : c<endCHi := lt_of_le_of_ne hc.2 (by rintro rfl; exact sides.2.ne' eqn)
  refine ⟨x,hx,zero,only,c,⟨l,r⟩,eqn,?_⟩
  intro d hd dd
  rcases lt_trichotomy d c with h|h|h
  · exact ((s_increases cx hd (inside c hc) h).ne (dd.trans eqn.symm)).elim
  · exact h
  · exact ((s_increases cx (inside c hc) hd h).ne (eqn.trans dd.symm)).elim

end
end ChemProofs.CPERecovery.Octic.Observation.Own
