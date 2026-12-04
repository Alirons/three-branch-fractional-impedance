module

public import ChemProofs.CPEIntervalTransport
public import ChemProofs.CPEOcticStable
public import ChemProofs.CPEOwnExponents

/-! Half-order section and the diagonal equation at the left endpoint.
    On the diagonal the regular expression is essential: the original quotient
    for K has zero denominator. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
noncomputable section

def fits (j : Jet) (l r : ℤ) := j.good && decide (l<j.val.lo ∧ j.val.hi<r)

theorem fits_sound {j : Jet} {f : ℝ → ℝ} {t : ℝ} {l r : ℤ}
    (b : j.Bounds f t) (h : fits j l r=true) : f t ∈ Set.Ioo (coord l) (coord r) := by
  obtain ⟨ok,bb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ll,uu⟩ := of_decide_eq_true bb
  have cast {i k : ℤ} (lt : i<k) : coord i<coord k :=
    div_lt_div_of_pos_right (by exact_mod_cast lt) scale_pos
  have val := inSegment.mp (b ok).1
  exact ⟨(cast ll).trans_le val.1,val.2.trans_lt (cast uu)⟩

def halfXs : Span := ⟨4596853400000000,4596853600000000⟩
def halfJet := atJet (fixedJet half) (constantJet halfXs)
def halfCheck :=
  (narrowGuards.all fun q => positiveJet (halfJet q)) &&
  fits (halfJet .g) 3064490000000000 3064520000000000 &&
  fits (halfJet .n) 4631200000000000 4631220000000000 &&
  fits (halfJet .shiftA) 9846130000000000 9846150000000000 &&
  fits (halfJet .shiftV) 8198070000000000 8198130000000000

def HalfSection : Prop :=
    ∃ x ∈ Set.Ioo Octic.left Octic.right, Pencil.residual (1/2) x=0 ∧
      ∃ β s h₁ h₂ : ℝ, β=Pencil.g (1/2) x ∧ s=Pencil.n (1/2) x ∧
        Octic.Observation.Own.Conductances (1/2) β h₁ h₂ ∧
        β ∈ Set.Ioo (306449/1000000:ℝ) (306452/1000000) ∧
        s ∈ Set.Ioo (463120/1000000:ℝ) (463122/1000000) ∧
        h₁ ∈ Set.Ioo (984613/1000000:ℝ) (984615/1000000) ∧
        h₂ ∈ Set.Ioo (819807/1000000:ℝ) (819813/1000000)

theorem half_section_of_check (check : halfCheck=true) : HalfSection := by
  obtain ⟨x,hx,zero⟩ := Octic.root_exists
  have l : Octic.left<x := lt_of_le_of_ne hx.1 (by rintro rfl; exact Octic.end_signs.1.ne zero)
  have u : x<Octic.right := lt_of_le_of_ne hx.2 (by rintro rfl; exact Octic.end_signs.2.ne' zero)
  have hxs : halfXs.Holds x := by
    apply inSegment.mpr
    convert hx using 1 <;> norm_num [halfXs,coord,scale,grid,Octic.left,Octic.right]
  have halfc : coord half=1/2 := by norm_num [coord,half,scale,grid]
  have enc (q : Quantity) : (halfJet q).Bounds (fun _ => atReal (1/2) x q) 0 := by
    rw [← halfc]
    exact analytic_enclosure (fixed_bound half 0) (constant_bound hxs 0) q
  simp only [halfCheck,Bool.and_eq_true_iff,List.all_eq_true] at check
  obtain ⟨⟨⟨⟨guard,bg⟩,bn⟩,ba⟩,bv⟩ := check
  have f := equations (1/2) x
  obtain ⟨domain,m⟩ := matches_of_guards f (fun q hq => positive_jet (enc q) (guard q hq))
  have cond := (Octic.Observation.Own.conductances_of_pencil domain zero).1
  rw [m.n,m.t,m.p,m.g,m.m,m.q,← f.aE,← f.vE] at cond
  refine ⟨x,⟨l,u⟩,zero,_,_,_,_,m.g.symm,m.n.symm,cond,?_,?_,?_,?_⟩
  · convert fits_sound (enc .g) bg using 1 <;> norm_num [coord,scale,grid]
  · convert fits_sound (enc .n) bn using 1 <;> norm_num [coord,scale,grid]
  · convert fits_sound (enc .shiftA) ba using 1 <;> norm_num [coord,scale,grid]
  · convert fits_sound (enc .shiftV) bv using 1 <;> norm_num [coord,scale,grid]

def leftSpan : Span := ⟨4789187358600000,4789187358800000⟩
def diagonalJet (s : Span) := atJet (variableJet s) (variableJet s)
def onDiagonal (c : ℝ) := atReal c c .residual
def diagonalPoint (n : ℤ) := atJet (fixedJet n) (fixedJet n) .residual
def leftCheckAt (s : Span) :=
  (diagonalJet s .residual).good && decide (0<(diagonalJet s .residual).slope.lo) &&
  (diagonalPoint s.lo).good && decide ((diagonalPoint s.lo).val.hi<0) &&
  positiveJet (diagonalPoint s.hi) &&
  fits (diagonalJet s .g) 2903600000000000 2903800000000000 &&
  fits (diagonalJet s .y) 6878500000000000 6878700000000000
def leftCheck := leftCheckAt leftSpan

def LeftSectionAt (s : Span) : Prop :=
    (∃! c, c ∈ Set.Ioo (coord s.lo) (coord s.hi) ∧ onDiagonal c=0) ∧
    ∀ c ∈ Set.Icc (coord s.lo) (coord s.hi),
      atReal c c .g ∈ Set.Ioo (29036/100000:ℝ) (29038/100000) ∧
      atReal c c .y ∈ Set.Ioo (68785/100000:ℝ) (68787/100000)

def LeftSection := LeftSectionAt leftSpan

private theorem isolate_section {a b : ℝ} {f : ℝ → ℝ} (ab : a≤b) (lo : f a<0) (hi : 0<f b)
    (grad : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ f z ∧ 0<deriv f z) :
    ∃! z, z ∈ Set.Ioo a b ∧ f z=0 := by
  have cont : ContinuousOn f (Set.Icc a b) := fun z hz => (grad z hz).1.continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Icc a b) cont (fun z hz => (grad z (interior_subset hz)).2)
  obtain ⟨c,hc,zero⟩ := intermediate_value_Icc ab cont (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo.le,hi.le⟩)
  have openL : a<c := lt_of_le_of_ne hc.1 (by rintro rfl; exact lo.ne zero)
  have openR : c<b := lt_of_le_of_ne hc.2 (by rintro rfl; exact hi.ne' zero)
  exact ⟨c,⟨⟨openL,openR⟩,zero⟩,fun z hz => mono.injOn ⟨hz.1.1.le,hz.1.2.le⟩ hc (hz.2.trans zero.symm)⟩

attribute [local irreducible] evaluate

private theorem diagonal_fixed (n : ℤ) : (diagonalPoint n).Bounds (fun _ => onDiagonal (coord n)) 0 := by
  unfold diagonalPoint onDiagonal
  exact analytic_enclosure (fixed_bound n 0) (fixed_bound n 0) .residual

private theorem diagonal_run {s : Span} {z : ℝ} (hz : z ∈ Set.Icc (coord s.lo) (coord s.hi)) (q : Quantity) :
    (diagonalJet s q).Bounds (fun t => atReal t t q) z := by
  unfold diagonalJet
  have zbound := variable_bound ((inSegment (s := s)).mpr hz)
  exact analytic_enclosure zbound zbound q

private theorem diagonal_section {s : Span} (ab : coord s.lo≤coord s.hi)
    (check : leftCheckAt s=true) : LeftSectionAt s := by
  simp only [leftCheckAt,Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨ok,slopePos⟩,loOk⟩,loSign⟩,hiSign⟩,gBounds⟩,yBounds⟩ := check
  have lo : onDiagonal (coord s.lo)<0 := negative (diagonal_fixed s.lo loOk).1 loSign
  have hi : 0<onDiagonal (coord s.hi) :=
    positive_jet (f := fun _ => onDiagonal (coord s.hi)) (t := 0) (diagonal_fixed s.hi) hiSign
  constructor
  · apply isolate_section ab lo hi
    intro z hz
    obtain ⟨_,d,db⟩ := regular_bounds (diagonal_run (s := s) hz .residual) ok
    exact ⟨d,Span.positive db slopePos⟩
  · intro z hz
    constructor
    · convert fits_sound (diagonal_run (s := s) hz .g) gBounds using 1 <;> norm_num [coord,scale,grid]
    · convert fits_sound (diagonal_run (s := s) hz .y) yBounds using 1 <;> norm_num [coord,scale,grid]

theorem left_section_of_check (check : leftCheck=true) : LeftSection :=
  diagonal_section (s := leftSpan) (by norm_num [leftSpan,coord,scale,grid]) check

end
end ChemProofs.CPERecovery.Cert
