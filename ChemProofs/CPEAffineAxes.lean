module

public import ChemProofs.CPEAffineModel

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
noncomputable section

def spanCenter (s : Span) := ((exactSpan s.lo).add (exactSpan s.hi)).div (.point 2)
def spanRadius (s : Span) := ((exactSpan s.hi).sub (exactSpan s.lo)).div (.point 2)
def realCenter (s : Span) := (coord s.lo+coord s.hi)/2
def realRadius (s : Span) := (coord s.hi-coord s.lo)/2

theorem center_enclosed (s : Span) : (spanCenter s).Holds (realCenter s) :=
  Span.contains_div (Span.contains_add (exact_mem _) (exact_mem _))
    (by simpa using Span.atPoint 2) (by decide)

theorem radius_enclosed (s : Span) : (spanRadius s).Holds (realRadius s) :=
  Span.contains_div (Span.contains_sub (exact_mem _) (exact_mem _))
    (by simpa using Span.atPoint 2) (by decide)

theorem unit_iff {u : ℝ} : unitSpan.Holds u ↔ -1≤u ∧ u≤1 := by
  rw [inSegment]
  change coord (-grid)≤u ∧ u≤coord grid ↔ _
  norm_num [coord,scale,grid]

theorem affine_coordinate {s : Span} {x : ℝ} (h : s.Holds x) :
    ∃ u, unitSpan.Holds u ∧ x=realCenter s+realRadius s*u := by
  obtain ⟨l,r⟩ := inSegment.mp h
  by_cases wide : coord s.lo<coord s.hi
  · have pos : 0<realRadius s := div_pos (sub_pos.mpr wide) (by norm_num)
    refine ⟨(x-realCenter s)/realRadius s,unit_iff.mpr ⟨(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩,?_⟩
    · dsimp [realRadius,realCenter]; linarith
    · dsimp [realRadius,realCenter]; linarith
    · field_simp [pos.ne'] <;> ring
  · refine ⟨0,unit_iff.mpr (by norm_num),?_⟩
    simp only [mul_zero,add_zero,realCenter]
    linarith

def firstAxis (s : Span) := Affine.make (spanCenter s) (spanRadius s) (.point 0) (.point 0) s true
def secondAxis (s : Span) := Affine.make (spanCenter s) (.point 0) (spanRadius s) (.point 0) s true

theorem first_axis {s : Span} {c u v : ℝ} (hc : s.Holds c) (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (h : c=realCenter s+realRadius s*u) : (firstAxis s).Represents u v c := by
  have z : (Span.point 0).Holds (0:ℝ) := by simpa using Span.atPoint 0
  exact Affine.make_rep hu hv (center_enclosed s) (radius_enclosed s) z z hc (by simpa using h)

theorem second_axis {s : Span} {e u v : ℝ} (he : s.Holds e) (hu : unitSpan.Holds u) (hv : unitSpan.Holds v)
    (h : e=realCenter s+realRadius s*v) : (secondAxis s).Represents u v e := by
  have z : (Span.point 0).Holds (0:ℝ) := by simpa using Span.atPoint 0
  exact Affine.make_rep hu hv (center_enclosed s) z (radius_enclosed s) z he (by simpa using h)

end
end ChemProofs.CPERecovery.Cert
