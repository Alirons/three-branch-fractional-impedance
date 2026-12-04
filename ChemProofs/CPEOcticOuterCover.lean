module

public import ChemProofs.CPEOcticPhysicalExpression
public import ChemProofs.CPEIntervalRectangle

/-! Sound leaves for excluding zeros outside the continuation strip. Each
    surviving rectangle must fit inside the strip, including both edges. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open Octic.Observation
noncomputable section

def wideC : Span := ⟨4700000000000000,6000000000000000⟩
def wideE : Span := ⟨-20000000000000,20000000000000⟩
def guideBase : ℤ := 9100000000000000
def guideSlope : ℤ := -9000000000000000
def wideGuide (c : ℝ) := coord guideBase+coord guideSlope*c
def guideSpan (s : Span) := (exactSpan guideBase).add ((exactSpan guideSlope).mul s)
def WideStrip (c x : ℝ) := wideC.Holds c ∧ wideE.Holds (x-wideGuide c)
def rectInStrip (r : Rect) := r.cs.subsetOf wideC && (r.xs.sub (guideSpan r.cs)).subsetOf wideE

theorem in_wideStrip {r : Rect} {c x : ℝ} (h : r.Holds c x) (ok : rectInStrip r=true) : WideStrip c x := by
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_span_subset h.1 hc,of_span_subset
    (Span.contains_sub h.2 (Span.contains_add (exact_mem _) (Span.contains_mul (exact_mem _) h.1))) he⟩

def valueJet (r : Rect) := atJet (constantJet r.cs) (constantJet r.xs)
def derivativeC (r : Rect) := atJet (variableJet r.cs) (constantJet r.xs)
def derivativeX (r : Rect) := atJet (constantJet r.cs) (variableJet r.xs)
def centerJet (r : Rect) := atJet (fixedJet r.cs.mid) (fixedJet r.xs.mid)

theorem value_bound {r : Rect} {c x : ℝ} (h : r.Holds c x) (q : Quantity) :
    (valueJet r q).Bounds (fun _ => atReal c x q) 0 :=
  analytic_enclosure (constant_bound h.1 0) (constant_bound h.2 0) q

theorem c_bound {r : Rect} {c x : ℝ} (h : r.Holds c x) (q : Quantity) :
    (derivativeC r q).Bounds (fun z => atReal z x q) c :=
  analytic_enclosure (variable_bound h.1) (constant_bound h.2 _) q

theorem x_bound {r : Rect} {c x : ℝ} (h : r.Holds c x) (q : Quantity) :
    (derivativeX r q).Bounds (fun z => atReal c z q) x :=
  analytic_enclosure (constant_bound h.1 _) (variable_bound h.2) q

def centeredValue (r : Rect) (q : Quantity) :=
  rectTransport r (centerJet r q).val (derivativeC r q).slope (derivativeX r q).slope

def centeredGood (r : Rect) (q : Quantity) :=
  (centerJet r q).good && (derivativeC r q).good && (derivativeX r q).good

theorem centered_mem {r : Rect} {c x : ℝ} {q : Quantity} (h : r.Holds c x) (ok : centeredGood r q=true) :
    (centeredValue r q).Holds (atReal c x q) := by
  obtain ⟨ab,dx⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨base,dc⟩ := Bool.and_eq_true_iff.mp ab
  apply rectTransport_sound (f := fun s t => atReal s t q) _ _ _ h
  · have mid := analytic_enclosure (fixed_bound r.cs.mid 0) (fixed_bound r.xs.mid 0) q
    exact (mid base).1
  · exact fun s t ht => (regular_bounds (c_bound ht q) dc).2
  · exact fun s t ht => (regular_bounds (x_bound ht q) dx).2

def tooSmall (j : Jet) (k : ℤ) := j.good && decide (j.val.hi ≤ k)
def failedValue (r : Rect) :=
  let stack := run Jet.ops program [constantJet r.xs,constantJet r.cs]
  let f := lookupJet stack
  tooSmall (f .j) 100000000000000 ||
    (necessary.any fun q => tooSmall (f q) 0) ||
    ((f .residual).good && (f .residual).val.apart)
def failedTaylor (r : Rect) := centeredGood r .residual && (centeredValue r .residual).apart
def acceptOuter (r : Rect) :=
  decide (r.cs.hi ≤ r.xs.lo) || rectInStrip r || failedValue r || failedTaylor r

private theorem tooSmall_sound {j : Jet} {f : ℝ → ℝ} {t : ℝ} {k : ℤ} (h : j.Bounds f t)
    (test : tooSmall j k=true) : f t≤coord k := by
  obtain ⟨ok,b⟩ := Bool.and_eq_true_iff.mp test
  apply (inSegment.mp (h ok).1).2.trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true b) scale_pos.le

private theorem value_excludes {r : Rect} {c x : ℝ} (b : r.Holds c x) (values : PhysicalValues c x (atReal c x))
    (fail : failedValue r=true) : False := by
  rcases Bool.or_eq_true_iff.mp fail with h|h
  · rcases Bool.or_eq_true_iff.mp h with j|guardFail
    · have lo := tooSmall_sound (value_bound b .j) j
      have eqn : coord 100000000000000=(1:ℝ)/100 := by norm_num [coord,scale,grid]
      exact values.j.not_ge (eqn ▸ lo)
    · obtain ⟨q,hq,failed⟩ := List.any_eq_true.mp guardFail
      have missed := tooSmall_sound (value_bound b q) failed
      have ceiling : coord 0=0 := by simp [coord]
      exact (values.guards q hq).not_ge (ceiling ▸ missed)
  · obtain ⟨ok,apart⟩ := Bool.and_eq_true_iff.mp h
    exact Span.nonzero ((value_bound b .residual ok).1) apart values.zero

theorem outer_leaf (r : Rect) (test : acceptOuter r=true) (c x : ℝ) (b : r.Holds c x)
    (domain : PencilDomain c x) (zero : Pencil.residual c x=0) : WideStrip c x := by
  rcases Bool.or_eq_true_iff.mp test with pre|taylor
  · rcases Bool.or_eq_true_iff.mp pre with pre|numeric
    · rcases Bool.or_eq_true_iff.mp pre with wrong|inside
      · have mid : (r.cs.hi:ℝ)≤r.xs.lo := by exact_mod_cast of_decide_eq_true wrong
        have opp : c≤x := (le_of_mul_le_mul_right ((b.1.2.trans mid).trans b.2.1) scale_pos)
        exact ((Own.physical_box domain zero).order.not_ge opp).elim
      · exact in_wideStrip b inside
    · exact (value_excludes b (physical_values domain zero) numeric).elim
  · obtain ⟨ok,apart⟩ := Bool.and_eq_true_iff.mp taylor
    exact (Span.nonzero (centered_mem b ok) apart (physical_values domain zero).zero).elim

def physicalRect : Rect := ⟨⟨1666666666666666,9000000000000000⟩,⟨1666666666666666,5000000000000000⟩⟩

theorem outer_of_cover {depth : ℕ} (cert : rectCover acceptOuter depth physicalRect=true)
    {c x : ℝ} (domain : PencilDomain c x) (zero : Pencil.residual c x=0) : WideStrip c x := by
  have box := Own.physical_box domain zero
  have inside : physicalRect.Holds c x := by
    constructor <;> apply inSegment.mpr <;> constructor <;>
      norm_num [physicalRect,coord,scale,grid] <;> linarith [box.xLo,box.xHi,box.cHi,box.order]
  exact rectCover_sound (Q := fun a b => PencilDomain a b → Pencil.residual a b=0 → WideStrip a b)
    outer_leaf cert inside domain zero

end
end ChemProofs.CPERecovery.Cert
