module

public import ChemProofs.CPEAffineAxes
public import ChemProofs.CPEIntervalCover
public import ChemProofs.CPEOcticOuterCover

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open Octic.Observation
noncomputable section

structure TestedSpan where
  val : Span
  good : Bool

def naturalProbe (r : Rect) (q : Quantity) : TestedSpan :=
  let j := valueJet r q
  ⟨j.val,j.good⟩

def affineProbe (r : Rect) (q : Quantity) : TestedSpan :=
  let j := evaluate Affine.ops (firstAxis r.cs) (secondAxis r.xs) q
  ⟨j.val,j.good⟩

theorem affine_value {r : Rect} {c x : ℝ} (h : r.Holds c x) (q : Quantity)
    (ok : (affineProbe r q).good=true) : (affineProbe r q).val.Holds (atReal c x q) := by
  obtain ⟨u,hu,cf⟩ := affine_coordinate h.1
  obtain ⟨v,hv,xf⟩ := affine_coordinate h.2
  have cc := first_axis h.1 hu hv cf
  have xx := second_axis h.2 hu hv xf
  have val := evaluate_related (Affine.respects hu hv) (fun _ => cc) (fun _ => xx) q
  exact (val ok).range

def reasonQuantity : ℕ → Quantity
  | 5 => .mn | 6 => .mBound | 7 => .reciprocal | 8 => .xg | 9 => .pq
  | 10 => .coeff | 11 => .yBar | 12 => .yc | _ => .cxGap

def scalarReason (s : Quantity → TestedSpan) (tag : ℕ) : Bool :=
  if tag=3 then (s .j).good && decide ((s .j).val.hi ≤ 100000000000000)
  else if tag=4 then (s .residual).good && (s .residual).val.apart
  else
    let b := s (reasonQuantity tag)
    b.good && decide (b.val.hi ≤ 0)

private theorem reason_mem (tag : ℕ) : reasonQuantity tag ∈ necessary := by
  unfold reasonQuantity
  split <;> decide

private theorem scalar_exclusion {c x : ℝ} (D : PhysicalValues c x (atReal c x))
    {s : Quantity → TestedSpan} (encl : ∀ q, (s q).good=true → (s q).val.Holds (atReal c x q))
    {tag : ℕ} (ok : scalarReason s tag=true) : False := by
  unfold scalarReason at ok
  split at ok
  · obtain ⟨good,checked⟩ := Bool.and_eq_true_iff.mp ok
    have v := (inSegment.mp (encl .j good)).2
    have num : coord 100000000000000=(1:ℝ)/100 := by norm_num [coord,scale,grid]
    have ub : coord (s .j).val.hi ≤ coord 100000000000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true checked) scale_pos.le
    exact D.j.not_ge (num ▸ v.trans ub)
  · split at ok
    · obtain ⟨good,apart⟩ := Bool.and_eq_true_iff.mp ok
      exact Span.nonzero (encl .residual good) apart D.zero
    · obtain ⟨good,checked⟩ := Bool.and_eq_true_iff.mp ok
      have v := (inSegment.mp (encl (reasonQuantity tag) good)).2
      have ub : coord (s (reasonQuantity tag)).val.hi ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast of_decide_eq_true checked) scale_pos.le
      exact (D.guards _ (reason_mem tag)).not_ge (v.trans ub)

def affineOuterLeaf (r : Rect) (tag : ℕ) :=
  if tag=1 then decide (r.cs.hi ≤ r.xs.lo)
  else if tag=2 then rectInStrip r
  else scalarReason (naturalProbe r) tag || scalarReason (affineProbe r) tag

theorem affine_outer_leaf (r : Rect) (tag : ℕ) (ok : affineOuterLeaf r tag=true) (c x : ℝ)
    (h : r.Holds c x) (domain : PencilDomain c x) (zero : Pencil.residual c x=0) : WideStrip c x := by
  unfold affineOuterLeaf at ok
  split at ok
  · have cross : (r.cs.hi:ℝ)≤r.xs.lo := by exact_mod_cast of_decide_eq_true ok
    have opp := le_of_mul_le_mul_right ((h.1.2.trans cross).trans h.2.1) scale_pos
    exact ((Own.physical_box domain zero).order.not_ge opp).elim
  · split at ok
    · exact in_wideStrip h ok
    · have p := physical_values domain zero
      rcases Bool.or_eq_true_iff.mp ok with direct|affine
      · exact (scalar_exclusion p (fun q good => (value_bound h q good).1) direct).elim
      · exact (scalar_exclusion p (affine_value h) affine).elim

theorem global_strip_of_pieces {levels depth : ℕ} {codes : ℕ → ℕ}
    (cert : ∀ i < 2^levels, (checkTree affineOuterLeaf depth (piece levels i physicalRect) (codes i)).1=true)
    {c x : ℝ} (domain : PencilDomain c x) (zero : Pencil.residual c x=0) : WideStrip c x := by
  have b := Own.physical_box domain zero
  have inside : physicalRect.Holds c x := by
    constructor <;> apply inSegment.mpr <;> constructor <;>
      norm_num [physicalRect,coord,scale,grid] <;> linarith [b.xLo,b.xHi,b.cHi,b.order]
  obtain ⟨i,hi,box⟩ := in_piece levels inside
  exact checked_tree (Q := fun a z => PencilDomain a z → Pencil.residual a z=0 → WideStrip a z)
    affine_outer_leaf (cert i hi) box domain zero

end
end ChemProofs.CPERecovery.Cert
