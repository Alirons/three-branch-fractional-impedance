module

public import ChemProofs.CPEOcticStripChecks

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision Octic.Observation
noncomputable section

/-- A finite cover by checked leaves. Subtrees may be certified independently. -/
inductive Covered (accept : Rect → ℕ → Bool) : Rect → Prop
  | tree {r : Rect} {depth code : ℕ} (ok : (checkTree accept depth r code).1=true) : Covered accept r
  | split {r : Rect} (left : Covered accept r.children.1) (right : Covered accept r.children.2) : Covered accept r

theorem Covered.sound {accept : Rect → ℕ → Bool} {r : Rect} {Q : ℝ → ℝ → Prop}
    (checked : Covered accept r) (leaf : ∀ r i, accept r i=true → ∀ c x, r.Holds c x → Q c x)
    {c x : ℝ} (box : r.Holds c x) : Q c x := by
  induction checked with
  | tree ok => exact checked_tree leaf ok box
  | split left right h₁ h₂ => exact (holds_child box).elim h₁ h₂

def stripLeaf (r : Rect) (_ : ℕ) := stripCheck r
def lowerLeaf (r : Rect) (_ : ℕ) := edgeCheck true r
def upperLeaf (r : Rect) (_ : ℕ) := edgeCheck false r

theorem physical_inside_cover {c x : ℝ} (d : PencilDomain c x) (zero : Pencil.residual c x=0) :
    physicalRect.Holds c x := by
  have b := Own.physical_box d zero
  constructor <;> apply inSegment.mpr <;> constructor <;>
    norm_num [physicalRect,coord,scale,grid] <;> linarith [b.xLo,b.xHi,b.cHi,b.order]

theorem physical_in_strip {c x : ℝ} (cover : Covered affineOuterLeaf physicalRect)
    (d : PencilDomain c x) (zero : Pencil.residual c x=0) : WideStrip c x :=
  cover.sound (Q := fun u v => PencilDomain u v → Pencil.residual u v=0 → WideStrip u v)
    affine_outer_leaf (physical_inside_cover d zero) d zero

theorem strip_properties (cover : Covered stripLeaf stripRect) {c e : ℝ} (box : stripRect.Holds c e) :
    StripFacts c e := cover.sound (fun _ _ ok _ _ h => strip_leaf ok h) box

theorem edge_properties {lower : Bool} {k : ℤ}
    (cover : Covered (fun r _ => edgeCheck lower r) (edgeRect k)) {c : ℝ} (hc : wideC.Holds c) :
    if lower then continuation .residual c (coord k)<0 else 0<continuation .residual c (coord k) := by
  apply cover.sound (Q := fun u v => if lower then continuation .residual u v<0 else 0<continuation .residual u v)
    _ (show (edgeRect k).Holds c (coord k) from ⟨hc,exact_mem k⟩)
  intro r tag ok s t box
  exact edge_leaf lower ok box

end
end ChemProofs.CPERecovery.Cert
