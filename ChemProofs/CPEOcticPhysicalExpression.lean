module

public import ChemProofs.CPEOcticStable
public import ChemProofs.CPEOcticPhysicalBox

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open Octic.Observation
noncomputable section

def necessary : List Quantity := [.cxGap,.mn,.mBound,.reciprocal,.xg,.pq,.coeff,.yBar,.yc]

structure PhysicalValues (c x : ℝ) (z : Quantity → ℝ) : Prop where
  j : 1/100<z .j
  guards : ∀ i ∈ necessary, 0<z i
  zero : z .residual=0

theorem physical_values {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) :
    PhysicalValues c x (atReal c x) := by
  let z := atReal c x
  change PhysicalValues c x z
  have f : Equations c x z := equations c x
  have box := Own.physical_box h zero
  have jEq : z .j=Own.J x c := by rw [f.jE]; unfold Own.J; ring
  have j := jEq.symm ▸ box.jLo
  have jp : 0<z .j := (by norm_num : (0:ℝ)<1/100).trans j
  have vc : 0<v c := div_pos (mul_pos h.cRange.1 (sub_pos.mpr h.cRange.2)) (by norm_num)
  have vx : 0<v x := div_pos (mul_pos h.xRange.1 (sub_pos.mpr h.xRange.2)) (by norm_num)
  have k : 0<z .mass := by rw [f.massE]; positivity
  have rad : 0<z .rad := by rw [f.radE]; nlinarith [sq_nonneg (z .gap)]
  have nPos : 0<z .n := by
    rw [f.nE]
    by_contra! bad
    have sn := Real.sqrt_nonneg (z .rad)
    have le : Real.sqrt (z .rad) ≤ -z .gap := by linarith
    have sq := pow_le_pow_left₀ sn le 2
    nlinarith [Real.sq_sqrt rad.le,f.radE]
  have mPos : 0<z .m := by
    rw [f.mE]
    exact div_pos (mul_pos (by linarith [h.xRange.2]) jp) (mul_pos (by norm_num) vc)
  have tot : 0<z .total := by rw [f.totalE]; exact add_pos nPos mPos
  have m := pencil_matches f h.cRange h.xRange box.order.ne jp k nPos tot (by
    intro ell disc
    have gp := h.gRange.1
    rw [Pencil.g,ell,disc] at gp
    exact ⟨disc ▸ h.discPos,by rw [f.ellRE]; linarith [Real.sqrt_nonneg (z .disc)]⟩)
  have sm : 0<Pencil.S c x := add_pos ((h.low.trans h.middle).trans h.high) (h.low.trans h.middle)
  obtain ⟨ac,ax,ag,ay⟩ := Pencil.forward h.deltaNeg.ne h.kPos h.xRange.1 sm h.discPos.le h.vPos zero
  obtain ⟨_,gx,_,cy⟩ := Octic.exponent_order h.positive.1 h.positive.2 h.low h.middle h.high
    h.cRange h.xRange h.gRange h.yRange ac ax ag ay
  refine ⟨j,?_,m.residual ▸ zero⟩
  intro i hi
  simp only [necessary,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [f.cxE]; exact sub_pos.mpr box.order
  · rw [f.mnE,← m.n,← m.m]; exact sub_pos.mpr h.high
  · rw [f.mbE,← m.m]; exact sub_pos.mpr box.short
  · rw [f.recipE,← m.t,← m.n]; exact box.reciprocal
  · rw [f.xgE,← m.g]; exact sub_pos.mpr gx
  · rw [f.pqE,← m.p,← m.q]; exact sub_pos.mpr h.positive.2
  · rw [← m.coeff]; exact h.vPos
  · rw [f.yBarE,← m.y]; exact sub_pos.mpr h.yRange.2
  · rw [f.ycE,← m.y]; exact sub_pos.mpr cy

end
end ChemProofs.CPERecovery.Cert
