module

public import ChemProofs.CPEHalfPrecision

/-! The twenty printed values of Table 2. The last two entries in each
    row refer to physical R and Q at Δ = 1. No floating-point input. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Calibration
open Cert Cert.Span Model
noncomputable section

/-- Open rounding cell. A unit of 10¹⁰ grid ticks means six decimals. -/
def Rounds (x : ℝ) (n unit : ℤ) : Prop :=
  x ∈ Set.Ioo (coord (n*unit-unit/2)) (coord (n*unit+unit/2))

theorem rounds {x : ℝ} {n unit : ℤ} {a : Span} (h : a.Holds x)
    (l : n*unit-unit/2<a.lo) (r : a.hi<n*unit+unit/2) : Rounds x n unit := by
  have lt {i j : ℤ} (ij : i<j) : coord i<coord j :=
    div_lt_div_of_pos_right (by exact_mod_cast ij) scale_pos
  exact ⟨(lt l).trans_le (inSegment.mp h).1,(inSegment.mp h).2.trans_lt (lt r)⟩

theorem one : (point 1).Holds 1 := by norm_num [Holds,point,scale,grid]
theorem halfBox : (Span.mk 5000000000000000 5000000000000000).Holds (1/2) := by
  norm_num [Holds,scale,grid]

structure Parameters (e : Octic.CircuitPair) : Prop where
  hA : (Span.mk 9846140896000000 9846140996000000).Holds e.A.h
  bA : (Span.mk 623723386000000 623723397000000).Holds e.A.b
  hV : (Span.mk 8198099134000000 8198099234000000).Holds e.V.h
  bV : (Span.mk 61036826200000 61036837200000).Holds e.V.b
  hU : (Span.mk 9519406215000000 9519406315000000).Holds e.U.h
  bU : (Span.mk 630207399900000 630207410900000).Holds e.U.b
  hB : (Span.mk 10986072522000000 10986072622000000).Holds e.B.h
  bB : (Span.mk 54552812300000 54552823300000).Holds e.B.b

variable {e : Octic.CircuitPair}

set_option maxHeartbeats 1000000
theorem parameters (h : Octic.Calibrated e) : Parameters e := by
  have b := enclose h
  have c : (Span.mk 5000000000000000 5000000000000000).Holds e.A.a := by rw [h.half]; exact halfBox
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.ha]
    exact widen (contains_sub (contains_add (contains_add c b.n) b.t) b.p)
      (by decide +kernel) (by decide +kernel)
  · rw [h.wa]
    exact widen (contains_mul (contains_add b.p b.t) (contains_sub b.n b.t))
      (by decide +kernel) (by decide +kernel)
  · rw [h.hv]
    exact widen (contains_sub (contains_add (contains_add b.g b.n) b.m) b.q)
      (by decide +kernel) (by decide +kernel)
  · rw [h.wv]
    exact widen (contains_mul (contains_add b.q b.n) (contains_sub b.m b.t))
      (by decide +kernel) (by decide +kernel)
  · rw [h.hu]
    exact widen (contains_sub (contains_add (contains_add b.x b.n) b.m) b.p)
      (by decide +kernel) (by decide +kernel)
  · rw [h.wu]
    exact widen (contains_mul (contains_add b.p b.m) (contains_sub b.n b.t))
      (by decide +kernel) (by decide +kernel)
  · rw [h.hb]
    exact widen (contains_sub (contains_add (contains_add b.y b.m) b.t) b.q)
      (by decide +kernel) (by decide +kernel)
  · rw [h.wb]
    exact widen (contains_mul (contains_add b.q b.t) (contains_sub b.m b.t))
      (by decide +kernel) (by decide +kernel)

def Row (B : Branch) (a h b R Q : ℤ) : Prop :=
  Rounds B.a a 10000000000 ∧ Rounds B.h h 10000000000 ∧ Rounds B.b b 10000000000 ∧
  Rounds (B.b/B.h) R 10000000000 ∧ Rounds (1/B.b) Q 1000000000000

def Table (e : Octic.CircuitPair) : Prop :=
  Row e.A 500000 984614 62372 63347 160327 ∧
  Row e.V 306450 819810 6104 7445 1638355 ∧
  Row e.U 459685 951941 63021 66202 158678 ∧
  Row e.B 670104 1098607 5455 4966 1833086

theorem table (h : Octic.Calibrated e) : Table e := by
  have b := enclose h
  have p := parameters h
  have c : (Span.mk 5000000000000000 5000000000000000).Holds e.A.a := by rw [h.half]; exact halfBox
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨rounds c (by decide +kernel) (by decide +kernel),
      rounds p.hA (by decide +kernel) (by decide +kernel),
      rounds p.bA (by decide +kernel) (by decide +kernel),
      rounds (contains_div p.bA p.hA (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      rounds (contains_div one p.bA (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨rounds b.g (by decide +kernel) (by decide +kernel),
      rounds p.hV (by decide +kernel) (by decide +kernel),
      rounds p.bV (by decide +kernel) (by decide +kernel),
      rounds (contains_div p.bV p.hV (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      rounds (contains_div one p.bV (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨rounds b.x (by decide +kernel) (by decide +kernel),
      rounds p.hU (by decide +kernel) (by decide +kernel),
      rounds p.bU (by decide +kernel) (by decide +kernel),
      rounds (contains_div p.bU p.hU (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      rounds (contains_div one p.bU (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨rounds b.y (by decide +kernel) (by decide +kernel),
      rounds p.hB (by decide +kernel) (by decide +kernel),
      rounds p.bB (by decide +kernel) (by decide +kernel),
      rounds (contains_div p.bB p.hB (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      rounds (contains_div one p.bB (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩

def unitStep : Step := ⟨1,one_pos⟩

theorem components (l : Leg) :
    (l.normal unitStep).b / (l.normal unitStep).h = l.R ∧
    1 / (l.normal unitStep).b = l.cpe.Q := by
  refine ⟨l.recover_R unitStep,?_⟩
  simpa only [Leg.normal,unitStep,Real.one_rpow] using l.cpe.recover_Q unitStep

end
end ChemProofs.CPERecovery.Calibration
