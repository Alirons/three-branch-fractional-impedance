module

public import ChemProofs.CPEGlobalRecord
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Physical coordinates for the single-interval experiment.  In particular the
    pure CPE has no resistance coordinate that could be varied unobservably. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model
noncomputable section

structure Step where
  Δ : ℝ
  pos : 0 < Δ

@[ext] structure CPE where
  a : ℝ
  Q : ℝ
  lo : 0 < a
  hi : a < 1
  pos : 0 < Q

@[ext] structure Leg where
  cpe : CPE
  R : ℝ
  pos : 0 < R

structure Network where
  d : ℝ
  pos : 0 < d
  first : Leg
  second : Leg
  pureCPE : CPE

variable (s : Step)

def CPE.weight (c : CPE) := s.Δ ^ c.a / c.Q
theorem CPE.weight_pos (c : CPE) : 0 < c.weight s :=
  div_pos (Real.rpow_pos_of_pos s.pos _) c.pos

def CPE.normal (c : CPE) : Branch := ⟨c.a, 0, c.weight s, c.lo, c.hi⟩
def Leg.normal (l : Leg) : Branch :=
  ⟨l.cpe.a, l.cpe.weight s / l.R, l.cpe.weight s, l.cpe.lo, l.cpe.hi⟩

theorem Leg.shift_pos (l : Leg) : 0 < (l.normal s).h :=
  div_pos (l.cpe.weight_pos s) l.pos

theorem CPE.recover_Q (c : CPE) : s.Δ ^ c.a / c.weight s = c.Q := by
  unfold weight
  have hp := (Real.rpow_pos_of_pos s.pos c.a).ne'
  field_simp [hp, c.pos.ne']

theorem Leg.recover_R (l : Leg) : (l.normal s).b / (l.normal s).h = l.R := by
  change l.cpe.weight s / (l.cpe.weight s / l.R) = l.R
  field_simp [(l.cpe.weight_pos s).ne', l.pos.ne']

theorem cpe_injective {c e : CPE} (a : c.a = e.a) (b : c.weight s = e.weight s) : c = e := by
  apply CPE.ext a
  calc
    _ = s.Δ ^ c.a / c.weight s := (c.recover_Q s).symm
    _ = e.Q := by rw [a,b,e.recover_Q]

theorem pure_injective : Function.Injective (CPE.normal s) :=
  fun _ _ e => cpe_injective s (congrArg Branch.a e) (congrArg Branch.b e)

theorem leg_injective : Function.Injective (Leg.normal s) := by
  intro l m e
  refine Leg.ext (cpe_injective s (congrArg Branch.a e) (congrArg Branch.b e)) ?_
  calc
    _ = (l.normal s).b / (l.normal s).h := (l.recover_R s).symm
    _ = m.R := by rw [e,m.recover_R]

/-- Every positive algebraic branch has actual components at the chosen step. -/
theorem realize_cpe (A : Branch) (w : 0 < A.b) :
    ∃ c : CPE, c.a = A.a ∧ c.weight s = A.b := by
  have hp := Real.rpow_pos_of_pos s.pos A.a
  refine ⟨⟨A.a, s.Δ ^ A.a / A.b, A.ha, A.ha', div_pos hp w⟩, rfl, ?_⟩
  change s.Δ ^ A.a / (s.Δ ^ A.a / A.b) = A.b
  field_simp [hp.ne', w.ne']

theorem realize_pure (D : Branch) (hd : D.h = 0) (w : 0 < D.b) :
    ∃ c : CPE, c.normal s = D := by
  obtain ⟨c,a,b⟩ := realize_cpe s D w
  exact ⟨c, Branch.ext a hd.symm b⟩

theorem realize_leg (A : Branch) (h : 0 < A.h) (w : 0 < A.b) :
    ∃ l : Leg, l.normal s = A := by
  obtain ⟨c,a,b⟩ := realize_cpe s A w
  refine ⟨⟨c, A.b / A.h, div_pos w h⟩, Branch.ext a ?_ b⟩
  change c.weight s / (A.b / A.h) = A.h
  rw [b]
  field_simp [w.ne', h.ne']

namespace Network
variable (I J : Network)
abbrev A := I.first.normal s
abbrev B := I.second.normal s
abbrev D := I.pureCPE.normal s
def parts := bag (I.A s) (I.B s) (I.D s)
def Equivalent : Prop :=
  I.d = J.d ∧ I.pureCPE = J.pureCPE ∧
    ((I.first = J.first ∧ I.second = J.second) ∨
     (I.first = J.second ∧ I.second = J.first))

theorem parts_iff : I.parts s = J.parts s ↔
    I.pureCPE = J.pureCPE ∧ ((I.first = J.first ∧ I.second = J.second) ∨
    (I.first = J.second ∧ I.second = J.first)) := by
  constructor
  · intro e
    have mem : I.D s ∈ J.parts s := e ▸ (show I.D s ∈ I.parts s by simp [parts,bag])
    have dd : I.D s = J.D s := by
      have cases : I.D s = J.A s ∨ I.D s = J.B s ∨ I.D s = J.D s := by
        simpa [parts,bag,or_assoc] using mem
      rcases cases with h|h|h
      · exact ((J.first.shift_pos s).ne (congrArg Branch.h h)).elim
      · exact ((J.second.shift_pos s).ne (congrArg Branch.h h)).elim
      · exact h
    refine ⟨pure_injective s dd, ?_⟩
    unfold parts bag at e
    rw [dd] at e
    have pair := add_right_cancel e
    have memA : I.A s ∈ ({J.A s} : Multiset Branch) + {J.B s} :=
      pair ▸ (show I.A s ∈ ({I.A s} : Multiset Branch) + {I.B s} by simp)
    have choices : I.A s = J.A s ∨ I.A s = J.B s := by simpa using memA
    rcases choices with h|h
    · rw [h] at pair
      have eq : I.B s = J.B s := by simpa using add_left_cancel pair
      exact Or.inl ⟨leg_injective s h, leg_injective s eq⟩
    · rw [h,add_comm ({J.A s} : Multiset Branch) {J.B s}] at pair
      have eq : I.B s = J.A s := by simpa using add_left_cancel pair
      exact Or.inr ⟨leg_injective s h, leg_injective s eq⟩
  · rintro ⟨hd,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · simp only [parts,bag,A,B,D,hd,ha,hb]
    · simp only [parts,bag,A,B,D,hd,ha,hb]
      ac_rfl

theorem equivalent_iff : I.Equivalent J ↔ I.d = J.d ∧ I.parts s = J.parts s := by
  rw [parts_iff]; rfl

theorem realize {d : ℝ} (hd : 0 < d) {a b c : Branch}
    (ha : 0 < a.h) (hb : 0 < b.h) (hc : c.h = 0)
    (wa : 0 < a.b) (wb : 0 < b.b) (wc : 0 < c.b) :
    ∃ K : Network, K.d = d ∧ K.A s = a ∧ K.B s = b ∧ K.D s = c := by
  obtain ⟨l,hl⟩ := realize_leg s a ha wa
  obtain ⟨m,hm⟩ := realize_leg s b hb wb
  obtain ⟨n,hn⟩ := realize_pure s c hc wc
  exact ⟨⟨d,hd,l,m,n⟩,rfl,hl,hm,hn⟩
end Network
end
end ChemProofs.CPERecovery.Model
