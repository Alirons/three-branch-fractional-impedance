module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Push

/-! Exact-real root isolation on (0,1). Descend by the degree, retaining
    roots at critical points as well as sign changes on the complementary
    gaps. A sign bracket names its unique real by infimum. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Isolation
open Polynomial
open scoped Polynomial Classical
noncomputable section

def nodes (s : Finset ℝ) := insert 0 (insert 1 s)
def Gap (s : Finset ℝ) (a b : ℝ) : Prop :=
  0≤a ∧ a<b ∧ b≤1 ∧ ∀ y ∈ s, y≤a ∨ b≤y
def Cross (p : ℝ[X]) (a b : ℝ) :=
  (p.eval a<0 ∧ 0<p.eval b) ∨ (p.eval b<0 ∧ 0<p.eval a)

def cut (p : ℝ[X]) (a b : ℝ) :=
  sInf {x | x ∈ Set.Ioo a b ∧ p.eval x=0}

def pick (p : ℝ[X]) (s : Finset ℝ) (a b : ℝ) : Finset ℝ :=
  if Gap s a b ∧ Cross p a b then {cut p a b} else ∅

def solve : ℕ → ℝ[X] → Finset ℝ
  | 0, _ => ∅
  | n+1, p =>
    let s := solve n p.derivative
    (s.filter fun x => p.eval x=0) ∪
      (nodes s).biUnion fun a => (nodes s).biUnion fun b => pick p s a b

theorem neighbors (s : Finset ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ a ∈ nodes s, ∃ b ∈ nodes s, a<x ∧ x<b ∧ 0≤a ∧ b≤1 ∧
      ∀ y ∈ s, y≤a ∨ y=x ∨ b≤y := by
  let l := (nodes s).filter (· < x)
  let r := (nodes s).filter (x < ·)
  have l0 : (0:ℝ) ∈ l := Finset.mem_filter.mpr ⟨by simp [nodes],hx.1⟩
  have r1 : (1:ℝ) ∈ r := Finset.mem_filter.mpr ⟨by simp [nodes],hx.2⟩
  obtain ⟨la,ax⟩ := Finset.mem_filter.mp (l.max'_mem ⟨0,l0⟩)
  obtain ⟨rb,xb⟩ := Finset.mem_filter.mp (r.min'_mem ⟨1,r1⟩)
  refine ⟨_,la,_,rb,ax,xb,l.le_max' _ l0,r.min'_le _ r1,?_⟩
  intro y hy
  have mem : y ∈ nodes s := by simp [nodes,hy]
  rcases lt_trichotomy y x with t|t|t
  · exact Or.inl (l.le_max' _ (Finset.mem_filter.mpr ⟨mem,t⟩))
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (r.min'_le _ (Finset.mem_filter.mpr ⟨mem,t⟩)))

variable {p : ℝ[X]} {s : Finset ℝ} {a b x : ℝ}

theorem monotone_gap (g : Gap s a b)
    (crit : ∀ y, y ∈ s ↔ y ∈ Set.Ioo (0:ℝ) 1 ∧ p.derivative.eval y=0) :
    StrictMonoOn (fun y => p.eval y) (Set.Icc a b) ∨
    StrictAntiOn (fun y => p.eval y) (Set.Icc a b) := by
  obtain ⟨ha,ab,hb,sep⟩ := g
  have nz (y) (hy : y ∈ Set.Ioo a b) : p.derivative.eval y ≠ 0 := by
    intro z
    rcases sep y ((crit y).mpr ⟨⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩,z⟩) with l|r
    · exact hy.1.not_ge l
    · exact hy.2.not_ge r
  have cont : Continuous (fun y => p.derivative.eval y) :=
    continuous_iff_continuousAt.mpr fun y => (p.derivative.hasDerivAt y).continuousAt
  have base : Continuous (fun y => p.eval y) :=
    continuous_iff_continuousAt.mpr fun y => (p.hasDerivAt y).continuousAt
  by_cases pos : ∀ y ∈ Set.Ioo a b, 0<p.derivative.eval y
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) base.continuousOn
    rw [interior_Icc]
    intro y hy
    rw [(p.hasDerivAt y).deriv]
    exact pos y hy
  · push Not at pos
    obtain ⟨u,hu,neg⟩ := pos
    right
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) base.continuousOn
    rw [interior_Icc]
    intro y hy
    rw [(p.hasDerivAt y).deriv]
    by_contra! bad
    obtain ⟨v,hv,z⟩ := isPreconnected_Ioo.intermediate_value hu hy cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨neg,bad⟩)
    exact nz _ hv z

theorem pick_iff (crit : ∀ y, y ∈ s ↔ y ∈ Set.Ioo (0:ℝ) 1 ∧ p.derivative.eval y=0) :
    x ∈ pick p s a b ↔ Gap s a b ∧ x ∈ Set.Ioo a b ∧ p.eval x=0 := by
  have cont : Continuous (fun y => p.eval y) :=
    continuous_iff_continuousAt.mpr fun y => (p.hasDerivAt y).continuousAt
  unfold pick
  split
  next cond =>
    obtain ⟨g,cr⟩ := cond
    have ex : ∃ y ∈ Set.Ioo a b, p.eval y=0 := by
      rcases cr with h|h
      · exact intermediate_value_Ioo g.2.1.le cont.continuousOn h
      · exact intermediate_value_Ioo' g.2.1.le cont.continuousOn h
    obtain ⟨u,hu,zu⟩ := ex
    have inj : Set.InjOn (fun y => p.eval y) (Set.Icc a b) :=
      (monotone_gap g crit).elim (fun h => h.injOn) (fun h => h.injOn)
    have eq : {y | y ∈ Set.Ioo a b ∧ p.eval y=0} = {u} := by
      ext y
      constructor
      · rintro ⟨hy,zy⟩
        exact inj (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hu) (zy.trans zu.symm)
      · rintro (rfl : y=u)
        exact ⟨hu,zu⟩
    rw [Finset.mem_singleton,cut,eq,csInf_singleton]
    constructor
    · rintro rfl; exact ⟨g,hu,zu⟩
    · rintro ⟨_,hy,zy⟩
      exact inj (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hu) (zy.trans zu.symm)
  next cond =>
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨g,hx,z⟩
    have la := Set.left_mem_Icc.mpr g.2.1.le
    have rb := Set.right_mem_Icc.mpr g.2.1.le
    have mid := Set.Ioo_subset_Icc_self hx
    apply cond
    refine ⟨g,?_⟩
    rcases monotone_gap g crit with mono|anti
    · exact Or.inl ⟨(mono la mid hx.1).trans_eq z,z.symm.trans_lt (mono mid rb hx.2)⟩
    · exact Or.inr ⟨(anti mid rb hx.2).trans_eq z,z.symm.trans_lt (anti la mid hx.1)⟩

theorem correct (n : ℕ) (p : ℝ[X]) (deg : p.natDegree=n) (nz : p≠0) (x : ℝ) :
    x ∈ solve n p ↔ x ∈ Set.Ioo (0:ℝ) 1 ∧ p.eval x=0 := by
  induction n generalizing p x with
  | zero =>
    have const := eq_C_of_natDegree_eq_zero deg
    have c : p.coeff 0 ≠ 0 := fun e => nz (const.trans (by rw [e,map_zero]))
    rw [solve,const,eval_C]
    simp [c]
  | succ n ih =>
    let s := solve n p.derivative
    have crit (y) : y ∈ s ↔ y ∈ Set.Ioo (0:ℝ) 1 ∧ p.derivative.eval y=0 :=
      ih _ (by rw [natDegree_derivative,deg]; rfl)
        (derivative_ne_zero.mpr (by omega)) y
    rw [solve]
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro (⟨k,z⟩|⟨a,_,b,_,hit⟩)
      · exact ⟨((crit x).mp k).1,z⟩
      · obtain ⟨g,hx,z⟩ := (pick_iff crit).mp hit
        exact ⟨⟨g.1.trans_lt hx.1,hx.2.trans_le g.2.2.1⟩,z⟩
    · rintro ⟨hx,z⟩
      by_cases k : x ∈ s
      · exact Or.inl ⟨k,z⟩
      obtain ⟨a,ha,b,hb,ax,xb,al,br,sep⟩ := neighbors s hx
      refine Or.inr ⟨a,ha,b,hb,(pick_iff crit).mpr ⟨⟨al,ax.trans xb,br,?_⟩,⟨ax,xb⟩,z⟩⟩
      intro y hy
      rcases sep y hy with h|rfl|h
      · exact Or.inl h
      · exact (k hy).elim
      · exact Or.inr h

/-- Rational intervals separate all returned roots, including those of
    even multiplicity that are invisible to a sign-only scan. -/
theorem isolate (n : ℕ) (p : ℝ[X]) (deg : p.natDegree=n) (nz : p≠0)
    (hit : x ∈ solve n p) :
    ∃ l r : ℚ, 0<(l:ℝ) ∧ (l:ℝ)<x ∧ x<(r:ℝ) ∧ (r:ℝ)<1 ∧
      ∀ y ∈ Set.Icc (l:ℝ) (r:ℝ), p.eval y=0 ↔ y=x := by
  obtain ⟨hx,z⟩ := (correct n p deg nz x).mp hit
  obtain ⟨a,_,b,_,ax,xb,al,br,sep⟩ := neighbors (solve n p) hx
  obtain ⟨l,la,lx⟩ := exists_rat_btwn ax
  obtain ⟨r,xr,rb⟩ := exists_rat_btwn xb
  have ll := al.trans_lt la
  have rr := rb.trans_le br
  refine ⟨l,r,ll,lx,xr,rr,?_⟩
  intro y hy
  constructor
  · intro zy
    have mem := (correct n p deg nz y).mpr ⟨⟨ll.trans_le hy.1,hy.2.trans_lt rr⟩,zy⟩
    rcases sep y mem with h|h|h
    · exact ((la.trans_le hy.1).not_ge h).elim
    · exact h
    · exact ((hy.2.trans_lt rb).not_ge h).elim
  · rintro rfl; exact z

end
end ChemProofs.CPERecovery.Isolation
