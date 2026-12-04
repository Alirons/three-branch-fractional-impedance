module

public import ChemProofs.CPESharedPositive
public import ChemProofs.CPEGlobalEndpoints
import Mathlib.Tactic.LinearCombination

/-! The first nonzero coefficient at the nearest negative root. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
noncomputable section

namespace SharedPole

def probe (m : ℝ) : Bool → ℝ[X]
  | false => lin (-m)
  | true => lin (-m)*lin (-m)

def mark (m : ℝ) (double : Bool) (x y : ℝ) : ℝ :=
  if x=m then (if y=m then 1 else if double then 0 else 1/(y-m))
  else if y=m then (if double then 0 else 1/(x-m)) else 0

private theorem neg_eval (m t : ℝ) : realEval (-m) (lin (-t))=t-m := by
  simp [realEval,lin]
  ring

private theorem probe_eval (m : ℝ) (d : Bool) : realEval (-m) (probe m d)=0 := by
  cases d <;> simp [probe,neg_eval]

def unitValue (p m : ℝ) (d : Bool) (P : ℝ[X]) : Field :=
  emb (probe m d*lin p)/emb P

open Classical in
/-- The unit-weight coefficient is intrinsic to the denominator. -/
def score (p m : ℝ) (d : Bool) (P : ℝ[X]) : ℝ :=
  if ex : ∃ v, At (realEval (-m)) (unitValue p m d P) v then ex.choose else 0

private theorem unit_at {p m : ℝ} (S : Split p) (d : Bool)
    (valid : d=false → ¬(S.x=m ∧ S.y=m)) :
    At (realEval (-m)) (unitValue p m d S.branch.P) (mark m d S.x S.y) := by
  have fac := RealPair.as_poly S.branch S.factor
  have mk (N D : ℝ[X]) (reg : realEval (-m) D≠0)
      (formal : (probe m d*lin p)*D=N*S.branch.P)
      (val : mark m d S.x S.y=realEval (-m) N/realEval (-m) D) :
      At (realEval (-m)) (unitValue p m d S.branch.P) (mark m d S.x S.y) := by
    refine ⟨N,D,reg,?_,val⟩
    exact (div_eq_div_iff (den_nz _) (emb_nz (P:=D) (fun e => reg (by rw [e,map_zero])))).2
      (by simpa only [map_mul] using congrArg emb formal)
  by_cases hx : S.x=m
  · by_cases hy : S.y=m
    · cases d with
      | false => exact (valid rfl ⟨hx,hy⟩).elim
      | true =>
        exact mk 1 1 (by simp) (by rw [fac,hx,hy]; simp only [probe]; ring)
          (by simp [mark,hx,hy])
    · have reg : realEval (-m) (lin (-S.y))≠0 := (neg_eval _ _).trans_ne (sub_ne_zero.mpr hy)
      cases d with
      | false =>
        exact mk 1 (lin (-S.y)) reg (by rw [fac,hx]; simp only [probe]; ring)
          (by simp [mark,hx,hy,neg_eval])
      | true =>
        exact mk (lin (-m)) (lin (-S.y)) reg (by rw [fac,hx]; simp only [probe]; ring)
          (by simp [mark,hx,hy,neg_eval])
  · by_cases hy : S.y=m
    · have reg : realEval (-m) (lin (-S.x))≠0 := (neg_eval _ _).trans_ne (sub_ne_zero.mpr hx)
      cases d with
      | false =>
        exact mk 1 (lin (-S.x)) reg (by rw [fac,hy]; simp only [probe]; ring)
          (by simp [mark,hx,hy,neg_eval])
      | true =>
        exact mk (lin (-m)) (lin (-S.x)) reg (by rw [fac,hy]; simp only [probe]; ring)
          (by simp [mark,hx,hy,neg_eval])
    · exact mk (probe m d) (lin (-S.x)*lin (-S.y))
        (by rw [map_mul,neg_eval,neg_eval]; exact mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))
        (by rw [fac]; ring) (by simp [mark,hx,hy,probe_eval])

theorem score_spec {p m : ℝ} (S : Split p) (d : Bool) (v : d=false → ¬(S.x=m ∧ S.y=m)) :
    score p m d S.branch.P=mark m d S.x S.y := by
  classical
  have a := unit_at S d v
  have h : ∃ z, At (realEval (-m)) (unitValue p m d S.branch.P) z := ⟨_,a⟩
  exact (show score p m d S.branch.P=h.choose by simp [score,h]).trans
    (h.choose_spec.single a rfl)

theorem mark_nonneg {m x y : ℝ} (d : Bool) (hx : m≤x) (hy : m≤y) : 0≤mark m d x y := by
  cases d <;> by_cases h : x=m <;> by_cases k : y=m <;> simp [mark,h,k,hx,hy]

theorem mark_has {p m : ℝ} (S : Split p) (d : Bool) (h : 0<mark m d S.x S.y) : S.Has m := by
  by_contra! no
  obtain ⟨hx,hy⟩ := not_or.mp no
  simp [mark,Ne.symm hx,Ne.symm hy] at h

theorem mark_simple_pos {p m : ℝ} (S : Split p) (hx : m≤S.x) (hy : m≤S.y)
    (hit : S.Has m) : 0<mark m false S.x S.y := by
  by_cases e : S.x=m
  · by_cases f : S.y=m
    · simp [mark,e,f]
    · simpa [mark,e,f] using (one_div_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hy (Ne.symm f))))
  · have f := ((show m=S.x ∨ m=S.y from hit).resolve_left (Ne.symm e)).symm
    simpa [mark,e,f] using (one_div_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm e))))

def moment {p : ℝ} (m : ℝ) (d : Bool) (I : RealPair p p) : ℝ :=
  I.A.branch.b*score p m d I.A.branch.P+I.B.branch.b*score p m d I.B.branch.P

theorem moment_eq {p m : ℝ} (d : Bool) {I J : RealPair p p} (same : I.obs=J.obs)
    (va : d=false → ¬(I.A.x=m ∧ I.A.y=m)) (vb : d=false → ¬(I.B.x=m ∧ I.B.y=m))
    (vu : d=false → ¬(J.A.x=m ∧ J.A.y=m)) (vv : d=false → ¬(J.B.x=m ∧ J.B.y=m)) :
    moment m d I=moment m d J := by
  have row (S : Split p) (v : d=false → ¬(S.x=m ∧ S.y=m)) :
      At (realEval (-m)) (emb (C S.branch.b)*unitValue p m d S.branch.P)
        (S.branch.b*score p m d S.branch.P) := by
    rw [score_spec S d v]
    exact (At.realConstant (-m) S.branch.b).mul (unit_at S d v)
  apply ((row I.A va).add (row I.B vb)).single ((row J.A vu).add (row J.B vv))
  have eqn := congrArg (fun f : Field => emb (probe m d*lin p)*f) same
  unfold RealPair.obs pair term at eqn
  unfold unitValue
  linear_combination eqn

end SharedPole
end
end ChemProofs.CPERecovery.Global
