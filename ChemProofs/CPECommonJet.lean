module

public import ChemProofs.CPEGlobalRecord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Section 2, common orders.  A jet is encoded by polynomial identities for
    a regular fraction.  No convergence or cancellation assumption is needed. -/
@[expose] public section
namespace ChemProofs.CommonOrderCPE
open CPERecovery.Global Polynomial
open scoped Polynomial
noncomputable section

def Jet (f : CPERecovery.Global.Field) (a b : ℝ) : Prop :=
  ∃ P Q : ℝ[X], Q.eval 0 ≠ 0 ∧ f = emb P / emb Q ∧
    P.eval 0 = a*Q.eval 0 ∧ P.derivative.eval 0 = b*Q.eval 0 + a*Q.derivative.eval 0

private theorem regular {P : ℝ[X]} {x : ℝ} (h : P.eval x ≠ 0) : emb P ≠ 0 :=
  emb_nz (fun e => h (by rw [e,eval_zero]))

theorem Jet.add {f g : CPERecovery.Global.Field} {a b c d : ℝ}
    (u : Jet f a b) (v : Jet g c d) : Jet (f+g) (a+c) (b+d) := by
  obtain ⟨P,Q,hq,rfl,hp,hp'⟩ := u
  obtain ⟨R,S,hs,rfl,hr,hr'⟩ := v
  refine ⟨P*S+R*Q,Q*S,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,?_,?_⟩
  · simp only [map_add,map_mul]
    field_simp [regular hq,regular hs]
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr]; ring
  · simp only [map_add,derivative_mul,eval_mul,eval_add,hp,hr,hp',hr']
    ring

theorem Jet.unique {f : CPERecovery.Global.Field} {a b c d : ℝ}
    (u : Jet f a b) (v : Jet f c d) : a=c ∧ b=d := by
  obtain ⟨P,Q,hq,rfl,hp,hp'⟩ := u
  obtain ⟨R,S,hs,e,hr,hr'⟩ := v
  have cross : P*S=R*Q := emb_inj (by
    simpa only [map_mul] using (div_eq_div_iff (regular hq) (regular hs)).mp e)
  have zero := congrArg (fun p : ℝ[X] => p.eval 0) cross
  simp only [eval_mul,hp,hr] at zero
  have ac : a=c := by
    apply mul_right_cancel₀ (mul_ne_zero hq hs)
    linear_combination zero
  subst c
  have one := congrArg (fun p : ℝ[X] => p.derivative.eval 0) cross
  simp only [derivative_mul,eval_add,eval_mul,hp,hr,hp',hr'] at one
  refine ⟨rfl,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  linear_combination one

/-- Each pair is (normalized conductance, weight). -/
abbrev Rows := List (ℝ × ℝ)
def mass : Rows → ℝ
  | [] => 0
  | r :: rest => r.2 + mass rest

def sum (a : ℝ) (n : ℕ) : Rows → CPERecovery.Global.Field
  | [] => 0
  | r :: rest => emb (C r.2) / emb (branch a n r.1) + sum a n rest

def record (d a : ℝ) (n : ℕ) (L : Rows) :=
  emb (C d) + emb (delay n) * sum a n L

theorem record_jet {a : ℝ} (lo : 0<a) (hi : a<1) (n : ℕ) (L : Rows) :
    Jet (sum a n L) (-mass L / lag a (n+2))
      (lag a (n+1) * mass L / lag a (n+2)^2) := by
  have hn := (lag_pos lo hi (n+2)).ne'
  induction L with
  | nil =>
    refine ⟨0,1,by simp,by simp [sum],by simp [mass],by simp [mass]⟩
  | cons r rest ih =>
    have j : Jet (emb (C r.2) / emb (branch a n r.1))
        (-r.2 / lag a (n+2)) (lag a (n+1) * r.2 / lag a (n+2)^2) := by
      refine ⟨C r.2,branch a n r.1,by simp [hn],rfl,?_,?_⟩
      · rw [eval_C,branch_zero]; field_simp
      · simp [branch,derivative_mul]
        field_simp
        ring
    rw [sum,mass,neg_add,add_div,mul_add,add_div]
    exact j.add ih

theorem ratio {a : ℝ} (lo : 0<a) (hi : a<1) (n : ℕ) {L : Rows} (m : 0<mass L) :
    -(-mass L / lag a (n+2)) / (lag a (n+1) * mass L / lag a (n+2)^2) =
      ((n:ℝ)+2-a) / ((n:ℝ)+3) := by
  have hn := (lag_pos lo hi (n+2)).ne'
  have hp := (lag_pos lo hi (n+1)).ne'
  calc
    _ = lag a (n+2) / lag a (n+1) := by field_simp [m.ne']
    _ = _ := by rw [lag a (n+2),Nat.cast_add,Nat.cast_one]; field_simp; ring

theorem feedthrough {d a : ℝ} (lo : 0<a) (hi : a<1) (n : ℕ) (L : Rows) :
    At (evalRingHom (0:ℝ)) (record d a n L) d := by
  obtain ⟨P,Q,nz,eq,_⟩ := record_jet lo hi n L
  refine ⟨C d*Q + delay n*P,Q,nz,?_,?_⟩
  · simp only [record,eq,map_add,map_mul]
    field_simp [regular nz]
  · change d = (C d*Q + delay n*P).eval 0 / Q.eval 0
    simp [nz]

theorem recover_order {d e a c : ℝ} {n : ℕ} {L K : Rows}
    (la : 0<a) (ha : a<1) (lc : 0<c) (hc : c<1)
    (m : 0<mass L) (w : 0<mass K) (eq : record d a n L = record e c n K) :
    d=e ∧ a=c := by
  have de := At.single (feedthrough (d:=d) la ha n L) (feedthrough (d:=e) lc hc n K) eq
  subst e
  have sums := mul_left_cancel₀ (emb_nz (delay_ne n)) (add_left_cancel eq)
  have j := record_jet la ha n L
  rw [sums] at j
  obtain ⟨ab,bb⟩ := j.unique (record_jet lc hc n K)
  have ra := ratio la ha n m
  rw [ab,bb,ratio lc hc n w] at ra
  have nz : (n:ℝ)+3 ≠ 0 := by positivity
  have h := congrArg (fun x : ℝ => x * ((n:ℝ)+3)) ra
  simp only [div_mul_cancel₀ _ nz] at h
  exact ⟨rfl,by linarith⟩

end
end ChemProofs.CommonOrderCPE
