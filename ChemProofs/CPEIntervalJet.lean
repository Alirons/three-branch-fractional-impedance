module

public import ChemProofs.CPEIntervalArithmetic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A small straight-line evaluator. A successful derivative enclosure refers
    to a genuine HasDerivAt proof, including the side conditions at division
    and square root. Programs use backward references into the register stack. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

structure Jet where
  val : Span
  slope : Span
  good : Bool
  deriving Inhabited, Repr

structure Ops (α : Type) where
  lit : ℤ → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  sqrt : α → α

namespace Jet
def input (v d : Span) : Jet := ⟨v,d,true⟩
def point (i : ℤ) := input (.point i) (.point 0)
def add (a b : Jet) : Jet := ⟨a.val.add b.val,a.slope.add b.slope,a.good && b.good⟩
def sub (a b : Jet) : Jet := ⟨a.val.sub b.val,a.slope.sub b.slope,a.good && b.good⟩
def mul (a b : Jet) : Jet :=
  ⟨a.val.mul b.val,(a.slope.mul b.val).add (a.val.mul b.slope),a.good && b.good⟩
def div (a b : Jet) : Jet :=
  let v := a.val.div b.val
  ⟨v,(a.slope.sub (v.mul b.slope)).div b.val,a.good && b.good && b.val.apart⟩
def sqrt (a : Jet) : Jet :=
  let v := a.val.root
  let den := (Span.point 2).mul v
  ⟨v,a.slope.div den,a.good && a.val.rootOK && den.apart⟩
def ops : Ops Jet := ⟨point,add,sub,mul,div,sqrt⟩

def Bounds (j : Jet) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  j.good=true → j.val.Holds (f t) ∧ ∃ d, HasDerivAt f d t ∧ j.slope.Holds d

theorem boundInput {v d : Span} {f : ℝ → ℝ} {t m : ℝ} (hv : v.Holds (f t))
    (hd : HasDerivAt f m t) (hm : d.Holds m) : (input v d).Bounds f t :=
  fun _ => ⟨hv,m,hd,hm⟩

theorem boundPoint (n : ℤ) (t : ℝ) : (point n).Bounds (fun _ => (n:ℝ)) t :=
  boundInput (Span.atPoint n) (hasDerivAt_const _ _) (by simpa using Span.atPoint 0)

theorem boundAdd {a b : Jet} {f g : ℝ → ℝ} {t : ℝ} (af : a.Bounds f t) (bg : b.Bounds g t) :
    (add a b).Bounds (fun u => f u+g u) t := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨av,d,ad,ab⟩ := af ha
  obtain ⟨bv,e,bd,bb⟩ := bg hb
  exact ⟨Span.contains_add av bv,d+e,ad.add bd,Span.contains_add ab bb⟩

theorem boundSub {a b : Jet} {f g : ℝ → ℝ} {t : ℝ} (af : a.Bounds f t) (bg : b.Bounds g t) :
    (sub a b).Bounds (fun u => f u-g u) t := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨av,d,ad,ab⟩ := af ha
  obtain ⟨bv,e,bd,bb⟩ := bg hb
  exact ⟨Span.contains_sub av bv,d-e,ad.sub bd,Span.contains_sub ab bb⟩

theorem boundMul {a b : Jet} {f g : ℝ → ℝ} {t : ℝ} (af : a.Bounds f t) (bg : b.Bounds g t) :
    (mul a b).Bounds (fun u => f u*g u) t := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨av,d,ad,ab⟩ := af ha
  obtain ⟨bv,e,bd,bb⟩ := bg hb
  exact ⟨Span.contains_mul av bv,_,ad.mul bd,
    Span.contains_add (Span.contains_mul ab bv) (Span.contains_mul av bb)⟩

theorem boundDiv {a b : Jet} {f g : ℝ → ℝ} {t : ℝ} (af : a.Bounds f t) (bg : b.Bounds g t) :
    (div a b).Bounds (fun u => f u/g u) t := by
  intro h
  obtain ⟨ab,sep⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨av,d,ad,da⟩ := af ha
  obtain ⟨bv,e,bd,db⟩ := bg hb
  have v := Span.contains_div av bv sep
  have nz := Span.nonzero bv sep
  refine ⟨v,(d-(f t/g t)*e)/g t,?_,Span.contains_div (Span.contains_sub da (Span.contains_mul v db)) bv sep⟩
  convert ad.fun_div bd nz using 1 <;> field_simp [nz] <;> ring

theorem boundSqrt {a : Jet} {f : ℝ → ℝ} {t : ℝ} (af : a.Bounds f t) :
    a.sqrt.Bounds (fun u => Real.sqrt (f u)) t := by
  intro h
  obtain ⟨ab,sep⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,ok⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨av,d,ad,da⟩ := af ha
  obtain ⟨pos,_,root⟩ := Span.contains_root av ok
  exact ⟨root,_,ad.sqrt pos.ne',Span.contains_div da
    (Span.contains_mul (by simpa using Span.atPoint 2) root) sep⟩
end Jet

noncomputable def realLiteral : ℤ → ℝ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 6 => 6 | 12 => 12 | 24 => 24
  | n => (n:ℝ)

theorem realLiteral_eq (n : ℤ) : realLiteral n=(n:ℝ) := by
  unfold realLiteral
  split <;> simp_all

noncomputable def realOps : Ops ℝ := ⟨realLiteral,(·+·),(·-·),(·*·),(·/·),Real.sqrt⟩
noncomputable def funOps : Ops (ℝ → ℝ) :=
  ⟨fun n _ => realLiteral n,fun f g x => f x+g x,fun f g x => f x-g x,
    fun f g x => f x*g x,fun f g x => f x/g x,fun f x => Real.sqrt (f x)⟩

structure Respects {α β : Type} (a : Ops α) (b : Ops β) (R : α → β → Prop) : Prop where
  lit (n : ℤ) : R (a.lit n) (b.lit n)
  add {u v x y} : R u x → R v y → R (a.add u v) (b.add x y)
  sub {u v x y} : R u x → R v y → R (a.sub u v) (b.sub x y)
  mul {u v x y} : R u x → R v y → R (a.mul u v) (b.mul x y)
  div {u v x y} : R u x → R v y → R (a.div u v) (b.div x y)
  sqrt {u x} : R u x → R (a.sqrt u) (b.sqrt x)

theorem jetRespects (t : ℝ) : Respects Jet.ops funOps (fun j f => j.Bounds f t) :=
  ⟨fun n => by change (Jet.point n).Bounds (fun _ => realLiteral n) t
               rw [realLiteral_eq]; exact Jet.boundPoint n t,
    Jet.boundAdd,Jet.boundSub,Jet.boundMul,Jet.boundDiv,Jet.boundSqrt⟩

theorem evalRespects (t : ℝ) : Respects funOps realOps (fun f r => f t=r) := by
  constructor <;> intros <;> simp_all [funOps,realOps]

inductive Instr where
  | lit (n : ℤ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | sqrt (i : ℕ)
  deriving Repr, DecidableEq

def peek {α : Type} (fallback : α) : List α → ℕ → α
  | [], _ => fallback
  | a::_, 0 => a
  | _::tail, n+1 => peek fallback tail n

def step {α : Type} (o : Ops α) (stack : List α) (i : Instr) : α :=
  let get := peek (o.lit 0) stack
  match i with
  | .lit n => o.lit n
  | .add a b => o.add (get a) (get b)
  | .sub a b => o.sub (get a) (get b)
  | .mul a b => o.mul (get a) (get b)
  | .div a b => o.div (get a) (get b)
  | .sqrt a => o.sqrt (get a)

def run {α : Type} (o : Ops α) : List Instr → List α → List α
  | [], stack => stack
  | i::is, stack => run o is (step o stack i :: stack)

theorem peek_related {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (hab : R a b) {l : List α} {k : List β} (h : List.Forall₂ R l k) (i : ℕ) :
    R (peek a l i) (peek b k i) := by
  induction h generalizing i with
  | nil => exact hab
  | cons h _ ih => cases i with | zero => exact h | succ i => exact ih i

theorem run_related {α β : Type} {a : Ops α} {b : Ops β} {R : α → β → Prop}
    (h : Respects a b R) (is : List Instr) {l : List α} {k : List β} (inp : List.Forall₂ R l k) :
    List.Forall₂ R (run a is l) (run b is k) := by
  induction is generalizing l k with
  | nil => exact inp
  | cons i is ih =>
    apply ih
    apply List.Forall₂.cons _ inp
    have get := peek_related (h.lit 0) inp
    cases i with
    | lit n => exact h.lit n
    | add u v => exact h.add (get u) (get v)
    | sub u v => exact h.sub (get u) (get v)
    | mul u v => exact h.mul (get u) (get v)
    | div u v => exact h.div (get u) (get v)
    | sqrt u => exact h.sqrt (get u)


end ChemProofs.CPERecovery.Cert
