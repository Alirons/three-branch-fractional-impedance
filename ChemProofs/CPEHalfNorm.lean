module

public import ChemProofs.CPEAlgebraicInputs
import Mathlib.Tactic.LinearCombination

/-! A division-free certificate for Appendix B.

Work in the basis 1,z with z² = b*z + c. A zero at one of the two
roots forces the norm to vanish. Two such steps eliminate the scaled
second exponent and the scaled negative pole. The same circuit can be
evaluated over ℚ[X], over ℝ at a physical root, and over ℤ at -1.
No assertion about the other exponent's algebraicity is needed. -/
@[expose] public section
namespace ChemProofs.CPERecovery.HalfNorm
open Polynomial
open scoped Polynomial

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Ops (R : Type) where
  num : ℕ → R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R

variable {R S : Type}

def scalar (R : Type) [CommRing R] : Ops R :=
  ⟨fun n => (n : R), (· + ·), (· - ·), (· * ·)⟩

def ext (r : Ops R) (b c : R) : Ops (R × R) where
  num n := (r.num n,r.num 0)
  add x y := (r.add x.1 y.1,r.add x.2 y.2)
  sub x y := (r.sub x.1 y.1,r.sub x.2 y.2)
  mul x y :=
    let t := r.mul x.2 y.2
    (r.add (r.mul x.1 y.1) (r.mul c t),
     r.add (r.add (r.mul x.1 y.2) (r.mul x.2 y.1)) (r.mul b t))

def det (r : Ops R) (b c : R) (p : R × R) :=
  r.sub (r.add (r.mul p.1 p.1) (r.mul b (r.mul p.1 p.2))) (r.mul c (r.mul p.2 p.2))

noncomputable def atRoot (z : ℝ) (p : ℝ × ℝ) := p.1 + p.2*z

theorem det_zero {b c z : ℝ} (h : z^2=b*z+c) {p : ℝ × ℝ} (hp : atRoot z p=0) :
    det (scalar ℝ) b c p=0 := by
  simp only [det,scalar]
  unfold atRoot at hp
  linear_combination (p.1+b*p.2-p.2*z)*hp + p.2^2*h

structure Maps (r : Ops R) (s : Ops S) (f : R → S) : Prop where
  num : ∀ n, f (r.num n)=s.num n
  add : ∀ a b, f (r.add a b)=s.add (f a) (f b)
  sub : ∀ a b, f (r.sub a b)=s.sub (f a) (f b)
  mul : ∀ a b, f (r.mul a b)=s.mul (f a) (f b)

theorem ring_maps [CommRing R] [CommRing S] (f : R →+* S) :
    Maps (scalar R) (scalar S) f :=
  ⟨map_natCast f,map_add f,map_sub f,map_mul f⟩

theorem root_maps {b c z : ℝ} (h : z^2=b*z+c) :
    Maps (ext (scalar ℝ) b c) (scalar ℝ) (atRoot z) := by
  constructor
  · intro n; simp [atRoot,ext,scalar]
  · intro x y; simp only [atRoot,ext,scalar]; ring
  · intro x y; simp only [atRoot,ext,scalar]; ring
  · intro x y; simp only [atRoot,ext,scalar]
    linear_combination -x.2*y.2*h

variable {r : Ops R} {s : Ops S} {f : R → S}

def both (f : R → S) (p : R × R) := (f p.1,f p.2)

theorem Maps.extend (h : Maps r s f) (b c : R) :
    Maps (ext r b c) (ext s (f b) (f c)) (both f) := by
  constructor <;> intros <;> simp only [both,ext,h.num,h.add,h.sub,h.mul]

theorem Maps.det_eq (h : Maps r s f) (b c : R) (v : R × R) :
    f (det r b c v)=det s (f b) (f c) (both f v) := by
  simp only [det,both,h.add,h.sub,h.mul]

/-- Clear the denominators of q and of 2 V³+(2 V-3 W)(V-3 W).
Here m'=3m, t'=H t, s'=h S, p'=h P and z=D g. -/
def last (r : Ops R) (m' t' H h s' p' D z : R) : R :=
  let D2 := r.mul D D
  let Q := r.mul (r.mul (r.num 2) s') D2
  let Z := r.add (r.mul h (r.mul z (r.sub D z))) (r.mul (r.mul (r.num 2) p') D2)
  let F := r.mul (r.mul (r.num 3) H) Q
  let U := r.sub (r.mul Z (r.add (r.mul m' H) (r.mul (r.num 3) t'))) (r.mul Q (r.mul m' t'))
  let W := r.mul Z (r.mul m' t')
  let T := r.mul (r.num 3) W
  r.add (r.mul (r.num 2) (r.mul U (r.mul U U)))
    (r.mul F (r.mul (r.sub (r.mul (r.num 2) U) T) (r.sub U T)))

theorem Maps.last_eq (u : Maps r s f) (M T H h J P D z : R) :
    f (last r M T H h J P D z) = last s (f M) (f T) (f H) (f h) (f J) (f P) (f D) (f z) := by
  simp only [last,u.add,u.sub,u.mul,u.num]

def remove (r : Ops R) (M T H h J P D b c : R) : R :=
  let i := fun a => (a,r.num 0)
  det r b c (last (ext r b c) (i M) (i T) (i H) (i h) (i J) (i P) (i D) (r.num 0,r.num 1))

theorem Maps.remove_eq (u : Maps r s f) (M T H h J P D b c : R) :
    f (remove r M T H h J P D b c) =
      remove s (f M) (f T) (f H) (f h) (f J) (f P) (f D) (f b) (f c) := by
  unfold remove
  rw [u.det_eq,(u.extend b c).last_eq]
  simp only [both,u.num]

theorem remove_zero {M T H h J P D b c z : ℝ} (hz : z^2=b*z+c)
    (zero : last (scalar ℝ) M T H h J P D z=0) :
    remove (scalar ℝ) M T H h J P D b c=0 := by
  apply det_zero hz
  rw [(root_maps hz).last_eq]
  simpa [scalar,atRoot] using zero

/-- The quadratic for g after scaling by D = h² S x. -/
def middle (r : Ops R) (x M T H A u : R) : R :=
  let h := r.mul (r.num 3) A
  let J := r.add (r.mul (r.num 3) u) (r.mul A M)
  let P := r.mul u M
  let D := r.mul (r.mul x h) J
  let b := r.mul (r.mul x h) (r.sub (r.mul (r.sub (r.num 3) x) J) (r.mul (r.num 3) P))
  let c := r.sub (r.num 0) (r.mul (r.num 6) (r.mul (r.mul P P) D))
  remove r M T H h J P D b c

theorem Maps.middle_eq (w : Maps r s f) (x M T H A u : R) :
    f (middle r x M T H A u)=middle s (f x) (f M) (f T) (f H) (f A) (f u) := by
  unfold middle
  rw [w.remove_eq]
  simp only [w.num,w.add,w.sub,w.mul]

def outer (r : Ops R) (x M T H A b c : R) : R :=
  let i := fun a => (a,r.num 0)
  det r b c (middle (ext r b c) (i x) (i M) (i T) (i H) (i A) (r.num 0,r.num 1))

theorem Maps.outer_eq (w : Maps r s f) (x M T H A b c : R) :
    f (outer r x M T H A b c)=outer s (f x) (f M) (f T) (f H) (f A) (f b) (f c) := by
  unfold outer
  rw [w.det_eq,(w.extend b c).middle_eq]
  simp only [both,w.num]

theorem outer_zero {x M T H A b c u : ℝ} (hu : u^2=b*u+c)
    (zero : middle (scalar ℝ) x M T H A u=0) :
    outer (scalar ℝ) x M T H A b c=0 := by
  apply det_zero hu
  rw [(root_maps hu).middle_eq]
  simpa [scalar,atRoot] using zero

/-- At c=1/2 the scaled pole u=2(4x²-10x+3)² n satisfies a monic quadratic. -/
def eliminant (r : Ops R) (x : R) :=
  let d := r.add (r.sub (r.mul (r.num 4) (r.mul x x)) (r.mul (r.num 10) x)) (r.num 3)
  let j := r.mul x (r.sub x (r.num 1))
  let A := r.mul (r.num 2) (r.mul d d)
  let b := r.mul (r.mul (r.num 6) j) (r.sub (r.mul (r.num 2) x) (r.num 1))
  let c := r.mul A (r.mul j d)
  outer r x (r.mul (r.sub x (r.num 2)) d) d (r.mul (r.num 8) j) A b c

theorem Maps.eliminant_eq (w : Maps r s f) (x : R) :
    f (eliminant r x)=eliminant s (f x) := by
  unfold eliminant
  rw [w.outer_eq]
  simp only [w.num,w.add,w.sub,w.mul]

/-- The integer evaluation witnesses nonvanishing without expanding the polynomial. -/
theorem test_value : eliminant (scalar ℤ) (-1) ≠ 0 := by decide +kernel

noncomputable def polynomial : ℚ[X] := eliminant (scalar ℚ[X]) X

theorem nonzero : polynomial ≠ 0 := by
  have e := (ring_maps (evalRingHom (-1:ℚ))).eliminant_eq X
  change (evalRingHom (-1:ℚ)) polynomial = _ at e
  rw [coe_evalRingHom,eval_X] at e
  have q := (ring_maps (Int.castRingHom ℚ)).eliminant_eq (-1)
  simp only [map_neg,map_one] at q
  intro h
  rw [h,eval_zero] at e
  have k : ((eliminant (scalar ℤ) (-1) : ℤ) : ℚ) = 0 := q.trans e.symm
  exact test_value (by exact_mod_cast k)

theorem algebraic {x : ℝ} (h : eliminant (scalar ℝ) x=0) : IsAlgebraic ℚ x := by
  refine ⟨polynomial,nonzero,?_⟩
  have e := (ring_maps (aeval x : ℚ[X] →ₐ[ℚ] ℝ).toRingHom).eliminant_eq X
  change aeval x polynomial = eliminant (scalar ℝ) (aeval x (X : ℚ[X])) at e
  rwa [aeval_X,h] at e

end ChemProofs.CPERecovery.HalfNorm
