module

public import ChemProofs.CPEMeasuredPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-! A repeated negative root of the measured octic forbids any competitor.
    The derivative test below is on Q itself, before a pole allocation. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial Signal Octic.Observation Global
open scoped Polynomial
noncomputable section
variable (s : Step) (I J : Network)

def RepeatedNegative (Q : ℝ[X]) := ∃ x : ℝ, x < 0 ∧ Q.eval x = 0 ∧ Q.derivative.eval x = 0

def product8 (D : Branch) (p q n m t : ℝ) : ℝ[X] :=
  D.P * (lin p * lin q * (lin (-n) * lin (-t) * lin (-m)))

theorem product_eq {A V D : Branch} {p q n m t d : ℝ} {N Q : ℝ[X]}
    (o : Record d A V D N Q) (fa : Factors A p n t) (fv : Factors V q n m) :
    Q = product8 D p q n m t := by
  let L := lin p * lin q * (lin (-n) * lin (-t) * lin (-m))
  let B := C A.b*lin q*lin (-m) + C V.b*lin p*lin (-t)
  let K := product8 D p q n m t
  have fac : den A V D = K * lin (-n) := by
    unfold den
    rw [RealPair.as_poly _ fa,RealPair.as_poly _ fv]
    unfold K product8
    ring
  have numfac : num A V D = (B*D.P + C D.b * L)*lin (-n) := by
    unfold num
    rw [RealPair.as_poly _ fa,RealPair.as_poly _ fv]
    unfold B L
    ring
  have e := o.represents
  rw [fac,numfac] at e
  have dv : Q ∣ N*K := by
    refine ⟨C d*K + X^2*(B*D.P + C D.b * L),?_⟩
    apply mul_right_cancel₀ (show lin (-n) ≠ 0 from (monic_X_sub_C _).ne_zero)
    linear_combination -e
  have mono : L.Monic := by unfold L lin; monicity!
  have degree : L.natDegree = 5 := by unfold L lin; compute_degree!
  have md := CoprimeCubics.cubic_monic D
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le o.monic (md.mul mono) (o.reduced.symm.dvd_of_dvd_mul_left dv)
  rw [md.natDegree_mul mono,degree,CoprimeCubics.cubic_degree,o.degree]

theorem product_simple {D : Branch} {p q n m t : ℝ} (hd : D.h = 0)
    (hq : 0 < q) (qp : q < p) (_ht : 0 < t) (tm : t < m) (mn : m < n) :
    ¬ RepeatedNegative (product8 D p q n m t) := by
  rintro ⟨x,hx,z,dz⟩
  have dn : D.P.eval x ≠ 0 := by
    rw [Branch.eval_P]
    simpa only [neg_neg] using (Collision.pure_negative D hd (neg_pos.mpr hx)).ne
  have xp : x-p ≠ 0 := by linarith
  have xq : x-q ≠ 0 := by linarith
  simp only [product8,lin,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,
    dn,xp,xq,false_or,sub_neg_eq_add] at z
  have cases : x+n=0 ∨ x+t=0 ∨ x+m=0 := by simpa only [or_assoc] using z
  simp only [product8,lin,derivative_mul,derivative_sub,derivative_X,derivative_C,
    eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_one,eval_zero,sub_neg_eq_add] at dz
  rcases cases with e|e|e
  · simp [e,dn,xp,xq,show x+t ≠ 0 by linarith,show x+m ≠ 0 by linarith] at dz
  · simp [e,dn,xp,xq,show x+n ≠ 0 by linarith,show x+m ≠ 0 by linarith] at dz
  · simp [e,dn,xp,xq,show x+n ≠ 0 by linarith,show x+t ≠ 0 by linarith] at dz

theorem generated_simple {A V U B D : Branch} {d p q : ℝ} {N Q : ℝ[X]}
    (o : Record d A V D N Q) (hd : D.h = 0) (hq : 0 < q) (qp : q < p)
    (g : Generated A V U B p q) : ¬ RepeatedNegative Q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,tm,mn,fa,fv,_⟩ := g
  rw [product_eq o fa fv]
  exact product_simple hd hq qp ht tm mn

/-- No labelled or unlabelled distinct competitor can fit this measured trace. -/
theorem repeated_unique {N Q : ℝ[X]} (o : FitsTrace 8 N Q (I.output s pulse))
    (pos : Three Q) (rep : RepeatedNegative Q)
    (same : I.output s pulse = J.output s pulse) : I.Equivalent J := by
  obtain ⟨K,⟨P,hp⟩,ki,pk,dk⟩ := I.sort s o pos
  obtain ⟨L,⟨R,hr⟩,lj,pl,dl⟩ := J.sort s (N := N) (k := 8) (same ▸ o) pos
  have ko : FitsTrace 8 N Q (K.output s pulse) := ki.symm ▸ o
  have lo : FitsTrace 8 N Q (L.output s pulse) := by rw [lj,← same]; exact o
  have kl := ki.trans (same.trans lj.symm)
  by_contra ne
  have diff : ¬ K.Equivalent L := by
    rw [equivalent_iff s K L,pk,pl,dk,dl,← equivalent_iff]
    exact ne
  obtain ⟨_,_,g|g⟩ := (K.exchange_iff s L ko P hp R hr).mp ⟨kl,diff⟩
  · exact generated_simple ((K.record_iff s).mp ko) rfl P.hq hp g rep
  · exact generated_simple ((L.record_iff s).mp lo) rfl P.hq hp g rep

end
end ChemProofs.CPERecovery.Model.Network
