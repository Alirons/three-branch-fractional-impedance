module

public import ChemProofs.CPETraceRecovery
import Mathlib.Tactic.ComputeDegree

/-! Exact seven-pole example. The two Bézout witnesses below are rational
    polynomials checked by ring normalization over the reals. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial Signal
open scoped Polynomial
noncomputable section

namespace Seven
local instance : Infinite ℝ := Infinite.of_injective (fun i : ℕ => (i:ℝ)) Nat.cast_injective

def quadA : ℝ[X] := X^2+C (3/16)*X-C (3/16)
def quadB : ℝ[X] := X^2+C (15/432)*X-C (35/432)
def third : ℝ[X] := X^3-C (1/3)*X^2-C (1/9)*X-C (5/81)
def Q : ℝ[X] := quadA * quadB * third
def M : ℝ[X] := (C 17*X-C (229/48))*third + quadA*quadB

theorem monic : Q.Monic := by
  unfold Q quadA quadB third
  monicity!

theorem degree : Q.natDegree = 7 := by
  unfold Q quadA quadB third
  compute_degree!

theorem residues : nominalA.b / nominalA.slope (-(1/3)) = -108 ∧
    nominalB.b / nominalB.slope (-(1/3)) = 108 ∧ Q.eval (-(1/3)) ≠ 0 := by
  norm_num [Branch.slope,Branch.e,Branch.v,nominalA,nominalB,Q,quadA,quadB,third]

set_option maxHeartbeats 800000 in
theorem reduction : M * den nominalA nominalB nominalD = num nominalA nominalB nominalD * Q := by
  apply Polynomial.funext
  intro z
  simp only [M,Q,quadA,quadB,third,den,num,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C,
    Branch.eval_P,Branch.val,Branch.e,Branch.v,Branch.w,nominalA,nominalB,nominalD]
  ring

set_option maxHeartbeats 1000000 in
theorem reduced : IsCoprime M Q := by
  refine ⟨
    C (104006205862484256526155264/5985899441065764941525)*X^6 +
    C (1357605148842597936981312/855128491580823563075)*X^5 +
    C (-41497843715697554294633262/5985899441065764941525)*X^4 +
    C (-39398216542631440461016011/23943597764263059766100)*X^3 +
    C (1769916158577869171732937/23943597764263059766100)*X^2 +
    C (868258028916274268253591/4788719552852611953220)*X +
    C (35894156230108047600549/684102793264658850460),
    C (-1872111705524716617470794752/5985899441065764941525)*X^3 +
    C (97625946145554343751838048/855128491580823563075)*X^2 +
    C (28216552852931180049428058/1197179888213152988305)*X +
    C (389366551925774183553096483/23943597764263059766100),?_⟩
  apply Polynomial.funext
  intro z
  simp only [M,Q,quadA,quadB,third,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C,eval_one]
  ring

set_option maxHeartbeats 1500000 in
theorem simple : IsCoprime Q Q.derivative := by
  refine ⟨
    C (-105592386128633847135475915183488/109946435548021227975241975)*X^5 +
    C (-97199116435110911015378495749248/769625048836148595826693825)*X^4 +
    C (10223397758179972405200409129989/43978574219208491190096790)*X^3 +
    C (108723874777365895021485852678189/1539250097672297191653387650)*X^2 +
    C (820515398436508029896658194271/81013163035384062718599350)*X +
    C (-73831041199454897310112783593/61570003906891887666135506),
    C (105592386128633847135475915183488/769625048836148595826693825)*X^6 +
    C (1744216920152753632659706454784/109946435548021227975241975)*X^5 +
    C (-78860027460415916981204232364323/1539250097672297191653387650)*X^4 +
    C (-11931535806156567028515436229133/769625048836148595826693825)*X^3 +
    C (-413937114890470707413082868074/769625048836148595826693825)*X^2 +
    C (257557682965357002756192730389/153925009767229719165338765)*X +
    C (15714195613019949290822686341/43978574219208491190096790),?_⟩
  apply Polynomial.funext
  intro z
  simp [Q,quadA,quadB,third,derivative_mul]
  <;> ring

end Seven

/-- All seven poles survive, and none is repeated. The disappearing pole
    of the two nominal resistive cubics is absent from this reduced Q. -/
theorem seven_unique (s : Step) {d : ℝ} (hd : 0<d) :
    ∃ (I : Network) (N : ℝ[X]), I.d=d ∧ I.A s=nominalA ∧ I.B s=nominalB ∧ I.D s=nominalD ∧
      FitsTrace 7 N Seven.Q (I.output s pulse) ∧ IsCoprime Seven.Q Seven.Q.derivative ∧
      Seven.Q.eval (-(1/3))≠0 ∧
      ∀ J : Network, I.output s pulse = J.output s pulse → I.Equivalent J := by
  obtain ⟨I,di,a,b,c⟩ := realize s (a:=nominalA) (b:=nominalB) (c:=nominalD) hd
    (by norm_num [nominalA]) (by norm_num [nominalB]) rfl (by norm_num [nominalA])
    (by norm_num [nominalB]) (by norm_num [nominalD])
  have rep : Seven.M * I.bottom s = I.properNum s * Seven.Q := by
    unfold bottom properNum
    rw [a,b,c]; exact Seven.reduction
  have obs := (I.trace_iff s).mpr (I.restore s Seven.monic Seven.degree Seven.reduced rep)
  refine ⟨I,_,di,a,b,c,obs,Seven.simple,Seven.residues.2.2,?_⟩
  intro J eq
  have same := (I.same_iff s J).mp ((I.impulse_iff s J).mp eq)
  rw [a,b,c] at same
  rw [equivalent_iff s I J]
  unfold parts
  rw [a,b,c]
  exact nominal_identifiable same

end
end ChemProofs.CPERecovery.Model.Network
