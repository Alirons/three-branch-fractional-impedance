module

public import ChemProofs.CPEWeightChange
public import ChemProofs.CPECancellationRecovery
public import ChemProofs.CPESeven
public import ChemProofs.CPECommonWeights

/-! Cardinality and classification directly on physical networks. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Polynomial Octic.Observation
open scoped Polynomial
noncomputable section
variable (s : Step) (I J : Network)

theorem equiv_symm (h : I.Equivalent J) : J.Equivalent I := by
  rcases h with ⟨d,c,⟨a,b⟩|⟨a,b⟩⟩
  · exact ⟨d.symm,c.symm,Or.inl ⟨a.symm,b.symm⟩⟩
  · exact ⟨d.symm,c.symm,Or.inr ⟨b.symm,a.symm⟩⟩

/-- Once a second physical fit is exhibited, this lists all allowed fits. -/
theorem exhaustive (hi : I.Distinct s) (hj : J.Distinct s)
    (eq : I.output s pulse = J.output s pulse) (ne : ¬ I.Equivalent J)
    (K : Network) (hk : K.Distinct s) (ek : I.output s pulse = K.output s pulse) :
    I.Equivalent K ∨ J.Equivalent K := by
  let T : Fin 3 → Network := fun i => if i=0 then I else if i=1 then J else K
  have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide +kernel
  have distinct : ∀ i, (T i).Distinct s := by
    intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hk
  have agree : ∀ i, (T 0).output s pulse = (T i).output s pulse := by
    intro i
    rcases cases3 i with rfl|rfl|rfl
    · rfl
    · exact eq
    · exact ek
  obtain ⟨i,j,ij,h⟩ := count_traces s T distinct agree
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
  · exact (ij rfl).elim
  · exact (ne h).elim
  · exact Or.inl h
  · exact (ne (J.equiv_symm I h)).elim
  · exact (ij rfl).elim
  · exact Or.inr h
  · exact Or.inl (K.equiv_symm I h)
  · exact Or.inr (K.equiv_symm J h)
  · exact (ij rfl).elim

/-- No restriction on any competing network is needed with three observed
    positive poles. In particular a third fit with repeated cubics is excluded. -/
theorem exhaustive_three {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse))
    (pos : Three Q) (eq : I.output s pulse = J.output s pulse) (ne : ¬ I.Equivalent J)
    (K : Network) (ek : I.output s pulse = K.output s pulse) :
    I.Equivalent K ∨ J.Equivalent K :=
  I.exhaustive s J (I.distinct_of_three s o pos)
    (J.distinct_of_three s (k:=k) (N:=N) (eq ▸ o) pos) eq ne K
    (K.distinct_of_three s (k:=k) (N:=N) (ek ▸ o) pos) ek

/-- At degree eight, existence of an inequivalent fit can be tested using
    physical parameters alone after sorting the given realization. The
    right side does not assume a second impedance or impulse identity. -/
theorem octic_iff {N Q : ℝ[X]} (o : FitsTrace 8 N Q (I.output s pulse))
    (pos : Three Q) :
    ∃ (K : Network) (P : TwoRate.PositivePoles (K.A s) (K.B s) (K.D s)),
      I.Equivalent K ∧ P.q<P.p ∧
      ((∃ L : Network, I.output s pulse=L.output s pulse ∧ ¬ I.Equivalent L) ↔
      ∃ L : Network, L.Labelled s ∧ K.d=L.d ∧ K.pureCPE=L.pureCPE ∧
        (Generated (K.A s) (K.B s) (L.A s) (L.B s) P.p P.q ∨
         Generated (L.A s) (L.B s) (K.A s) (K.B s) P.p P.q)) := by
  obtain ⟨K,⟨P,hp⟩,ki,pk,dk⟩ := I.sort s o pos
  have ko : FitsTrace 8 N Q (K.output s pulse) := ki.symm ▸ o
  refine ⟨K,P,(I.equivalent_iff s K).mpr ⟨dk.symm,pk.symm⟩,hp,?_⟩
  constructor
  · rintro ⟨L,h,diff⟩
    obtain ⟨M,⟨T,ht⟩,ml,pm,dm⟩ := L.sort s (k:=8) (N:=N) (h ▸ o) pos
    refine ⟨M,⟨T,ht⟩,(K.exchange_iff s M ko P hp T ht).mp
      ⟨ki.trans (h.trans ml.symm),?_⟩⟩
    rwa [equivalent_iff s K M,pk,pm,dk,dm,← equivalent_iff]
  · rintro ⟨L,⟨T,ht⟩,g⟩
    obtain ⟨h,diff⟩ := (K.exchange_iff s L ko P hp T ht).mpr g
    refine ⟨L,ki.symm.trans h,?_⟩
    rwa [equivalent_iff s K L,pk,dk,← equivalent_iff] at diff

/-- The two records use exactly the same monic *reduced* Q. The first has
    exactly two physical realizations, the second exactly one. -/
theorem same_poles_different_counts {d : ℝ} (hd : 0<d) :
    ∃ (K L M : Network) (N N' Q : ℝ[X]),
      K.d=d ∧ M.d=d ∧ K.first.cpe.a=1/2 ∧ L.first.cpe.a ∈ Set.Icc Octic.left Octic.right ∧
      K.D s=nominalD ∧ M.A s={(K.A s) with b := 2*(K.A s).b} ∧
      M.B s=K.B s ∧ M.D s=K.D s ∧
      FitsTrace 8 N Q (K.output s pulse) ∧ FitsTrace 8 N' Q (M.output s pulse) ∧
      K.output s pulse = L.output s pulse ∧ ¬ K.Equivalent L ∧
      (∀ J : Network, K.output s pulse = J.output s pulse → K.Equivalent J ∨ L.Equivalent J) ∧
      (∀ J : Network, M.output s pulse = J.output s pulse → M.Equivalent J) := by
  obtain ⟨e,c,x,_⟩ := Octic.table_pair
  obtain ⟨K,L,M,N,N',Q,k,m,ka,kv,kd,lu,_,ma,mv,md,o,o',eq,ne,uniq⟩ := doubled s hd e
  obtain ⟨hq,qp,pr⟩ := e.positives
  have ord : K.Labelled s := by
    unfold Labelled
    rw [ka,kv,kd]
    exact ⟨⟨e.p,e.q,e.s,hq.trans qp,hq,(hq.trans qp).trans pr,qp.ne',pr.ne,(qp.trans pr).ne,
      by rw [e.splitA]; ring,by rw [e.splitV]; ring,e.pureRoot⟩,qp⟩
  refine ⟨K,L,M,N,N',Q,k,m,(congrArg Branch.a ka).trans c,?_,kd,?_,mv.trans kv.symm,md.trans kd.symm,o,o',eq,ne,
    K.exhaustive_three s L o (K.visible_three s o ord) eq ne,uniq⟩
  · change (L.A s).a ∈ _
    rw [lu]; exact x
  · rw [ka]; exact ma

end
end ChemProofs.CPERecovery.Model.Network
