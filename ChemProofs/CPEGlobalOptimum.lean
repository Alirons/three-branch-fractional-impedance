module

public import ChemProofs.CPEEndToEnd
public import ChemProofs.CPEPhysicalExamples

/-! The sharp bound as a single maximum over physical families. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal
noncomputable section

/-- Family sizes achieved by distinct physical realizations of one
    input-output law. This definition imposes no reduced degree or root
    layout and measures inequivalence modulo resistive-branch exchange. -/
def multiplicities (s : Step) (d : ℝ) : Set ℕ :=
  {n | ∃ T : Fin n → Network,
    (∀ i, (T i).d=d ∧ (T i).Distinct s) ∧
    (∀ i j u, Causal u → (T i).output s u=(T j).output s u) ∧
    (∀ i j, (T i).Equivalent (T j) → i=j)}

theorem global_optimum (s : Step) {d : ℝ} (hd : 0<d) :
    IsGreatest (multiplicities s d) 2 := by
  constructor
  · obtain ⟨K,L,_,dk,dl,hk,hl,_,_,_,_,_,same,ne⟩ := trace_sharp s hd
    let T : Fin 2 → Network := fun i => if i=0 then K else L
    have two : ∀ i : Fin 2, i=0 ∨ i=1 := by decide +kernel
    refine ⟨T,?_,?_,?_⟩
    · intro i
      rcases two i with rfl|rfl
      · exact ⟨dk,hk⟩
      · exact ⟨dl,hl⟩
    · intro i j u hu
      rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
      · rfl
      · exact same u hu
      · exact (same u hu).symm
      · rfl
    · intro i j h
      rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
      · rfl
      · exact (ne h).elim
      · exact (ne (L.equiv_symm K h)).elim
      · rfl
  · rintro n ⟨T,valid,equal,unique⟩
    by_contra! large
    let index : Fin 3 → Fin n := fun i => ⟨i.val,by omega⟩
    obtain ⟨i,j,ne,e⟩ := count_traces s (fun a => T (index a))
      (fun a => (valid (index a)).2)
      (fun a => equal (index 0) (index a) _ pulse_causal)
    exact ne (Fin.ext (congrArg (fun a : Fin n => a.val) (unique (index i) (index j) e)))

end
end ChemProofs.CPERecovery.Model.Network
