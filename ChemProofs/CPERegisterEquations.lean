module

public import ChemProofs.CPEIntervalJet

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

/-- A final register can be expanded by just its own instruction. This avoids
    expanding the real expressions in any of the earlier registers. -/
private inductive History {α : Type} (o : Ops α) : List Instr → List α → Prop
  | base (s) : History o [] s
  | push {is s} (i : Instr) : History o is s → History o (i::is) (step o s i::s)

private theorem history_run {α : Type} (o : Ops α) (p : List Instr) {s old}
    (h : History o old s) : History o (p.reverse++old) (run o p s) := by
  induction p generalizing s old with
  | nil => exact h
  | cons i p ih => simpa [List.reverse_cons,List.append_assoc,run] using ih (History.push i h)

private theorem history_lookup {α : Type} {o : Ops α} {p s} (h : History o p s)
    {k : ℕ} {i : Instr} (found : p[k]?=some i) :
    peek (o.lit 0) s k=step o (s.drop (k+1)) i := by
  induction h generalizing k with
  | base => simp at found
  | push j h ih =>
    cases k with
    | zero =>
      have eqn : j=i := by simpa using found
      subst i; rfl
    | succ k => exact ih (by simpa using found)

private theorem peek_drop {α : Type} (fallback : α) (s : List α) (a b : ℕ) :
    peek fallback (s.drop a) b=peek fallback s (a+b) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    cases s with
    | nil => simp [peek]
    | cons v s => simpa [Nat.succ_add,peek] using ih s

def indexedStep {α : Type} (o : Ops α) (read : ℕ → α) (k : ℕ) : Instr → α
  | .lit n => o.lit n
  | .add a b => o.add (read (k+1+a)) (read (k+1+b))
  | .sub a b => o.sub (read (k+1+a)) (read (k+1+b))
  | .mul a b => o.mul (read (k+1+a)) (read (k+1+b))
  | .div a b => o.div (read (k+1+a)) (read (k+1+b))
  | .sqrt a => o.sqrt (read (k+1+a))

theorem register_equation {α : Type} (o : Ops α) (p : List Instr) (inputs : List α)
    (k : ℕ) (i : Instr) (found : p.reverse[k]?=some i) :
    let read := peek (o.lit 0) (run o p inputs)
    read k=indexedStep o read k i := by
  have h : History o p.reverse (run o p inputs) := by simpa using history_run o p (History.base inputs)
  have eqn := history_lookup h found
  cases i <;> simpa only [step,indexedStep,peek_drop] using eqn

end ChemProofs.CPERecovery.Cert

