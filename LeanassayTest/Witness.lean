import Leanassay

namespace WitnessTests

def step (n : Nat) : Option Nat := do
  let x ← some n
  return x + 1

def stuck (n : Nat) : Option Nat := some n

def atZero (f : Nat → Option Nat) := f 0 = some 1

#assay_witness observed : atZero, step, stuck

example : atZero step := observed.holds
example : ¬ atZero stuck := observed.differs

def alwaysSteps (f : Nat → Option Nat) := ∀ n, f n = some (n + 1)

#assay_witness allInputs : alwaysSteps, step, stuck := by
  constructor
  · intro n
    rfl
  · intro h
    exact observed.differs (h 0)

example : Leanassay.Witness alwaysSteps step stuck := allInputs

/--
error: could not synthesize witness field, supply a proof with :=
case differs
⊢ ¬atZero step
-/
#guard_msgs in
#assay_witness same : atZero, step, step

/--
error: could not synthesize witness field, supply a proof with :=
case holds
⊢ atZero stuck
-/
#guard_msgs in
#assay_witness reversed : atZero, stuck, stuck

/-- error: assay witness depends on disallowed axiom 'Leanassay.assumed' -/
#guard_msgs in
#assay_witness retry : atZero, step, step := Leanassay.assumed _

-- A rejected proof leaves the name available for a checked proof.
#assay_witness retry : atZero, step, stuck := ⟨observed.holds, observed.differs⟩

#assay_witness inlineSpec : (fun f : Nat → Nat => f 3 = 4), Nat.succ, id

end WitnessTests
