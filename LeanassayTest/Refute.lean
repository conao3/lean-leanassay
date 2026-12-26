import Leanassay

/-! Witnesses that `#assay_witness` finds without a proof, over infinite domains and monads. -/

namespace RefuteTests

def step (n : Nat) : Option Nat := some (n + 1)
def stuck (n : Nat) : Option Nat := some n

def alwaysSteps (f : Nat → Option Nat) := ∀ n, f n = some (n + 1)

#assay_witness infinite : alwaysSteps, step, stuck

example : Leanassay.Witness alwaysSteps step stuck := infinite

-- An equation between actions compares functions, which have no decidable equality.
def tick : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  return n

def peek : StateM Nat Nat := get

def countsTwice (m : StateM Nat Nat) := (do let _ ← m; m) = (do
  let n ← get
  set (n + 2)
  return n + 1 : StateM Nat Nat)

#assay_witness state : countsTwice, tick, peek

/-- info: 'RefuteTests.state' does not depend on any axioms -/
#guard_msgs in
#print axioms state

-- The error type has no decidable equality either.
structure Failure where
  message : String

def safeDiv (a b : Nat) : ExceptT Failure (StateM Nat) Nat := do
  if b = 0 then throw ⟨"division by zero"⟩
  modify (· + 1)
  return a / b

def countsFirst (a b : Nat) : ExceptT Failure (StateM Nat) Nat := do
  modify (· + 1)
  if b = 0 then throw ⟨"division by zero"⟩
  return a / b

def wrongMessage (a b : Nat) : ExceptT Failure (StateM Nat) Nat := do
  if b = 0 then throw ⟨"error"⟩
  modify (· + 1)
  return a / b

def failsCleanly (f : Nat → Nat → ExceptT Failure (StateM Nat) Nat) :=
  ∀ a s, (f a 0).run.run s = (.error ⟨"division by zero"⟩, s)

#assay_witness failure : failsCleanly, safeDiv, countsFirst
#assay_witness message : failsCleanly, safeDiv, wrongMessage

-- The counterexample is next to a literal of the specification.
def clamp (n : Nat) := min n 100
def clampLate (n : Nat) := min n 101
def atMost100 (f : Nat → Nat) := ∀ n, f n ≤ 100

#assay_witness literal : atMost100, clamp, clampLate

-- Function arguments, and a type argument with an instance.
def applyAll (f : Nat → Nat) (xs : List Nat) := xs.map f
def applyReversed (f : Nat → Nat) (xs : List Nat) := (xs.map f).reverse

#assay_witness callback : (fun m : (Nat → Nat) → List Nat → List Nat =>
  ∀ f x xs, m f (x :: xs) = f x :: m f xs), applyAll, applyReversed

#assay_witness polymorphic : (fun f : ∀ α : Type, List α → List α =>
  ∀ (α : Type) [DecidableEq α] (xs : List α), f α xs = xs),
  (fun _ xs => xs), (fun _ xs => xs.reverse)

-- A structure of propositions, with a hypothesis on the input.
structure IsAbs (f : Int → Int) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  same : ∀ x, 0 < x → f x = x

def abs (x : Int) : Int := if x < 0 then -x else x

#assay_witness fields : IsAbs, abs, id
#assay_witness guarded : IsAbs, abs, (fun x => if x < 0 then -x else 0)

example : ¬ (∀ n : Nat, n = 0 ∨ n = 1) := by assay_refute
example : ¬ (∀ n : Nat, ¬ (n = 2 ∧ True)) := by assay_refute

/--
error: assay_refute: no counterexample found for
  ∀ (n : Nat), clamp n ≤ 100
-/
#guard_msgs in
example : ¬ ∀ n, clamp n ≤ 100 := by assay_refute

/--
error: assay_refute: no counterexample found for
  ∀ (n : Nat), clampLate n ≤ 100
-/
#guard_msgs in
set_option assay.witnessTries 3 in
example : ¬ ∀ n, clampLate n ≤ 100 := by assay_refute

end RefuteTests
