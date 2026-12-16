namespace Forms.FiniteGuards

def select (n : Nat) (i : Fin 3) : Option Nat :=
  if i.val = 2 then some n else none

theorem lastHasValue (n : Nat) :
    (False ∨ ∀ i : Fin 3, i.val = 2 →
      select n i = some n ∧ ∀ x : Nat, some x = select n i → x = n) := by
  refine Or.inr fun i hi => ?_
  simp [select, hi]

theorem someHasValue (n : Nat) :
    ∃ i : Fin 3, select n i = some n ∧ ∀ x : Nat, some x = select n i → x = n := by
  refine ⟨2, rfl, ?_⟩
  simp [select]

theorem onlyExpectedValue (n : Nat) (i : Fin 3) :
    (False ∨ ∀ x : Nat, some x = select n i → x = n) := by
  refine Or.inr fun x h => ?_
  unfold select at h
  split at h <;> simp_all

def isLast (n : Nat) (i : Fin n) : Bool :=
  i.val + 1 == n

theorem isLast_iff (n : Nat) (i : Fin n) : isLast n i = true ↔ i.val.succ = n := by
  simp [isLast, Nat.succ_eq_add_one]

end Forms.FiniteGuards
