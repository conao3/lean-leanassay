namespace Forms

def ticket (n : Nat) : Except Bool Nat :=
  if n == 0 then .error true else if n == 1 then .ok 2 else .ok 3

theorem ticket_one : ticket 1 = .ok 2 := rfl

theorem ticket_zero : ticket 0 = .error true := rfl

theorem ticket_ne_error_false (n : Nat) : ticket n ≠ .error false := by
  unfold ticket
  split
  · intro h
    cases h
  · split <;> intro h <;> cases h

end Forms
