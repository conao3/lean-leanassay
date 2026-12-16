namespace Forms.Quantifiers

inductive Lane where
  | first
  | second
  deriving DecidableEq, Repr

def select (n : Nat) : Lane :=
  if n = 0 then .first else .second

theorem hasLane (n : Nat) : (∃ l : Lane, l = select n ∧ (l = .first ↔ n = 0)) := by
  refine ⟨select n, rfl, ?_⟩
  by_cases h : n = 0 <;> simp [select, h]

theorem combined (n : Nat) : (∃ x : Nat, x = n ∧ x ∈ [n] ∧ select x = select n) ∧
    (False ∨ ∀ l : Lane, l ∈ [l] → (select n = l ↔ (l = .first ↔ n = 0))) := by
  refine ⟨⟨n, rfl, by simp⟩, Or.inr ?_⟩
  intro l _
  cases l <;> by_cases h : n = 0 <;> simp [select, h]

end Forms.Quantifiers
