namespace Forms.Shapes

variable {α : Type} [BEq α]

def indexOf (x : α) : List α → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

def IndexFound : Prop :=
  ∀ (α : Type) [BEq α] (x : α) (xs : List α), (∃ i, indexOf x xs = some i) ↔ xs.any (· == x) = true

theorem indexFound_proven : IndexFound := by
  intro α _ x xs
  induction xs with
  | nil => simp [indexOf]
  | cons y ys ih =>
    by_cases h : (y == x) = true
    · simp [indexOf, h]
    · have h' : (y == x) = false := Bool.eq_false_iff.mpr h
      cases hi : indexOf x ys <;> simpa [indexOf, h', hi] using ih

def toNatOk (n : Int) : Except String Nat :=
  if n < 0 then .error "negative" else .ok n.toNat

theorem toNatOk_ok (n : Int) : 0 ≤ n → ∃ m, toNatOk n = .ok m ∧ (m : Int) = n := by
  intro hn
  have h : ¬n < 0 := by omega
  exact ⟨n.toNat, by simp [toNatOk, h, Int.toNat_of_nonneg hn]⟩

theorem toNatOk_cases (n : Int) :
    match toNatOk n with
    | .ok _ => 0 ≤ n
    | .error _ => n < 0 := by
  by_cases h : n < 0
  · simp [toNatOk, h]
  · simpa [toNatOk, h] using (show 0 ≤ n by omega)

end Forms.Shapes
