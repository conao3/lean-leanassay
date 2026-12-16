namespace Forms.PropStruct

def adjust (flag : Bool) : Nat :=
  if flag then 1 else 2

structure Bounded (flag : Bool) : Prop where
  atMostTwo : adjust flag ≤ 2

structure SlotSafe (xs : List Nat) (i : Nat) : Prop where
  inBounds : i < xs.length
  positive : 0 < xs[i]'inBounds

structure Safe (flag : Bool) : Prop extends Bounded flag where
  slot : SlotSafe [adjust flag, adjust flag] (adjust flag - 1)

theorem adjust_safe (flag : Bool) : Safe flag := by
  cases flag <;> exact ⟨⟨by decide⟩, ⟨by decide, by decide⟩⟩

theorem adjust_past_end (flag : Bool) : ¬ SlotSafe [1, 1] (adjust flag + 1) := by
  intro h
  cases flag <;> exact (by decide : ¬ (adjust _ + 1 < [1, 1].length)) h.inBounds

theorem adjust_with_slot (flag : Bool) (_h : Safe flag) : True := trivial

end Forms.PropStruct
